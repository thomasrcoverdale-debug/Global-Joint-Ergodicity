"""Run with lake env python3 verify.py. No existing project objects used by default."""
import argparse
import concurrent.futures as futures
import csv
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
import tempfile

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--reuse-base", type=Path,
                    help="Optional directory of original, hash-matching v8 objects")
parser.add_argument("--jobs", type=int, default=2)
parser.add_argument("--output", type=Path, help="Save evidence in a NEW directory")
args = parser.parse_args()
base = args.reuse_base.resolve() if args.reuse_base else None
output = args.output.resolve() if args.output else None
if output:
    output.mkdir(parents=True)
root = Path(__file__).resolve().parent
os.chdir(root)
version = subprocess.check_output(["lean", "--version"], text=True).strip()
print(version, flush=True)
require("version 4.19.0," in version, "Use the version from lean-toolchain")
aggregates = {"Dynamics", "Mixed"}
sources = {}
for library in sorted(aggregates):
    files = sorted(Path(library).glob("*.lean")) + [Path(library + ".lean")]
    sources.update({".".join(p.with_suffix("").parts): p for p in files})
deps = {k: set(re.findall(r"^import ((?:Mixed|Dynamics)(?:\.\w+)*)\s*$", p.read_text(), re.M))
        for k, p in sources.items()}
for library in aggregates:
    require(deps[library] == {n for n in sources if n.startswith(library + ".")},
            "Incomplete aggregate " + library)
prohibited = re.compile(r"\b(?:axiom|sorry|sorryAx|admit|native_decide|implemented_by|unsafe)\b")
for path in [*sources.values(), Path("Reader.lean")]:
    bad = prohibited.search(path.read_text())
    if bad:
        raise RuntimeError(f"Review {bad.group()!r} in {path}")
with open("Base.tsv") as f:
    rows = list(csv.DictReader(f, delimiter="\t"))
old = {n for n in sources if n.split(".")[0] == "Dynamics"}
require(len(rows) == len(old) == 711 and
        {r["source"] for r in rows} == {str(sources[n]) for n in old}, "Base inventory")
for row in rows:
    p = Path(row["source"])
    require(digest(p) == row["sha256_source"], "Changed source " + str(p))
    if base:
        require(digest(base/p.with_suffix(".olean")) == row["sha256_object"],
                "Wrong object for " + str(p))
if base:
    require({p.relative_to(base) for p in base.rglob("*.olean")} ==
            {sources[n].with_suffix(".olean") for n in old}, "Unexpected base object")
print("PASS. Matched 711 v8 sources" + (" and 711 v8 objects." if base else "."), flush=True)
print("Starting with " + ("only pinned v8 objects." if base else "no project objects."), flush=True)

with tempfile.TemporaryDirectory(prefix="mixed-check-") as out:
    blocked = (root / ".lake/build/lib/lean").resolve()
    search = [s for s in os.environ["LEAN_PATH"].split(os.pathsep)
              if s and Path(s).resolve() != blocked
              and all(not (Path(s)/n).exists() and not (Path(s)/(n+".olean")).exists()
                      for n in aggregates)]
    paths = [out] + ([str(base)] if base else []) + search
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS="1")
    def invoke(*command):
        run = subprocess.run(["lean", "-j1", "-DwarningAsError=true", *command], env=env,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if run.returncode or "PANIC" in run.stdout:
            print(run.stdout, flush=True)
            raise RuntimeError("Failed " + str(command[-1]))
        return run.stdout
    def check(name):
        path = sources[name]
        obj = (Path(out)/path).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        invoke("-o", str(obj), str(path))
        return name
    done = old.copy() if base else set()
    todo, running = set(sources) - done, {}
    with futures.ThreadPoolExecutor(args.jobs) as pool:
        while todo or running:
            for name in sorted(todo):
                if deps[name] <= done:
                    todo.remove(name)
                    running[pool.submit(check, name)] = name
            require(running, "Unresolved imports " + str(todo))
            ready, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
            for task in ready:
                name = task.result()
                done.add(name)
                print("Checked " + str(sources[name]), flush=True)
                del running[task]
    require(done == set(sources), "Incomplete build")
    if output:
        with open(output/"Build.tsv", "w") as f:
            print("source\tstage\tsha256_source\tsha256_object", file=f)
            for n, path in sorted(sources.items()):
                stored = base and n in old
                obj = ((base if stored else Path(out))/path).with_suffix(".olean")
                print(path, "v8 cached" if stored else "clean", digest(path), digest(obj),
                      file=f, sep="\t")
    def validate(args, marker, prefix=None):
        result = invoke(*args)
        if output:
            (output/(Path(args[-1]).stem+".txt")).write_text(result)
        require(marker in result, "Missing success marker for " + args[-1])
        if prefix:
            names = {s.split()[1] for s in result.splitlines() if s.startswith(prefix)}
            require(names == set(sources) - aggregates, "Module inventory in " + args[-1])
        for line in result.splitlines():
            if line.startswith(("PASS.", "New theorem", "Read ", "Excluded ", "Replaying ", "'Mixed.")):
                print(line, flush=True)
    validate(["Reader.lean"], "PASS. Reader checks")
    validate(["Audit.lean"], "PASS. Theorem declarations checked", "Auditing ")
    validate(["--run", "Replay.lean"], "PASS. Kernel replay accepted", "Replayed ")
    print("PASS. All checks finished.", flush=True)
