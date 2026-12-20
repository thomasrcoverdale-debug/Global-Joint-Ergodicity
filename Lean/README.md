# Joint ergodicity · Lean v9

This self-contained project source distribution adds the mixed averages of §12 and the deduction of Ferré Moragues and Koutsogiannis’s Conjecture 1.7. It contains the complete, unchanged v8 proof sources under `Dynamics` and the new development under `Mixed`. It requires Lean 4.19.0 and Mathlib v4.19.0. The v8 archive and manuscript remain separate.

**The general theorem is proved with its stated cancellation hypothesis.** For the particular superpolynomial sequence, Lean proves two implications, one from the rounded estimate and the other from the real estimate. The exponential-sum estimates are external mathematical inputs. No additional postulate was introduced into Lean.

## Where to start

- Read `Coverage.md` for the precise boundary between formal and external results. `Proof.md` explains the alternate entropy argument.
- Open `Mixed/Conjecture.lean` for the general proposition, exact printed conjecture and two-map recurrence. `Mixed/Alternative.lean` gives the second deduction.
- Read `Mixed/Numerical.lean` and `Mixed/Raw.lean` to inspect the two possible analytic inputs. `Mixed/Entropy.lean`, `Mixed/Norm.lean` and `Mixed/Invariant.lean` specify entropy, convergence and invariant events.
- `Reader.lean` separately type-checks the conjecture with the definitions expanded and tests two-map recurrence. `evidence/Reader.txt` contains Lean’s own statement output.

## Clean verification

Unpack the source archive in a new directory. With Elan, Python 3 and the standard Lean build tools available, run these commands in the directory containing this README on Linux.

```bash
set -eu
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 verify.py --jobs 2 --output my-check
```

The supplied Lake manifest pins the package revisions. Keep it in place for the build. The first dependency installation requires network access. The output directory must be new. Lower `--jobs` to one on memory-constrained machines. A complete source build of the 735 files can take considerable time. The last success message is `PASS. All checks finished.`

The default driver removes paths containing existing project objects, creates an empty temporary object tree, builds each proof module and aggregate with warnings treated as errors, checks the consumer examples and runs the axiom audit and kernel replay. It compares the audited and replayed module lists against the sources. It deletes the temporary objects upon exit. For persistent objects for editor use, separately run `lake build Mixed` or `lake build`.

### Optional verification with the original v8 objects

If you have the exact prior clean tree containing `Dynamics.olean` and the directory `Dynamics/`, the following command reuses it after checking all source and object digests in `Base.tsv`. The path must contain only the 711 v8 project objects in its Lean object inventory. A different build can have different digests. Use the default clean procedure whenever the original objects are unavailable.

```bash
lake env python3 verify.py --reuse-base /path/to/v8-objects --jobs 3 --output my-v9-check
```

The recorded run used this latter build mode with the installed toolchain and external Mathlib environment on the Lean search path. It rebuilt all 24 new files and replayed the combined project. The Lake manifest was reconstructed for the earlier v8 supplement from source archives and package metadata. Lake parsed it and loaded the local packages via path overrides. The default dependency graph was checked independently. A fresh network installation and second rebuild of all 711 unchanged v8 files were outside this run.

## Evidence and interpretation

| File | What it records |
|---|---|
| `Base.tsv` | Original v8 build record with source and object SHA-256 digests |
| `evidence/Build.tsv` | All 735 sources, their stages and object digests for this run |
| `evidence/Verification.txt` | Driver output with version, new builds and success checks |
| `evidence/Reader.txt` | Expanded definitions and endpoint declarations |
| `evidence/Audit.txt` | Module inventory, named public v9 proofs and transitive axiom dependencies |
| `evidence/Replay.txt` | Lean kernel replay with all local modules excluded from its starting environment |
| `evidence/Manifest.txt` and `evidence/Packages.tsv` | Package pins and prior v8 source archive comparison |

Kernel replay uses Lean’s own kernel and trusts external imports. It checks the declarations in both local libraries over that external base. It excludes compiler-generated unsafe or partial non-theorem entries and fails if any theorem would be skipped. The reader examples and auditing scripts are separate tests. Their declarations are outside the project theorem counts. Proof counts include private and generated entries and do not count mathematical results.

The original v8 release archive SHA-256 is `afa9331892dca97c493f93b57b331d1f76f479325c6afc74b36160e38d553729`. This v9 archive contains its mathematical source files directly, so there is no need to download v8. The local project object files, Mathlib and the compiler are excluded from this source release.

