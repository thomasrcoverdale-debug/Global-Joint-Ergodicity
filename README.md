# A global criterion for joint ergodicity

**Thomas Coverdale · Lean 4 formalization · 19 December 2026**

[Download the verified v9 source archive](https://github.com/thomasrcoverdale-debug/Global-Joint-Ergodicity/releases/download/v9/Joint-ergodicity-Lean-v9.zip) · [Build instructions](Lean/README.md) · [Audit log](Lean/evidence/Audit.txt) · [Kernel replay](Lean/evidence/Replay.txt)

The main criterion characterizes joint ergodicity for every commuting family of individually ergodic transformations by cancellation of nontrivial lattice characters. The project contains the proofs of Theorems A–D and both sequence criteria. The table links to the Lean statements.

| In the paper | Lean source |
|---|---|
| Theorems A, B and D | [SevenFinal.lean](Lean/Dynamics/SevenFinal.lean) |
| Theorem C | [LiftTheoremTest.lean](Lean/Dynamics/LiftTheoremTest.lean) |
| Corollary 1.1 | [Kuca’s question](Lean/Dynamics/EightKuca.lean) and [Frantzikinakis’s question](Lean/Dynamics/EightProblems.lean) |
| Proposition 1.3 and Example 10.2 | [Three-dot counterexample](Lean/Dynamics/EightCounterexample.lean) |
| Corollary 1.2 and Proposition 9.1, partial coverage | [Components and Cartesian squares](Lean/Dynamics/EightFamiliesJoint.lean) |
| Proposition 12.1 and the deduction of Conjecture 1.7 | [Mixed averages](Lean/Mixed/Conjecture.lean), [alternative deduction](Lean/Mixed/Alternative.lean) and [expanded statements](Lean/Reader.lean) |

## Scope

Lean proves Proposition 12.1 for arbitrary probability spaces under the stated block cancellation condition. The deduction of [Ferré Moragues and Koutsogiannis’s Conjecture 1.7](https://arxiv.org/pdf/2510.11957v1#page=5) uses either [rounded cancellation](Lean/Mixed/Numerical.lean) from Proposition 4.1 or [real cancellation](Lean/Mixed/Raw.lean) from Theorem 1.4. Both are explicit external inputs. Only one is needed. The [proof note](Lean/Proof.md) explains the entropy estimate.

The three-family applications use numerical estimates. In the general weighted component argument the Lean proof uses an additional hypothesis on the Cartesian square. The manuscript gives a separate relative product argument. Appendix C describes the remaining differences in scope.

## Reproduce the verification

With Lean 4.19.0, Python 3 and GNU coreutils available, run from this repository’s root on Linux.

```bash
cd Lean
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 verify.py --jobs 2 --output my-check
```

Use a new output directory and keep the pinned Lake manifest. The default verifier starts with an empty project build. The [recorded run](Lean/evidence/Verification.txt) reused 711 hash-checked v8 objects, compiled all 24 new sources and audited both libraries together. The audit checked 6,345 theorem entries using only `propext`, `Classical.choice` and `Quot.sound`. Lean’s kernel accepted 8,939 distinct project constants on replay.

## Version record

The [v9 release](https://github.com/thomasrcoverdale-debug/Global-Joint-Ergodicity/releases/tag/v9) includes the exact archive named in Appendix C.3. Its SHA-256 digest applies to the attached file `Joint-ergodicity-Lean-v9.zip`. GitHub generates separate source snapshots of this repository.

```text
c81c0e1942b5fe2e9b6dce667c4749a3ca5be6d1e51a0e8727c2bd5601034f50
```

The [original v9 comparison](Lean/Coverage.md) refers to the reviewed manuscript. The publication copy adopts the binary-word proof in Section 12 and updates Appendix C. The theorem statements are unchanged. The SHA-256 of `Global-joint-ergodicity-Hexagon.tex` is

```text
f987d5ad458cb9ea96f2e0a981275524eb35b5bd0d92c82a3126591d24f31d88
```

## AI use

Thomas Coverdale directed the project through prompts. OpenAI’s ChatGPT and Codex developed the mathematics, wrote the proofs and manuscript, produced the formalization and reviewed the arguments and references. Coverdale has not independently checked the proofs or citations.

