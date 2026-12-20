# Conjecture 1.7 · Lean verification report

*A global criterion for joint ergodicity* · Thomas Coverdale · 19 December 2026

**Lean verifies the full ergodic argument.** The general mixed-averages proposition is proved under its stated block-cancellation hypothesis. Both conclusions of [Ferré Moragues and Koutsogiannis, Conjecture 1.7](https://arxiv.org/pdf/2510.11957v1#page=5) follow in Lean from one published numerical input. The special sequence still lacks an unconditional end-to-end Lean proof.

## What is proved

| Lean theorem | Scope |
|---|---|
| `Mixed.mixed_averages` | Proposition 12.1 of the reviewed manuscript. For any sequence with block cancellation, proves the mixed $L^2$ limit and the existence and cubic lower bound of the two-map recurrence limit. |
| `Mixed.conjecture_1_7` | Both printed conclusions, assuming `Mixed.FMK41`. The limit uses $T,S$. As printed, the recurrence uses $T$ twice. |
| `Mixed.fmk_two_maps` | Same numerical input, with two possibly different transformations even in recurrence. |
| `Mixed.conjecture_1_7_of_real` | Both printed conclusions assuming `Mixed.FMK14` alone. Lean handles the change of initial index and passage to integer parts. |
| `Mixed.condExp_aeInvariants` | The conditional expectations for exact invariant events and events invariant modulo null sets agree almost everywhere. |

For a probability space, two measure-preserving self-maps $T,S$, $h_\mu(T)=0$ and complex $f,g\in L^\infty(\mu)$, the asserted limit is

$$
\frac1N\sum_{n=1}^N f(T^nx)g(S^{d(n)}x)
\ \longrightarrow\
\mathbb E(f\mid\mathcal I_T)(x)\mathbb E(g\mid\mathcal I_S)(x)
\quad\text{in }L^2(\mu).
$$

For every measurable $A$, the general result gives

$$
\lim_{N\to\infty}\frac1N\sum_{n=1}^N
  \mu(A\cap T^{-n}A\cap S^{-d(n)}A)\ \ge\ \mu(A)^3.
$$

The proof gives existence of the limit as well as the inequality. No commuting, invertibility, ergodicity, or standard Borel assumption appears on the original probability space. Negative transformation exponents on sets mean preimages.

## What remains external

Fix $0<c<1/2$, $G(n)=n^{(\log n)^c}$ and $d(n)=\lfloor G(n)\rfloor$. Lean needs **either one** of the following numerical inputs to deduce the printed conjecture. Each is a proposition supplied as a theorem argument.

- `FMK41` is the nonnegative-shifts part of [Proposition 4.1](https://arxiv.org/pdf/2510.11957v1#page=16). For any finite list of distinct nonnegative shifts $a_i$ and real frequencies $t_i$ with at least one noninteger entry, the averages of $\exp(2\pi i\sum_i t_i d(n+a_i))$ tend to zero.
- `FMK14` is the corresponding real-valued input from [Theorem 1.4](https://arxiv.org/pdf/2510.11957v1#page=4) and [Definition 2.10](https://arxiv.org/pdf/2510.11957v1#page=8). Replace $d$ by $G$ and require a nonzero frequency vector. The v8 Fourier transfer supplies the flooring step.

Both inputs quantify over the entire stated interval of $c$. The weakest input used by the general ergodic proof is explicit in `Mixed.ShiftCancellation`. For the chosen sequence only consecutive shifts $0,\ldots,m-1$ are needed, with frequencies in $[0,1)^m$ other than the zero vector. The empty block has no nonzero frequency. No numerical postulate is registered as a Lean axiom. A clean axiom report for an implication does not supply its premise.

## Correspondence with the manuscript

- `KSZero` uses the finite-partition definition of zero Kolmogorov–Sinai entropy. For every finite measurable coding, Shannon entropy of the length-$m$ join divided by $m$ tends to zero. `partition_word_fiber` identifies its atoms. The main estimate only uses binary partitions.
- Positive times $1,\ldots,N$ are implemented as $n+1$ for $0\le n<N$. Joint blocks use the same starting index in all slots. Zero-based auxiliary averages are translated in the alternative proof.
- Inputs are complex $L^\infty$ equivalence classes. `L2Limit` checks square-integrability of the averages and target and convergence of the $L^2$ norm of the difference to zero. The invariant projection convention is checked separately.
- Lean uses a binary word estimate, scalar block tests, and a bounded reciprocal inequality for recurrence. These verify the conclusions by a different proof. The manuscript's mutual-information calculation and its individual auxiliary steps have not been certified line by line. See `Proof.md` in the source archive.
- The prior v8 coverage paragraph in the reviewed manuscript predates these results. This report leaves the manuscript and v8 release unchanged. Conjecture 1.6 and the separate weighted component extension are outside this verification.

## Verification evidence

The v9 extension comprises 23 new modules and their aggregate. Lean 4.19.0 compiled all 24 new sources from scratch with warnings as errors, reusing 711 original v8 objects after checking each source and object digest. The consumer tests restated the conjecture without project definitions in its type. The combined audit covered 6,345 theorem entries in 733 proof modules, including 128 new entries. The only axiom dependencies were `propext`, `Classical.choice` and `Quot.sound`.

Lean’s kernel replay accepted 8,939 distinct local constants over a base containing only external imports. It excluded 3,134 unsafe or partial non-theorem entries and skipped zero theorems. Replay uses the Lean kernel itself.

The archive contains the proof sources, verifier, logs, a pinned package manifest and instructions for a full rebuild. The run used an existing external Mathlib installation. The fresh network installation and default full rebuild were not rerun. Counts include generated and private declarations.

## Suggested publication wording

> Lean 4 verifies the mixed-averages proposition under its stated block-cancellation hypothesis and deduces both assertions of Ferré Moragues and Koutsogiannis’s Conjecture 1.7 from the nonnegative-shift case of their Proposition 4.1. An alternative formal deduction uses their Theorem 1.4 and verifies the passage to integer parts. The exponential-sum estimates themselves are used as external results.

The reviewed source used for comparison is `Global-joint-ergodicity-reviewed.tex` with SHA-256 `2ef62953543aa2cb14115d1c1517a9d8952f9ff03bd8b9d932fae2e6d51c9428`.

