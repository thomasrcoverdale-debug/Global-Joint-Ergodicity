# How Lean proves the mixed averages

*Companion to §12 of A global criterion for joint ergodicity*. The proof below explains the route used in the code. The formal proof of the conclusion is independent of the mutual-information calculation in the manuscript.

## 1. A scalar test for the second map

Let $d$ have cancellation of every nontrivial character on every consecutive block of times. Write $\mathcal I_S$ for the invariant field of $S$. Suppose $h$ is real, $|h|\le1$, and $\mathbb E(h\mid\mathcal I_S)=0$. For $m$ fixed and $r\in\mathbb R^m$, the required test is

$$
\lim_{N\to\infty}\frac1N\sum_{n=1}^N
\int\prod_{j=0}^{m-1}\bigl(1+r_j h(S^{d(n+j)}x)\bigr)\,d\mu(x)=1.
$$

On a standard space with an invertible shift this follows by applying the repeated-map theorem to the affine functions $1+r_j h$. Each invariant mean is one. For a general endomorphism the proof constructs a stationary law on $[-1,1]^{\mathbb Z}$ with the original forward observation law. The invariant mean on this model is zero because ordinary forward averages have the same $L^1$ norms in both models and converge to the respective invariant means. This argument needs no simultaneous extension of $T$ and $S$.

See `Mixed.stationary`, `Mixed.meanL1`, `Mixed.invertible_test` and `Mixed.block`. The only standard Borel hypothesis occurs internally on the constructed model.

## 2. The binary word estimate

Fix an event $A$ and put $z_n(x)=1_A(T^n x)h(S^{d(n)}x)$. For a block starting at $n$, let $W_j=1_A(T^{n+j}x)$ and $Y_j=h(S^{d(n+j)}x)$. Write $q_b=\mu(W=b)$ for the mass of the binary word $b$ of length $m$. These masses are independent of $n$ by preservation of $\mu$ under $T$. Write $H_m=-\sum_b q_b\log q_b$.

For $0<t\le 1/2$ define $P_b^\pm(x)=\prod_j(1\pm t b_jY_j)$. The inequalities $u\le\log(1+u)+2t^2$ for $|u|\le t$ and $\log v\le v$ for $v>0$ give, on a positive-mass word $W=b$,

$$
t\left|\sum_j b_jY_j\right|
\le -\log q_b + 2t^2 m + q_b(P_b^++P_b^-).
$$

Indeed apply the logarithm inequality with the sign of the sum, then bound $\log(q_b P_b^\pm)$ by $q_b P_b^\pm$. The two products are positive. Zero-mass words can be discarded since there are only finitely many words. Integrate and enlarge each product term from its word event to the whole space. This gives

$$
t\int\left|\sum_{j=0}^{m-1}z_{n+j}\right|\,d\mu
\le H_m+2t^2m+\sum_b q_b\int(P_b^++P_b^-)\,d\mu.
$$

The final sum averages to two as $N\to\infty$ by the scalar test and $\sum q_b=1$. A shift by $j$ costs at most $2j$ endpoint terms. Averaging the windows therefore gives

$$
t\limsup_{N\to\infty}\left\|\frac1N\sum_{n=1}^N z_n\right\|_1
\le H_m/m+2t^2+2/m.
$$

Let $m$ tend to infinity at fixed $t$, using zero entropy, and then send $t$ to zero. Lean proves the equivalent direct epsilon estimate by choosing $t$, then $m$, then a lower bound for $N$.

See `Mixed.gibbs`, `Mixed.slide`, `Mixed.rate` and `Mixed.centered`. The argument needs only binary entropy rates for the first observable.

## 3. General inputs and recurrence

For a bounded real second input, subtract its invariant mean and rescale the centered part. The invariant part is handled by the ordinary mean ergodic theorem for $T$. Simple-function approximation in the two slots, with an $L^1$ estimate uniform in the length of the average, gives the result for complex $L^\infty$ inputs. A uniform essential bound on the error upgrades convergence to mean square. Lean checks both $L^2$ membership and convergence of the $L^2$ norm.

For recurrence, take $p=\mathbb E(1_A\mid\mathcal I_T)$, $q=\mathbb E(1_A\mid\mathcal I_S)$ and $a=\mu(A)$. The limiting measure average is $\int_A pq\,d\mu$. The case $a=0$ is immediate. For $a>0$ use $C_a(p)=a^3/\max(p,a/3)$. Then

$$3a^2\le pq+C_a(p)+C_a(q).$$

If either argument is at most $a/3$, its cost alone suffices. Otherwise the product of the three summands is $a^6$, and arithmetic-geometric mean applies. Conditional expectation gives $\int_A C_a(p)\,d\mu=\int p C_a(p)\,d\mu\le a^3$ and likewise for $q$. Integration over $A$ gives the required $a^3$ lower bound.

See `Mixed.indFinal`, `Mixed.extend`, `Mixed.normLimit`, `Mixed.Recurrence.cond_product_lower` and `Mixed.recurrence`.

## 4. What the specialization uses

For $d(n)=\lfloor n^{(\log n)^c}\rfloor$, $0<c<1/2$, supply the rounded cancellation estimate in Proposition 4.1 of [Ferré Moragues and Koutsogiannis, arXiv:2510.11957v1](https://arxiv.org/pdf/2510.11957v1#page=16), restricted to nonnegative shifts. Alternatively supply the real cancellation of [Theorem 1.4](https://arxiv.org/pdf/2510.11957v1#page=4) with [Definition 2.10](https://arxiv.org/pdf/2510.11957v1#page=8). The second proof performs the index translation and flooring in Lean. Both routes end at [Conjecture 1.7](https://arxiv.org/pdf/2510.11957v1#page=5), with its recurrence stated for $S=T$.

