# Hierarchy collapse in robust optimization and guaranteed control

[Preprint · 17 pages (PDF)](https://mydum-bsu.github.io/formal-math-papers/2026-robust-aro-hierarchies/paper/paper.pdf) · [Proof explorer (Live)](https://mydum-bsu.github.io/formal-math-papers/2026-robust-aro-hierarchies/explorer/) · [TeX](paper/paper.tex) · [Lean statements](lean/Statement.lean) · [Citation](CITATION.cff)

### [Theorem 3.2 · Sherali–Adams versus Lasserre](lean/Robust/Hierarchy/Challenge.lean)

Minimize $\eta$ on $0\le x\le1$, $\sum_i x_i\le2$, with recourse $y\ge\max(0,1-\sum_i x_i)$ and $y+x_i\le\eta$ for every $i$. For $n\ge2$ the adaptive and affine optima are $1$ and $3/2$. On binary vertices, $y=1-\sum_i x_i+\sum_{i<j}x_i x_j$ attains $1$.

| Benchmark | Exact certificate on this family |
|---|---|
| Sherali–Adams, rule degree $\le k+1$, $n\ge3$ | $(3n-k)/(2n)$ for $0\le k\le n-2$, then $1$ at $k=n-1$ |
| Lasserre, rule degree $\le2$ | $10/9$ at level 2 for $n\ge4$, then $1$ at level 3 for $n\ge3$ |
| Lu–Sturt’s linear support bound for box inventory | Under a shared budget of two, every exact optimum needs quadratic support |
| Goel–Hassibi’s dynamic control framework | Scalar terminal cost yields a closed form and a sharp linear feedback boundary |

![Number of levels to reach the adaptive value on the budget-two family](charts/comparison.svg)

The cones act on Boolean polynomials. The rank separation is $\Theta(n)$ versus constant for the stated degree limits. Section 3 adapts the Grigoriev and Kurpisz–Leppänen–Mastrolilli pseudo-moments to a feasible adjustable LP. The level-two barrier concerns quadratic recourse.

**[4.1 · Inventory](lean/Robust/P6/Challenge.lean)**. For $T\ge3$, $0<h<c$, zero baseline and budget two, the attained optimal linear decision rule (LDR) value is

$$
2c+h(T-1)+\frac{h(c-h)(T-3)}{c+h(T-1)}.
$$

The minimum number of nonzero slopes in raw demand coordinates is $\binom{T}{2}$ for $T=3,4$ and $\binom{T}{2}-2$ thereafter. For $T\ge4$ the adaptive value $2c+h(T-1)$ is strictly lower and the lag cost $c+hT+2(c-h)$ strictly higher. The [dual certificate](lean/Robust/P6/Solution/DualCertificate.lean) matches the primal value exactly.

**[5.1 · Three-stage recourse](lean/Robust/P5/Challenge.lean)**. Global causal feasibility with fixed recourse gives a shared first affine rule across sheared simplex charts with a common invertible base map and invertible fiber maps. On $0\le w,\ |x|+w\le t\le1$, the first decision sees only $(x,t)$. The constraints $|x|\le u\le t-w$ admit $u=|x|$ and local affine rules of radius $1/2$ at $(\pm1,1,0)$, yet none in any positive-radius neighborhood of the apex.

**[6.1–6.4 · Lifting and information](lean/Robust/Lifting/Challenge.lean)**. On the rank-one box system for $d\ge2$, sums of functions each missing a coordinate cost at least $4d$. One hinge on $\sum_i x_i$ at $d-2$ attains $4d-2$. Uniform knots attain the classical parabola error $1/(k+1)^2$. For diagonal modes the causal minus prefix-maximin gap is $\sum_i\alpha_i\min\{(R_i-S_i)_+,(P_i-|X_i|)_+\}$, with nonnegative weights, drift $X$, prefix disturbance and control radii $R,P$ and suffix control radius $S$.

**[7.1 · Dynamic regret](lean/Robust/Regret/Challenge.lean)**. Let $x_{t+1}=a_t x_t+u_t+w_t$, $x_0=0$, $T\ge1$ and $J=\sum_t u_t^2+q x_T^2$ for $q>0$. Let $P_t,S_t$ be inclusive prefix and suffix sums of $(\prod_{j>i}a_j)^2$ over $i$, and $A=S_0$. The exact strictly causal minimax regret per disturbance energy is $\max_t q^2P_tS_t/[(1+qA)(1+qS_{t+1})]$, attained with a sum-of-squares certificate. At unit gains and $q\ge(T-2)/T$, memoryless linear feedback attains it iff $q\ge T-2$. At $T=2$, certainty-equivalent LQR is strictly suboptimal for $a_1\ne0$.

### Reproduce

Run either command here with [the repository prerequisites](../README.md#reproduce-the-collection).

```sh
./verify.sh
python3 numerical_check.py
```

The numerical script checks moment positivity, primal and dual identities, the apex and parity obstructions, modal gaps and exact regret factorizations. See [the audit](../REFEREE_AUDIT_2026_12.md) for the distinctions between these results and prior work.
