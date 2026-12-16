# Decreasing-weight Lyapunov bounds for star-convex gradient descent

[Preprint · 12 pages (PDF)](https://mydum-bsu.github.io/formal-math-papers/2026-star-convex-gd-lyapunov/paper/paper.pdf) · [Proof explorer (Live)](https://mydum-bsu.github.io/formal-math-papers/2026-star-convex-gd-lyapunov/explorer/) · [TeX](paper/paper.tex) · [Lean statements](lean/Statement.lean) · [Citation](CITATION.cff)

Let $(f, g)$ be $L$-smooth and star-convex at a global minimizer $x_*$ on an arbitrary real inner product space $E$ (`SmoothStarConvexOn L f g xStar`), with gradient steps $x_{k+1} = x_k - (h_k / L)\, g(x_k)$. Classical constant-weight Lyapunov analyses ($W_k \equiv 1$) yield $f(x_N) - f(x_*) \le L \lVert x_0 - x_* \rVert^2 / (2N)$. Letting the distance weight $W_k$ decrease monotonically along the closed-form Euler–Lagrange extremal unlocks strict constant-factor speedups certified end-to-end in Lean 4.

| Setting | Classical benchmark | Certified Lean 4 result |
|---|---|---|
| Unit-step GD ($h \equiv 1$), elementary descent lemma | $2N$ | $2^{5/3}(N-10)$ for $N \ge 11$; asymptotic slope $2^{5/3} \approx 3.1748 > 3.174$ (**+58.7%**, beats $2N$ for $N \ge 28$) |
| Unit-step GD ($h \equiv 1$), midpoint (THG) smoothness | $2N$ | $2(8/3)^{3/5}(N-8)$ for $N \ge 9$; asymptotic slope $2(8/3)^{3/5} \approx 3.6026 > 3.602$ (**+80.1%**, beats $2N$ for $N \ge 18$) |
| Exact zero-slack increasing steps $h_k^* = 2A_k/(A_k+1) \uparrow 2^-$ | $2N$ | $2A_{N-1}$ for all $N \ge 1$ with $2A_{N-1}/N \to 4$ (exact $2\times$ asymptotic speedup) |
| 6-step unit warmup + $h = 7/4$, elementary descent lemma | Smooth convex unit-step GD ($4N+2$) | $\frac{7}{2}\cdot 16^{1/15}(N-40)$ for $N \ge 41$; asymptotic slope $\approx 4.2106 > 4.21 > 4$ (discrete Lyapunov beats $4N+2$ at $N \ge 84$; closed Lean bound at $N \ge 810$) |
| 1D $C^{1,1}$ nonconvex witness ($N = 1, h = 1$) | Smooth convex ceiling $1/6 \approx 0.1667$ | Exact $f(x_1) - f(0) = \frac{41}{200} L R^2 = 0.205\, L R^2$ (**+23.0%**) |

![Inverse worst-case suboptimality versus horizon for L-smooth star-convex gradient descent](charts/comparison.svg)

### [Theorems A1–A5 · Star-convex gradient descent](lean/StarConvex/Challenge.lean)

For any curvature gain $\kappa \in (0, 2)$, the continuous variational problem $\max a(1)$ subject to $a'(s) = W(s) + \sqrt{\kappa (-W'(s))\, a(s)}$ with $W(0)=1, W(1)=0$ is attained by a closed-form power-law extremal with terminal amplification $(4/\kappa)^{\kappa/(4-\kappa)}$ (proved analytically in the preprint; Lean 4 certifies the explicit profile and its discrete transfer). A four-line discrete mean-value induction (`StarConvex/Solution/MasterVariational.lean`) transfers this continuous solution to finite horizons $N > c$ for any offset $c \ge 2 + 8/\kappa$, delivering Theorems A1 ($\kappa=1$), A2 ($\kappa=3/2$), and A4 ($\kappa=1/4$ after 6 unit warmup steps). Theorem A3 uses exact zero-slack accumulation $A_k(2 - h_k^*) = h_k^*$ for all $N \ge 1$, and Theorem A5 exhibits an explicit even $C^{1,1}$ witness (odd gradient) on $\mathbb{R}$.

Two additional Clarabel finite-point PEP-SDP observations—a shifted-iterate increasing regime reaching $1/P(20) = 111.53$ (conjectured continuous limit $2^{8/3}N \approx 6.3496N$) and a $290\times$ SDP relaxation gap growth for Altschuler–Parrilo Silver stepsizes ($h_k > 2$) at $N=15$—are explicitly segregated in the preprint as computational relaxation observations outside the Lean 4 certificate.

### Reproduce

Run either command here with [the repository prerequisites](../README.md#reproduce-the-collection).

```sh
./verify.sh
python3 numerical_check.py
python3 sdp_benchmark.py   # optional: requires cvxpy + clarabel + numpy (Table 2 SDP runs)
```

The first checks the pinned `Challenge.lean` SHA-256, builds all Lean 4 modules, audits every local declaration against `{propext, Classical.choice, Quot.sound}`, and replays the compiled modules through `leanchecker`. The second independently tests the exact rational constants, discrete variational recursion, 60-digit precision $h_k^*$ schedule up to $N = 1001$, and 3,721 rational smoothness/star-convexity pairs of the Theorem A5 witness. The optional third script reproduces all Table 2 Clarabel finite-point PEP-SDP relaxation values and solver statuses (`tol = 1e-10`).
