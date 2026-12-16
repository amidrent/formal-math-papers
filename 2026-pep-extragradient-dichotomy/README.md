# Increasing steps and the no-hedging dichotomy

[Preprint · 16 pages (PDF)](https://mydum-bsu.github.io/formal-math-papers/2026-pep-extragradient-dichotomy/paper/paper.pdf) · [Proof explorer (Live)](https://mydum-bsu.github.io/formal-math-papers/2026-pep-extragradient-dichotomy/explorer/) · [TeX](paper/paper.tex) · [Lean statements](lean/Statement.lean) · [Citation](CITATION.cff)

Measure the last squared residual in units of $L^2 R^2$, where $F(x_*)=0$, $R=\lVert x_0-x_*\rVert$ and $L>0$. The upper bounds hold in every real inner product space for every $N\ge1$. Planar examples attain the worst cases.

| Setting | Earlier result | Certified result |
|---|---|---|
| Monotone, $L$-Lipschitz $F$ | Gorbunov–Loizou–Gidel (2022), $4/(N+4)$ | Exact $P(N)<\min\{4/(3N),4/(N+4)\}$ for the schedule below |
| $1/L$-cocoercive $F$ | Gu–Yang (2020), tight unit-step rate $C_N$ | Strict penalty for every other predetermined schedule in $\mathbb R^N$ |
| Smooth convex gradients, $N=3$ | Altschuler–Parrilo’s Silver steps | A rank-one certificate puts the gradient bound below $C_3/3.58$ |

![Normalized squared residual versus horizon for the increasing schedule and the GLG bound](charts/comparison.svg)

### [Theorem 3.2 · Extragradient](lean/Pep/EG/Challenge.lean)

Take $y_k=x_k-g_k F(x_k)/L$ and $x_{k+1}=x_k-g_k F(y_k)/L$. Start with $P_0=1$, $P_1=3/4$, $P_2=9/16$ and $g_0=g_1=1/\sqrt2$. For $k\ge2$ choose the smaller root $P_{k+1}$ of $P_k(1-P_{k+1}+P_{k+1}^2)=P_{k+1}$ and $g_k=\sqrt{1-P_{k+1}}$.

The exact worst case is $P_N$, attained by $F(z)=iLz$. Since $1/P_{k+1}-1/P_k=1-P_{k+1}$ for $k\ge2$, one has $NP_N\to1$, a **fourfold improvement in the asymptotic bound**. At three steps, $P_3=(25-\sqrt{301})/18<\gamma^3<4/7$, where $\gamma=1/\psi>0$ solves $\gamma^3+\gamma^2=1$ and $\psi$ is the plastic constant. The constant schedule $g_k=\gamma$ has exact rate $\gamma^3$ at $N=3$. Global schedule optimality is open.

### [Theorem 4.2 · No hedging](lean/Pep/Coco/Challenge.lean)

Assume $\lVert F(x)-F(y)\rVert^2\le L\langle F(x)-F(y),x-y\rangle$. For forward steps $x_{k+1}=x_k-h_k F(x_k)/L$ and $R>0$, a planar rotation and scaling realizes

$$
C_N\prod_{k=0}^{N-1}\left(1+\frac{(1-h_k)^2}{N}\right),\qquad C_N=\frac{N^N}{(N+1)^{N+1}}.
$$

Each factor exceeds one for $h_k\ne1$. Unit steps attain the matching upper bound $C_N$, so the all-ones vector is uniquely minimax in the schedule space $\mathbb R^N$. Smooth convex gradients satisfy cocoercivity, yet $(\sqrt2,2,\sqrt2)$ guarantees $(3-2\sqrt2)^2$ on that subclass. With $C_3=27/256$, the ratio $C_3/(3-2\sqrt2)^2$ exceeds 3.58.

The original Lean propositions give the eventual upper bound on $NP_N$ and a strict factor 3.5. Two short corollaries in [Statement.lean](lean/Statement.lean) complete the limit argument and certify the stronger 3.58 comparison.

### Reproduce

Run either command here with [the repository prerequisites](../README.md#reproduce-the-collection).

```sh
./verify.sh
python3 numerical_check.py
```

The first checks the proof modules, pinned statements and axioms, then runs kernel replay when available. The second tests the recurrence, skew trajectories, algebraic constants, rotation penalty and all coefficients of the gradient certificate.
