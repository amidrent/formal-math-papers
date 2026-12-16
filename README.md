# Formal math papers

> **🌐 Live Showcase & Interactive Proof Explorers:** [https://mydum-bsu.github.io/formal-math-papers/](https://mydum-bsu.github.io/formal-math-papers/)

Machine-verified research preprints and formalization notes with **19 theorems certified in Lean 4** across optimization, adaptive robust control, and graph theory. Open the [live collection on GitHub Pages](https://mydum-bsu.github.io/formal-math-papers/) or follow the direct links below.

## Original research preprints

| Paper and domain | Earlier benchmark → result | Lean 4 | Read and explore (GitHub Pages) |
|---|---|---|---|
| [Extragradient and the no-hedging dichotomy](2026-pep-extragradient-dichotomy/) · Performance estimation | GLG's $4/(N+4)$ → exact $P(N)\sim 1/N$ for increasing steps, a fourfold asymptotic improvement. Unit steps uniquely minimize the cocoercive worst case; at $N=3$ it exceeds the Silver gradient bound by $>3.58\times$. | [2 theorems](2026-pep-extragradient-dichotomy/lean/Statement.lean) · `sorry=0` · standard axioms only | [PDF · 16 pp.](https://mydum-bsu.github.io/formal-math-papers/2026-pep-extragradient-dichotomy/paper/paper.pdf) · [Explorer](https://mydum-bsu.github.io/formal-math-papers/2026-pep-extragradient-dichotomy/explorer/) |
| [Hierarchy collapse and guaranteed control](2026-robust-aro-hierarchies/) · Adaptive robust optimization | Budget-two LP with affine value $3/2$ and adaptive value $1$: Sherali–Adams reaches $1$ iff $k=n-1$, Lasserre over quadratic rules at level $3$. Shared inventory budget forces $\Omega(T^2)$ LDR support; exact $q \ge T-2$ linear Markov regret boundary. | [5 theorems](2026-robust-aro-hierarchies/lean/Statement.lean) · `sorry=0` · standard axioms only | [PDF · 17 pp.](https://mydum-bsu.github.io/formal-math-papers/2026-robust-aro-hierarchies/paper/paper.pdf) · [Explorer](https://mydum-bsu.github.io/formal-math-papers/2026-robust-aro-hierarchies/explorer/) |
| [Decreasing-weight Lyapunov bounds for star-convex GD](2026-star-convex-gd-lyapunov/) · Nonconvex optimization | Textbook $2N$ → closed-form variational asymptotic bounds $2^{5/3}N\approx 3.175N$ (+58.7%, beats $2N$ for $N\ge 28$) and $2(8/3)^{3/5}N\approx 3.603N$ (+80.1%, beats $2N$ for $N\ge 18$), exact $h_k^*\uparrow 2^-$ ($4N$), warmup+$7/4$ ($4.211N > 4N$; discrete beats $4N+2$ at $N\ge 84$, closed Lean bound at $N\ge 810$), and 1D $C^{1,1}$ witness $41/200 > 1/6$. | [5 theorems (A1–A5)](2026-star-convex-gd-lyapunov/lean/Statement.lean) · `sorry=0` · standard axioms only | [PDF · 12 pp.](https://mydum-bsu.github.io/formal-math-papers/2026-star-convex-gd-lyapunov/paper/paper.pdf) · [Explorer](https://mydum-bsu.github.io/formal-math-papers/2026-star-convex-gd-lyapunov/explorer/) |
| [Two-stage selection under a continuous relative budget](2026-two-stage-robust-selection/) · Robust optimization | Strong NP-completeness for each fixed positive rational budget, exact search for bounded quotas and an FPTAS. The sharp binary-to-fractional ratio is $1/[1-(1-1/n)^n]$ for positive LP values. Complexity bounds are paper arguments. | [4 theorems (H, P, A, R)](2026-two-stage-robust-selection/lean/Statement.lean) · `sorry=0` · standard axioms only | [PDF · 26 pp.](https://mydum-bsu.github.io/formal-math-papers/2026-two-stage-robust-selection/paper/paper.pdf) · [Explorer](https://mydum-bsu.github.io/formal-math-papers/2026-two-stage-robust-selection/explorer/) |

## Graph theory & formal-conjectures notes

| Note and domain | Formalized result and upstream status | Lean 4 | Read and explore (GitHub Pages) |
|---|---|---|---|
| [Written on the Wall II conjectures 137, 356, and 402](2026-graph-conjectures-lean4/) · Graph theory | Independent Lean 4 formalizations (**no priority claim**): **alternative windmill-clique infinite refutation of #402** ($G_m$, $n=4m+5$, gap $\ge m-1 \to \infty$; prior 11v cex & distinct infinite family in `#10209`, Dec 11; 13v formal cex matching $G_2$ in `#10549`, Dec 15), plus independent proofs of **#356** (all finite trees; unreviewed register Dec 4, PRs `#10486`/`#10612`) and **#137** (Seinsche dichotomy; unreviewed register Nov 24, PR `#10389`). | [3 theorems](2026-graph-conjectures-lean4/lean/Statement356.lean) · `sorry=0` · standard axioms only | [PDF · 4 pp.](https://mydum-bsu.github.io/formal-math-papers/2026-graph-conjectures-lean4/paper/paper.pdf) · [Explorer](https://mydum-bsu.github.io/formal-math-papers/2026-graph-conjectures-lean4/explorer/) |

## Reproduce the collection

```sh
./verify.sh
```

Use Bash, Git, [elan](https://github.com/leanprover/elan), and Python 3.12 (`python3` and `python3.12`). Paper 04 requires `leanchecker` in the pinned toolchain. The first run needs network access to fetch cached Mathlib oleans (`v4.35.0-rc2`). Every Proof Explorer works completely offline. Regenerate the Monograph plots and links with `python3 scripts/build_showcase_data.py`; `./verify.sh` checks the saved JSON, local targets and showcase CSP without rewriting them.

Each package pins the SHA-256 of its unmodified `Challenge.lean` specification in `lean/specs.sha256`, compiles with Lake, runs `#print axioms` plus a programmatic audit verifying every local declaration uses only `{propext, Classical.choice, Quot.sound}`, replays all local modules through `leanchecker` when installed, and executes independent rational/high-precision Python cross-checks (`numerical_check.py`). Formal guarantees cover the Lean propositions.

[Wave 1 pre-submission audit](REFEREE_AUDIT_2026_12.md) · [Wave 2 pre-submission audit](REFEREE_AUDIT_WAVE2_2026_12.md) · [MIT license](LICENSE)
