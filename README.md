# Formal optimization results

Two December 2026 preprints with **seven main theorems in Lean 4**. Open the [collection](index.html) locally or follow the links below.

| Paper and domain | Earlier benchmark → result | Lean 4 | Read and explore |
|---|---|---|---|
| [Extragradient and the no-hedging dichotomy](2026-pep-extragradient-dichotomy/) · Performance estimation | GLG’s $4/(N+4)$ → exact $P(N)\sim 1/N$ for increasing steps, a fourfold asymptotic improvement. Unit steps uniquely minimize the cocoercive worst case. At $N=3$ it exceeds the Silver gradient bound by a factor greater than 3.58. | [2 theorems](2026-pep-extragradient-dichotomy/lean/Statement.lean) · `sorry=0` · standard axioms only | [PDF · 16 pp.](2026-pep-extragradient-dichotomy/paper/paper.pdf) · [Explorer](2026-pep-extragradient-dichotomy/explorer/index.html) |
| [Hierarchy collapse and guaranteed control](2026-robust-aro-hierarchies/) · Adaptive robust optimization | Budget-two LP with affine value $3/2$ and adaptive value $1$. Sherali–Adams reaches $1$ at level $n-1$, Lasserre with quadratic rules at level $3$. A shared inventory budget forces quadratic support. | [5 theorems](2026-robust-aro-hierarchies/lean/Statement.lean) · `sorry=0` · standard axioms only | [PDF · 17 pp.](2026-robust-aro-hierarchies/paper/paper.pdf) · [Explorer](2026-robust-aro-hierarchies/explorer/index.html) |

## Reproduce both papers

```sh
./verify.sh
```

Use Bash, Git, [elan](https://github.com/leanprover/elan) and Python 3.8+. The first run needs network access for Lean and Mathlib. Each explorer also works offline. Download the repository and open `index.html` to use it.

The PDFs give the mathematical arguments. Each `Statement.lean` binds the compiled proofs to the original, hash-checked propositions. The script builds with Lake, runs `#print axioms` and checks every local declaration against `propext`, `Classical.choice` and `Quot.sound`. It independently replays local modules with the toolchain’s `leanchecker` when available and reports a skip otherwise. Python tests finite witnesses. Formal guarantees cover the Lean propositions.

[Pre-submission audit](REFEREE_AUDIT_2026_12.md) · [MIT license](LICENSE)
