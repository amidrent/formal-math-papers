# Two-stage selection under a continuous relative budget

**Dmitry Mayorov** · Faculty of Applied Mathematics and Computer Science, Belarusian State University, 4 Nezavisimosti Ave., Minsk 220030, Belarus

[Preprint · 26 pages (PDF)](https://mydum-bsu.github.io/formal-math-papers/2026-two-stage-robust-selection/paper/paper.pdf) · [Proof explorer](https://mydum-bsu.github.io/formal-math-papers/2026-two-stage-robust-selection/explorer/) · [TeX](paper/paper.tex) · [Lean statements](lean/Statement.lean) · [Citation](CITATION.cff)

Buy a subset now at costs $C_i$. Nature sees it and spends **one** continuous budget $0\le\delta_i\le1$, $\sum_i\delta_i\le\Gamma$ across all groups. After observing the prices $c_i+D_i\delta_i$, complete each quota with distinct remaining items. Both purchases are binary. With two identical items $(C,c,D)=(2,0,1)$ and quota and budget one, splitting the budget equally forces cost $1/2$. Committing to a late item before seeing prices would cost $1$.

### [Four formal targets · H, P, A and R](lean/OPR14/Challenge.lean)

| Result | What Lean checks | What the paper adds |
|---|---|---|
| [H · Reduction](lean/OPR14/Flat.lean) | Existence of codes and the bounded integer game fixed by **every** valid code, with common first price and any positive rational budget | Strong NP-completeness even for one group, including polynomial construction and NP membership |
| [P · Exact scan](lean/OPR14/Exact.lean) | A global price grid attains the optimum with a price-only binary policy | Local event count, bit complexity and XP time for bounded maximum quota, not an FPT result |
| [A · Approximation](lean/OPR14/Accelerated.lean) | Feasible basic and accelerated bounds within $1+\epsilon$ of optimum, including zero optima | FPTAS, pruning, tie rules and $O(n^2/\epsilon^2)$ exact rational operations for the accelerated scheme |
| [R · LP comparison](lean/OPR14/Geometric.lean) | Attained optima, both inequalities and a matching integer family for every $n\ge1$ | The limit and transfer to more general uncertainty sets |

**Corollary P′ is paper-only.** Section 4.1 combines quota and distinct positive width counts through $\max_j\min(p_j,d_j)$. See the [solver](opr14/widths.py) and [checks](receipts/widths.json). Neither program extraction nor the complexity classifications are Lean claims.

For the optimum $V$ and fractional first-stage LP value $L_*$,

$$
\bigl[1-(1-1/n)^n\bigr]V\le L_*\le V.
$$

![Sharp ratio by size, with the three-item example marked](charts/comparison.svg)

When $L_*>0$, the sharp ratio tends to $e/(e-1)$. Three items already give $V=9$ and $L_*=19/3$. This compares binary and fractional decisions, not static and adaptive costs. Sections 8–9 distinguish the formal results from the paper arguments, discuss earlier contributions and compare the timing of decisions in the cited models. The citation screen is not a priority claim.

### Reproduce

Run here with Bash, Git, Python **3.12**, and [elan](https://github.com/leanprover/elan) with the [pinned Lean toolchain](lean/lean-toolchain) including `leanchecker`. No parent project is needed.

```sh
./verify.sh
# Or, offline with the toolchain installed and a hydrated, pinned .lake:
LAKE_NO_CACHE=true ARO_LEAN_LAKE_DIR=/path/to/.lake ./verify.sh
# Numerical certificates alone, standard library only:
python3.12 -I -S -B numerical_check.py
```

The offline path copies `packages/` into a private `lean/.lake` on first use (allow about 8 GiB). Otherwise Lake retrieves the reachable Mathlib cache. The [pin list](lean/specs.sha256) covers the challenge, all five model files, toolchain and Lake inputs. The 43 original modules are retained; four model splits, `Challenge` and `Statement` bring the audit to 49 modules and 1,299 declarations, including generated ones. [AxiomAudit](lean/AxiomAudit.lean) permits only `propext`, `Classical.choice` and `Quot.sound`. The verifier requires kernel replay, checks [304 library theorems](lean/Inventory.lean), calibrates [the singleton control](lean/controls/Vacuity.lean) and rejects seven mutations at their intended diagnostics.

The [standalone numerical reader](numerical_check.py) checks all 613 distinct instances, 32,743 legal early masks and 57 zero optima. Attacks give lower bounds; price and mass certificates give upper bounds. It reconstructs [the exact results](receipts/bounds.csv), not historical CPU times. To regenerate and compare the certificates with the packaged solvers:

```sh
python3.12 -S -B -m opr14.make_certificates
python3.12 -S -B -m opr14.check_widths
```

Optional diagnostics: install [requirements.txt](requirements.txt) in a Python 3.12 environment and run `python -m pytest -q opr14` or `python -B -m opr14.replay`. The historical timing receipt records the [original driver](receipts/timing_driver.py.txt); [the relocated driver](opr14/benchmark.py) reads the same inputs. Historical pre-study calibration is not rerun.

### Manuscript and evidence

- [Local PDF](paper/paper.pdf) · [Offline explorer](explorer/index.html) · [Evidence ledger](paper/audit/ledger.csv) · [Counterexamples](GRAVEYARD.md).
- To typeset the checked-in TeX, run `pdflatex -no-shell-escape paper.tex` three times in `paper/`. Only `paper.tex` is required: both TikZ figures and their data are inline. To regenerate all six derived files from [Markdown](OPR14_TECHNICAL_REPORT.md), use `python3.12 paper/build.py` with Pandoc 3.9 and TeX Live (pdfTeX 1.40.25 for byte comparison); add `--check` for a read-only comparison.
- `python3.12 paper/audit.py` requires Poppler and checks 247 anchors and file hashes. `python3.12 explorer/build.py --check` checks the embedded Lean excerpts, numerical data and SVG. External source PDFs are not redistributed.
- The four `receipts/comparator-*.json` files record **separate** sandbox checks, not a dependency of `verify.sh`. The comparator mounts the frozen challenge as `Challenge` and the proof file as `Solution`, changing only `import OPR14.Challenge` to `import Challenge` in the latter. It uses the locally built library. These are signature and kernel checks, not an independent mathematical review.
