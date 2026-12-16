# Written on the Wall II conjectures 137, 356, and 402 in Lean 4

[Technical note · 4 pages (PDF)](https://mydum-bsu.github.io/formal-math-papers/2026-graph-conjectures-lean4/paper/paper.pdf) · [Proof explorer · 3 proofs (Live)](https://mydum-bsu.github.io/formal-math-papers/2026-graph-conjectures-lean4/explorer/) · [TeX](paper/paper.tex) · [Lean statements](lean/Statement402.lean) · [Citation](CITATION.cff)

> **Priority & upstream attribution (audited December 16, 2026):** None of these three results is claimed as a first resolution of the benchmark entries. Earlier or concurrent December 2026 resolutions already exist upstream in `google-deepmind/formal-conjectures` and the DeLaViña register:
> - **#402:** issue `#10209` (Dec 11, 2026; `benjaminsenk`) already gave an 11-vertex counterexample and an infinite unbounded-gap family ($n=4t+5, \gamma_2=t+3, \mathrm{RHS}=4, \text{gap}=t-1$), and PR `#10549` (Dec 15, 2026; R. Bethencourt) formalized a 13-vertex counterexample coinciding with our $G_2$.
> - **#356:** DeLaViña register records an unreviewed proof submitted Dec 4, 2026, and PRs `#10486` (Dec 13) & `#10612` (Dec 15, `PALOMAR-2026-12-15-000039`) submit Lean 4 proofs.
> - **#137:** DeLaViña register records an unreviewed proof submitted Nov 24, 2026, and PR `#10389` (Dec 12; L. Ivers) submits a Seinsche-based Lean 4 proof.
>
> We archive these modules transparently as **independent Lean 4 formalizations** (including our alternative windmill-clique infinite refutation family for #402).

| Conjecture | Formalized result (Lean 4, `sorry = 0`, standard axioms only) | LOC | Upstream history (Dec 2026) |
|---|---|---:|---|
| [WOWII #402](lean/WOWII402/Challenge.lean) | **Alternative windmill-clique infinite refutation:** $G_m$ ($n = 4m+5$, $m \ge 2$) satisfies $\mathrm{RHS} \le 4$ and $\gamma_2(G_m) \ge m + 3$, giving gap $\ge m - 1 \to \infty$ (smallest member of this family: $n = 13$). | 650 | Prior 11v cex & distinct infinite family in `#10209` (Dec 11); 13v formal cex matching $G_2$ in `#10549` (Dec 15) |
| [WOWII #356](lean/WOWII356/Challenge.lean) | **Independent proof for all finite trees ($n > 2$):** $\lvert C(T) \rvert \cdot \mathrm{dist}_{\mathrm{avg}}(L) \le \gamma_t(T)$ via diametral total domination, strong-induction leaf-path peeling, and Jordan's bicenter split (sharpness on $P_{4k}$ & double-stars noted analytically outside the Lean target). | 1,672 | Unreviewed Dec 4 register submission; PRs `#10486` (Dec 13) & `#10612` (Dec 15) |
| [WOWII #137](lean/WOWII137/Challenge.lean) | **Independent proof for all finite nontrivial connected graphs:** $4 / p(G^c) \le \mathrm{path}(G)$ via Seinsche's (1974) $P_4$-free cograph dichotomy. | 401 | Unreviewed Nov 24 register submission; PR `#10389` (Dec 12) |

![Unbounded violation gap of the alternative windmill-clique family refuting WOWII Conjecture 402](charts/comparison.svg)

### Reproduce

```sh
./verify.sh
python3 numerical_check.py
```

`./verify.sh` checks the SHA-256 of all three `Challenge.lean` specifications (ported from `formal-conjectures`, monomorphized to `Type`), builds `WOWII356`, `WOWII402`, and `WOWII137`, audits all 481 local declarations against `{propext, Classical.choice, Quot.sound}`, and replays all six library roots through `leanchecker`. `numerical_check.py` independently computes exact tree-DP total domination on $P_{4k}$ ($k = 1 \dots 11$) and 36 double-stars (#356), exhaustively checks $\gamma_2(G_2) = 5 > 4$ and $m = 2 \dots 8$ (#402), and verifies complete, complete bipartite ($K_{a,b}$), and path families (#137).
