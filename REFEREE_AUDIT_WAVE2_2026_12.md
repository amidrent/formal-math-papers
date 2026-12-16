# Pre-submission audit of `2026-star-convex-gd-lyapunov` & `2026-graph-conjectures-lean4`

- **Audit Date:** 2026-12-16
- **Independent Cross-Family Referee:** `gpt-6.3-astra` (read-only sandbox across 3 rounds: initial deep audit, post-fix verification + independent recomputation, and final closing audit). This report records a pre-submission audit; no journal endorsement is implied.
- **Scope:** Full mathematical, numerical, bibliographic, upstream-priority, cryptographic, Lean 4 kernel, and page-by-page visual audit of both Wave 2 packages:
  1. **Package A — Star-Convex GD Preprint:** `2026-star-convex-gd-lyapunov/` (`paper/paper.tex`, `paper/paper.pdf`, 12 pp., 5 Lean 4 theorems A1–A5, 1,599 solution LOC)
  2. **Package B — Graph Conjectures Note:** `2026-graph-conjectures-lean4/` (`paper/paper.tex`, `paper/paper.pdf`, 4 pp., 3 Lean 4 targets WOWII #402/#356/#137, 2,723 solution LOC)

---

## Executive Verdict Summary

| Package | Round 1 Verdict | Defects Caught & Fixed (R1 + R2) | Live Kernel & Sandbox Verification | Post-Fix PDF & Visual Audit | Final Independent Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`2026-star-convex-gd-lyapunov`** (Star-Convex GD, 12 pp.) | `NEEDS_MAJOR_REVISION` (1 Critical, 5 Major, 3 Minor) | **14 real defects fixed** (1 Critical A3 recursion bug in Table 2 & Fig. 1, 6 Major, 7 Minor) | `verify.sh` + `AxiomAudit` (224 decls) + `ar-v6 verify` (`bwrap-unshare-net` + `comparator` + `leanchecker`, `sorry=0`, standard axioms only) + `numerical_check.py` + `sdp_benchmark.py` | 12 A4 pages, 0 warnings, 0 overfull hboxes, 0 Type 3 fonts, 0 overlaps (SHA-256 `4e9271af1d0a...`) | **`READY_FOR_ARXIV`** |
| **`2026-graph-conjectures-lean4`** (WOWII #137/#356/#402 Note, 4 pp.) | `NEEDS_MAJOR_REVISION` (1 Critical, 2 Major, 2 Minor) | **9 real defects fixed** (1 Critical upstream priority history for #402, 3 Major, 5 Minor) | `verify.sh` + `AxiomAudit` (481 decls) + 3× `ar-v6 verify` (`bwrap-unshare-net` + `comparator` + `leanchecker`, `sorry=0`, standard axioms only) + `numerical_check.py` | 4 A4 pages, 0 warnings, 0 overfull hboxes, 0 Type 3 fonts, 0 overlaps (SHA-256 `12b80399b9ec...`) | **`APPROVED_FOR_ARCHIVE`** |

---

## Part I — Audit of `2026-star-convex-gd-lyapunov` (Package A)

### 1.1 Independent Verification Summary
- **Table 2 & Figure 1 (`A-C1`):** Independent 60-digit recomputation verified **40/40** numerical entries in Table 2; direct vector-coordinate extraction (`mutool`) on `paper/figures/fig1_star_convex_rates.pdf` confirmed all 60 points of the A3 curve to max absolute error $7.36 \times 10^{-7}$.
- **Continuous Variational Optimality (`A-M2`):** Independent analytic check verified Remark 3.2 ($\theta = (z/4)^q$, $q = \kappa/(4-\kappa)$, AM–GM monotonicity $\bigl[\theta(a + \frac{z}{4}W)\bigr]' \le 0$, equality $-W_\kappa' = 4\kappa a_\kappa / z^2$) and confirmed explicit separation from the Lean 4 certificate.
- **Finite-Horizon Thresholds (`A-M3`):** Independently verified first strict improvements: A1 beats $2N$ at $N \ge 28$ (real root $27.024$), A2 beats $2N$ at $N \ge 18$ (real root $17.984$), discrete A4 beats $4N+2$ at $N \ge 84$ ($338.056 > 338$ vs.\ $333.845 < 334$ at $N = 83$), closed Lean A4 bound beats $4N+2$ at $N \ge 810$ (real root $809.276$).
- **Independent Gram-SDP Cross-Check (`A-M4`, `A-R2-05`):** Referee independently built a CVXPY 1.9.4 + Clarabel 0.11.1 Gram-SDP matching every reported Unit, Shifted-THG, and Silver SDP number; standalone `sdp_benchmark.py` (`tol_gap_abs = tol_gap_rel = tol_feas = 1e-10`) packaged and verified to reproduce all 20 runs including the 5 `optimal_inaccurate` statuses (Unit $N=20$, Shifted $N \in \{8, 15, 20\}$, Silver $N=15$).

### 1.2 Defects Caught & Resolved (Package A)
1. **[CRITICAL — FIXED, `A-C1`]** Upstream chart generator computed $h_{k+1} = 2A_k/(A_k+1)$ instead of $h_{k+1} = 2A_{k+1}/(A_{k+1}+1)$, under-reporting 9 rows of Table 2 (A3 column) and the A3 curve in Fig. 1. Fixed Table 2 (`2.00, 4.83, 8.03, 14.96, 22.25, 33.48, 52.62, 72.01, 150.56, 229.73`) and regenerated `fig1_star_convex_rates.pdf` (`0378bbb82e00...`).
2. **[MAJOR — FIXED, `A-M1`]** Eq. (3.3) wrote $\Longleftrightarrow$ for completion of the square whereas `LyapunovProofs.quad_nonneg` proves sufficiency ($\Longleftarrow$). Replaced with $\Longleftarrow$.
3. **[MAJOR — FIXED, `A-M2`]** Removed unsupported "algebraic over $\mathbb{Q}(\kappa)$" claim and strict-monotonicity wording; added rigorous 2-line analytical global optimality proof in Remark 3.2 explicitly marked unformalized outside Lean 4.
4. **[MAJOR — FIXED, `A-M3` & `A-R2-02`]** Clearly separated asymptotic inverse-rate coefficients from finite-horizon strict improvement thresholds ($N \ge 28, 18, 84, 810$) across `paper.tex`, package `README.md`, root `README.md`, and `index.html`.
5. **[MAJOR — FIXED, `A-M4` & `A-R2-01`]** Scoped Section 5 explicitly as finite-point SDP relaxation benchmarks without a global star-convex interpolant theorem, disclosed all 5 `optimal_inaccurate` runs, hedged conjectured limits ($6.3496N$, unit-step asymptotic rate in Open Problems), and removed all stale `exact full-PEP` claims from Lean comments and the regenerated Proof Explorer.
6. **[MAJOR — FIXED, `A-M5`]** Synchronized Table 1 SHA-256 digests with actual packaged files and accurately distinguished packaged `verify.sh` from `ar-v6 verify` (`bwrap-unshare-net` + `comparator`).
7. **[MINOR — FIXED, `A-m1..m3`, `A-R2-03..05`]** Fixed even $f$ / odd $g$, strict $1/200$ star-convex margin at $t = 7/10$, open $(1/2, 7/10)$ concavity; fixed $2A_{N-1}/N$ label and $2^{8/3}N$ dimension; replaced `0.013%` with `0.014%` (exact relative difference `0.0133%`); corrected BibTeX authors for `hgjuz26` (Chang He, Wenzhi Gao, Bo Jiang, Madeleine Udell, Shuzhong Zhang, DOI `10.1137/25M1831656`) and journal metadata for `ap25` (*Math. Program.* **213**, 1105–1118, 2025, DOI `10.1007/s10107-024-02164-2`); added standalone `sdp_benchmark.py`.

---

## Part II — Audit of `2026-graph-conjectures-lean4` (Package B)

### 2.1 Independent Verification Summary
- **Upstream Priority Audit (`B-C1`):** Verified live GitHub primary sources: `#10209` (Dec 11, `benjaminsenk`: 11-vertex counterexample AND distinct infinite family $n = 4t+5, \gamma_2 = t+3, \mathrm{RHS} = 4, \text{gap} = t-1$ with 2 max-degree vertices vs.\ our windmill-clique's 3), `#10549` (Dec 15, R. Bethencourt: 13-vertex formal counterexample matching our $G_2$), `#10486` (Dec 13) & `#10612` (Dec 15, `PALOMAR-2026-12-15-000039`) for #356, `#10389` (Dec 12, L. Ivers) for #137, plus unreviewed DeLaViña register submissions (Nov 24 for #137, Dec 4 for #356).
- **Combinatorial & Visual Cross-Check (`B-m2`, `B-R2-03`):** Referee independently compared `exact_tree_total_dom` against brute-force total domination across **5,912 trees** (orders 3–8) with zero discrepancies, verified all 617 vector markers in `fig3_wowii_conj356_trees.pdf` (11 $P_{4k}$ + 31 other paths matching $P_3 \dots P_{44}$), and verified exhaustive brute-force exclusion of all subsets of size 1–4 for $G_2$.

### 2.2 Defects Caught & Resolved (Package B)
1. **[CRITICAL — FIXED, `B-C1` & `B-R2-02`]** Removed all priority/first-resolution framing across `paper.tex`, package `README.md`, `CITATION.cff`, root `README.md`, and `index.html`; transparently credited all five Dec-2026 GitHub issues/PRs (`#10209`, `#10389`, `#10486`, `#10549`, `#10612`) and both unreviewed DeLaViña register dates (Nov 24, Dec 4); scoped contribution strictly as independent Lean 4 formalizations and an alternative windmill-clique infinite refutation family for #402; updated `index.html` section heading so the note is clearly separated from original preprints.
2. **[MAJOR — FIXED, `B-M1`]** Segregated $P_{4k}$ and double-star sharpness for #356 explicitly into Remark 3.2 as an unformalized analytical note outside `Challenge.wowii_conj356`.
3. **[MAJOR — FIXED, `B-M2` & `B-R2-01`]** Replaced all false `verbatim` claims in `paper.tex` and all three `WOWII*/Challenge.lean` files with accurate port descriptions (monomorphized `Type*` → `Type`, and #402 negated on `Fin n` with parametric `gap`), updated `specs.sha256` and Table 1, and regenerated the 3-proof Explorer via live `ar-v6 verify`.
4. **[MINOR — FIXED, `B-m1`, `B-m2`, `B-R2-03`, `B-R2-04`]** Tightened LeafPathDecomp description ($|S| \ge 2$, excluding root from relative leaves, singleton frontier components); hoisted `s_any` and `s_no_parent` outside `min(...)` comprehensions in `numerical_check.py` for true $O(n)$ tree-DP, added exhaustive $\gamma_2(G_2) = 5$ and $K_{a,b}$ checks, and specified $P_{4k}$ ($k=1 \dots 11$) and $P_3 \dots P_{44}$; separated module paths (`WOWII*.Solution.Main`) from Lean declaration names (`Solution.Main.wowii_conj*`) in `paper.tex`.

---

## Final Packaged Cryptographic Ledger (2026-12-16)

| Artifact | Full SHA-256 | Verification |
|---|---|---|
| `2026-star-convex-gd-lyapunov/lean/StarConvex/Challenge.lean` | `f7382eed2d4444c3ac16a8026a5677a3c4640f2c5f67dc051514c6991d1fb62d` | `verify.sh` + `ar-v6 verify` (`bwrap-unshare-net`, `comparator`, `leanchecker`), 224 decls |
| `2026-star-convex-gd-lyapunov/lean/StarConvex/Solution/MasterVariational.lean` | `53fc52183ee9b5d69f4ca6d704af656244aef40a97a81cff7eba946c662221a8` | 703 LOC |
| `2026-star-convex-gd-lyapunov/lean/StarConvex/Solution/LyapunovProofs.lean` | `e6a724b81d6bb2a1405fbd8c2d267a2398c77c4d6711b65211a135f104873247` | 675 LOC |
| `2026-star-convex-gd-lyapunov/lean/StarConvex/Solution/NonconvexWitness.lean` | `c0ee68bd589219ddffc378229649cd5206aaae58713dd985f9c6f6e3e08816e3` | 196 LOC |
| `2026-star-convex-gd-lyapunov/lean/StarConvex/Solution/Main.lean` | `00c7b7cb2892732dbb41315eb9d2d8e638244144dcf84025dd40b7a512d22b64` | 25 LOC |
| `2026-star-convex-gd-lyapunov/paper/paper.pdf` | `4e9271af1d0ac7a6e21fbf75dc2236781547ac614d59739e7d4005a0361fa61a` | 12 pp. A4, 0 warnings, 0 overfulls, 0 Type 3 |
| `2026-graph-conjectures-lean4/lean/WOWII402/Challenge.lean` | `6c94920e2fe40e90099a9a4e1a98f9f7f88e69ab6cfd2238b57a387f03fc2d6b` | `verify.sh` + `ar-v6 verify`, 225 decls |
| `2026-graph-conjectures-lean4/lean/WOWII356/Challenge.lean` | `b72146a6c6b30669edf1a2a76c3edf9ff7d207cc0ffce8bc28c58500f832747e` | `verify.sh` + `ar-v6 verify`, 217 decls |
| `2026-graph-conjectures-lean4/lean/WOWII137/Challenge.lean` | `c1ebc1526e4dd96b13ff76f802edf517db8d6f9ace8662d296ce10be78dd60da` | `verify.sh` + `ar-v6 verify`, 39 decls |
| `2026-graph-conjectures-lean4/paper/paper.pdf` | `12b80399b9ecdcf7b5cf9b48e84ddfb2cb68508834a8b7ab28b031f345c74b97` | 4 pp. A4, 0 warnings, 0 overfulls, 0 Type 3 |
