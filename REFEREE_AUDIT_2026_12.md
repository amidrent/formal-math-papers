# Preprint audit of `program_b_2026` & `pep_dichotomy_2026`

- **Audit Date:** 2026-12-15
- Two internal review roles covered the proofs and editorial checks. This report records a pre-submission audit. No journal endorsement is implied.
- **Scope:** Full mechanical, mathematical, bibliographic, and page-by-page visual audit of BOTH preprints:
  1. **BSU Robust Optimization Preprint (`program_b_2026`):** `2026-robust-aro-hierarchies/paper/paper.tex` & `paper.pdf` (17 pages, 5 Lean 4 theorems)
  2. **PEP Dichotomy Preprint (`pep_dichotomy_2026`):** `2026-pep-extragradient-dichotomy/paper/paper.tex` & `paper.pdf` (16 pages, 2 Lean 4 theorems)

---

> Historical report from the supplied sources. Paths refer to the packaged files. Status labels and line numbers describe the original review. See the [verification instructions](README.md#reproduce-both-papers) to reproduce the current checks.

## Executive Verdict Summary

| Preprint | Pre-Audit Status | Bugs Caught & Fixed | Post-Fix Zero-Drift Check | Post-Fix Build & Visual Audit | Submission Readiness Verdict |
| :--- | :--- | :---: | :---: | :--- | :--- |
| **`program_b_2026`** (BSU Robust Opt. & Guaranteed Control, 17 pp.) | `NEEDS_MAJOR_REVISION` (witness/formula fabrication in proof sketches, linear-vs-nonlinear Markov overclaim, unformalized claim inside Theorem 6.1, 2 figure overlaps) | **9 real defects fixed** (1 Critical, 2 Major, 4 Moderate, 2 Visual figure overlaps) | **PASS** (5 / 5 theorems exact-matched to `Challenge.lean`; all 5 SHA-256 + LOC + axioms verified; Eq. (3.9) SOS & Table 2 OPR-14 verified to `0` residual) | 17 full A4 pages, `0` LaTeX errors, `0` undefined refs/cites, `0` overfull hboxes, `0` figure overlaps (SHA-256 `3aa6154353a9...`) | **`READY_FOR_ARXIV`** |
| **`pep_dichotomy_2026`** (Increasing-EG & Cocoercive No-Hedging, 16 pp.) | `NEEDS_MINOR_REVISION` (BibTeX `O(1/K)`→`o(1/k)` case-mangle, 2 unmeasured Table 2 error entries, eq. (4.10) quotient split ambiguity, uncited Lean/Mathlib entries) | **5 real defects fixed** (1 Critical numeric honesty, 1 Moderate BibTeX bug, 1 Moderate algebraic quotient clarification, 2 Minor polish) | **PASS** (2 / 2 theorems exact-matched to `Challenge.lean`; both SHA-256 + LOC + axioms verified; all Clarabel PEP-SDP & SymPy checks re-executed cleanly) | 16 full A4 pages, `0` LaTeX errors, `0` undefined refs/cites, `0` overfull hboxes, `0` figure overlaps, `0` Type 3 fonts (SHA-256 `233de1daa026...`) | **`READY_FOR_ARXIV`** |

---

## Part I — Audit of `program_b_2026` (BSU Robust Optimization Preprint)

- **Target Files:** `2026-robust-aro-hierarchies/paper/{paper.tex, paper.pdf, references.bib, figures/*.pdf}`
- **Audited Lean 4 Specifications (`2026-robust-aro-hierarchies/lean/Robust/*/Challenge.lean`):**
  1. `Hierarchy/Challenge.lean` (`f4ceea6c9c22`, 3,684 Solution LOC)
  2. `P6/Challenge.lean` (`95dec22316c6`, 3,191 Solution LOC)
  3. `P5/Challenge.lean` (`f5d7269abe16`, 792 Solution LOC)
  4. `Lifting/Challenge.lean` (`554ad34e39f6`, 1,815 Solution LOC)
  5. `Regret/Challenge.lean` (`26c588d5c62b`, 1,887 Solution LOC)

### 1.1 Zero-Drift Theorem-to-Lean Verification Matrix (`program_b_2026`)

| Paper Theorem | Locked Lean 4 Declaration | Mechanical Audit Result (Pre-Fix → Post-Fix) |
| :--- | :--- | :--- |
| **Theorem 3.2** ($\SA_k$ vs.\ $\Las_d$ on $\mathrm{LP}_{n,2}$) | `Challenge.sherali_adams_lasserre_budgeted_aro` | **Pre-Fix Minor Drift:** Abstract omitted the domain cap $0 \le k \le n-1$ in "collapse to $V^*_{\ARO}=1$ iff $k=n-1$" (trivially false for $k \ge n$). All four theorem conjuncts, domain bounds ($n \ge 2$, $n \ge 3, k \le n-1$, $n \ge 4$, $n \ge 3$), exact values $(3n-k)/(2n)$, $10/9$, $1$, Eq. (3.7), Eq. (3.8), Eq. (3.9) ($7$-invariant SOS verified numerically in Python for $n=4,5,6$ to `< 4e-15`), Eq. (3.10), and all 12 rows of Table 2 (OPR-14 exact `Fraction` ratios) verified exact. **Post-Fix: ZERO-DRIFT PASS.** |
| **Theorem 4.1** (P6 Budget-Coupled LDR Sparsity) | `Challenge.p6_budget_coupled_ldr_quadratic_sparsity` | **Pre-Fix Major Drift:** (a) Proof mechanism paragraph (line 409) fabricated a nonexistent scalar coefficient $\alpha = \frac{c+h(T-2)}{c+h(T-1)}$; actual `Solution/PrimalPolicy.lean` uses the telescoping sequence $r(d) = \frac{(c-h)(c+2h)}{(c+dh)(c+(d+1)h)}$ matched against `DegreeOneTwoGraph` duals in `Solution/DualCertificate.lean`. (b) Part (II) stated `V*_adapt = 2c+h(T-1)` and `V_lag = 3c+h(T-2)` without noting those identities come from imported `AroProofs.P6SupportFrontier` (`adaptive_value`, `sparse_bracket`) while `Challenge.lean` locks `sInf(Levels) < denseLdrValue < 3c + h(T-2)`. **Post-Fix: ZERO-DRIFT PASS.** |
| **Theorem 5.1** (P5 3-Stage Fiber Gluing vs.\ Tetrahedron Collapse) | `Challenge.p5_tetrahedron_collapse_and_fiber_gluing` | **Pre-Fix Critical Drift:** Proof sketch ("Geometric mechanism", line 455) fabricated a **4-constraint** system ($u_1 \ge x$, $u_1 \ge -x$, $u_1 + u_2 \le t$, $u_2 \ge w$) with $u_2(x,t,w) = t - |x|$. Actual `Challenge.lean` line 86 locks **`k = 3`** constraints (`ThreeStageFixedRecourse 2 1 1 1 3`) and `Solution/TetrahedronCollapse.lean` lines 115–135 defines `tetraCollapseProblem` with **`B₂ = 0`** and the 3 constraints $u_1 \ge x$, $u_1 \ge -x$, $u_1 + w \le t$ (satisfied by $u_1(x,t) = |x|, u_2 = 0$). Also Part (III)(a)–(b) in Lean prove *linear* (`≃ₗ[ℝ]`) isomorphisms (with `e₂ 0 = 0`), stronger than affine. **Post-Fix: ZERO-DRIFT PASS.** |
| **Theorems 6.1, 6.4 & Benchmark 6.2** (P7 / O8) | `Challenge.p7_o8_causal_lifting_collapse_and_multistage_gap` | **Pre-Fix Moderate Drift:** (a) Inside `\begin{theorem}[thm:p7-parity]` Part (III), the unformalized remark `(attained continuously on [-1,1]^d, reducing feature count from d! Kuhn simplices to d+1)` was embedded as if kernel-verified. (b) Part (I) claimed attainment on both `aroLevels` and `sourceLevels`, whereas `Challenge.lean` line 227–228 explicitly locks `(4d-2) ∈ D.aroLevels` and `sInf D.sourceLevels = 4d-2`. (c) Section 2 line 108 claimed *every* infimum has an explicit membership conjunct `V ∈ E` in `Challenge.lean`, whereas `O8` (`Theorem 6.4`, `Challenge.lean` lines 261–268) locks the four `sInf` formulas directly (proving attainment inside `Solution/MultistageQuantifierGap.lean`). **Post-Fix: ZERO-DRIFT PASS.** |
| **Theorem 7.1** (Switched-Linear Dynamic Regret) | `Challenge.sos_sdp_switched_linear_dynamic_regret` | **Pre-Fix Major Drift:** (a) Abstract (line 65), Intro (line 101), Theorem 7.1(III) final sentence (line 552), and Fig. 4 caption (line 562) dropped the qualifier **"linear"** from the Markov phase boundary, falsely implying *all* (possibly nonlinear) memoryless state-feedback laws $u_t = \phi_t(x_t)$ fail for $q < T-2$, whereas `Challenge.lean` lines 116–118 & 158–163 quantify strictly over **linear** state feedback `markovPolicy (fun _ => 1) f w` ($u_t = -f_t x_t$). (b) Part (II) embedded constructive witness properties (2-state recursion, rational weights, bottleneck argmax $t^*$) inside the existential statement of `Challenge.lean`, which only locks existence of a strictly causal linear map $\pi$, weights $c_t \ge 0$ with some $c_{t^*}=0$, and linear forms $L_t$. (c) Eq. (7.4) parenthetical wrote `for T >= 2`, though $(T-1)^2 \le 1+qT \iff q \ge T-2$ holds for all $T \ge 1$. **Post-Fix: ZERO-DRIFT PASS.** |

### 1.2 Detailed Findings & Applied Fixes (`program_b_2026`)

1. **[CRITICAL — FIXED] Fabricated 4-constraint P5 witness in Section 5 (`paper.tex` line 455):**
   - *Finding (Referee 1):* Text described 4 constraints ($u_1 \ge x$, $u_1 \ge -x$, $u_1 + u_2 \le t$, $u_2 \ge w$) while `Challenge.lean` locks `k = 3` and `Solution/TetrahedronCollapse.lean` sets `B₂ = 0` with constraints $u_1 \ge x$, $u_1 \ge -x$, $u_1 + w \le t$.
   - *Fix Applied:* Rewrote the "Geometric mechanism" paragraph to match `tetraCollapseProblem` (`k = 3, B₂ = 0`, $u_1(x,t)=|x|, u_2=0$) verbatim, and updated Theorem 5.1(III) to note linear isomorphisms (`≃ₗ[ℝ]`, $e_2(0)=0$, $k=3$).
2. **[MAJOR — FIXED] Fabricated primal LDR coefficient $\alpha = \frac{c+h(T-2)}{c+h(T-1)}$ in Section 4 (`paper.tex` line 409):**
   - *Finding (Referee 1):* No such $\alpha$ appears anywhere in `P6/Solution/`. Actual proof constructs `teleA`/`teleSlope` via $r(d) = \frac{(c-h)(c+2h)}{(c+dh)(c+(d+1)h)}$ ($1 \le d \le T-2$) and pairs it with `DegreeOneTwoGraph` duals.
   - *Fix Applied:* Replaced the fabricated formula with the exact telescoping parameter $r(d)$ and `DegreeOneTwoGraph` dual mechanism, and clarified the `AroProofs.P6` provenance of $V^*_{\mathrm{adapt}}$ and $V_{\mathrm{lag}}$ in Theorem 4.1(II).
3. **[MAJOR — FIXED] Linear-vs-Nonlinear Markov Scope Overclaim in Section 7 (`paper.tex` lines 65, 101, 540–567):**
   - *Finding (Referee 1 & Referee 2):* Omitting "linear" in the Abstract, Intro, Theorem 7.1(III), and Figure 4 caption overclaimed non-attainability against nonlinear memoryless feedback $u_t = \phi_t(x_t)$, whereas `Challenge.lean` proves the exact iff boundary strictly for linear state feedback $u_t = -f_t x_t$. In addition, Theorem 7.1(II) conflated `Solution/RiccatiSOS.lean` constructive properties with `Challenge.lean` existential conjuncts.
   - *Fix Applied:* Restored **"linear"** across all five occurrences, explicitly parenthesized the constructive `Solution/RiccatiSOS.lean` attributes beneath Eq. (7.3), added linear-feedback restriction to the Section 7 limitation sentence, and corrected `for T >= 2` to `for all T >= 1`.
4. **[MODERATE — FIXED] Unformalized Kuhn-Simplex Remark Inside Theorem 6.1 & Attainment Precision (`paper.tex` lines 61, 108, 468–474):**
   - *Finding (Referee 1):* Moved `reducing feature count from d! Kuhn simplices to d+1` and `continuously` out of `\begin{theorem}[thm:p7-parity]` into the proof commentary below; qualified `aroLevels` attainment in Part (I); tightened Section 2 line 108 attainment description for `O8`; added `among 0 <= k <= n-1` to the Abstract SA collapse-rank statement.
5. **[MODERATE — FIXED] Visual Overlaps in Figures 1(a) and 3(a) (`2026-robust-aro-hierarchies/paper/figures/fig1_hierarchy_separation.pdf`, `fig3_p5_tetrahedron_geometry.pdf`):**
   - *Finding (Referee 2, VLM page-by-page audit of all 17 PNG pages):* On Page 5 (Fig. 1a), the green `SA_k (n=8)` curve sliced directly across the text label `Las_3 = V*_ARO = 1 (constant rank d=3)`. On Page 11 (Fig. 3a), 3D vertex labels `v_1=(1,1,0)` and `v_2=(-1,1,0)` overlapped the tetrahedron edges/dots. Figures 2 and 4 were clean.
   - *Fix Applied:* Regenerated `fig1_hierarchy_separation.pdf` (placing the `Las_3` callout box in open bottom-center whitespace with a clean arrow to `(3,1)`) and `fig3_p5_tetrahedron_geometry.pdf` (adding crisp white translucent label bboxes and clean 3D offsets with zero collisions), recompiled `paper.pdf` (using `\small` on References to keep a balanced 17 full pages with zero trailing orphan page), and visually re-verified every modified page.
6. **[NOTE — VERIFIED CLEAN] Prior Art, Cryptographic Ledger, and Citations (`program_b_2026`):**
   - Honest positioning vs.\ Bertsimas–Goyal~\cite{bg12}, Kuhn–Wiesemann–Georghiou~\cite{kwg11,gwk15,gtw20}, Lu–Sturt~\cite{ls25}, Dai–Ho~\cite{dh26}, Grigoriev~\cite{grig01}, KLM~\cite{klm16}, Goel–Hassibi~\cite{gh23}, and DeVore–Lorentz~\cite{dl93} (explicitly classifying $1/(k+1)^2$ as a Formalized Benchmark) is exemplary.
   - All 5 `Challenge.lean` SHA-256 digests (`f4ceea6c9c22`, `95dec22316c6`, `f5d7269abe16`, `554ad34e39f6`, `26c588d5c62b`) and Solution LOC totals (`3,684`, `3,191`, `792`, `1,815`, `1,887`) match the original verification record identically; `0` `sorry`, standard axioms only.
   - Minor bib note: `references.bib` contains 2 uncited entries (`gtw26`, `gkz21`), which do not affect compilation or `paper.pdf`.

---

## Part II — Audit of `pep_dichotomy_2026` (PEP Dichotomy Preprint)

- **Target Files:** `2026-pep-extragradient-dichotomy/paper/{paper.tex, paper.pdf, references.bib, figures/*.pdf}`
- **Audited Lean 4 Specifications (`2026-pep-extragradient-dichotomy/lean/Pep/*/Challenge.lean`):**
  1. `EG/Challenge.lean` (`58e346d8bcb3`, 846 Solution LOC across 4 modules)
  2. `Coco/Challenge.lean` (`17633208a34f`, 769 Solution LOC in `Solution/Main.lean`)

### 2.1 Zero-Drift Theorem-to-Lean Verification Matrix (`pep_dichotomy_2026`)

| Paper Theorem | Locked Lean 4 Declaration | Mechanical Audit Result (Pre-Fix → Post-Fix) |
| :--- | :--- | :--- |
| **Theorem 3.2** (Increasing-EG & $N=3$ Plastic Constant) | `Challenge.pep_eg_increasing_exact` (`Solution.Main.pep_eg_increasing_exact`) | **Pre-Fix Minor Polish:** All five parts, quantifiers (`∀ E`, `1 ≤ N`, `0 < L`, `0 ≤ R` for lower bounds, `2 ≤ k` for reciprocal recurrence, `∀ ε > 0, ∃ N0, ∀ N ≥ N0, N P(N) < 1 + ε`), exact $N=3$ formulas, and plastic-constant dominance hierarchy matched `Challenge.lean` with zero logical drift; decimal glosses (`≈ 0.574964`, `≈ 0.425036`, uniqueness gloss on $\gamma_p$) sat inside Theorem 3.2(IV)–(V) rather than in Remark 3.3. **Post-Fix: ZERO-DRIFT PASS** (pure exact algebraic statements in Theorem 3.2, numerical glosses & exact $\lim_{N\to\infty} N P(N)=1$ corollary cleanly segregated in Remark 3.3). |
| **Theorem 4.2** (Cocoercive No-Hedging & Cyclic-Monotonicity Dichotomy) | `Challenge.pep_cocoercive_no_hedging_dichotomy` (`Solution.Main.pep_cocoercive_no_hedging_dichotomy`) | **Pre-Fix Moderate Proof-Detail Bug:** All four theorem parts matched `Challenge.lean` with exact quantifier fidelity (including strictly positive `R > 0` in Part (I), arbitrary `h : ℕ → ℝ`, universal real inner product space `E` in Parts (II)–(IV), and the exact rational constant `35/10` in Eq. (4.5)). **HOWEVER**, in the proof of Part (IV) (line 487), the polynomial quotient modulo $r^2 - 2$ of unexpanded Eq. (4.10) was stated as the reduced `grad3_scalar_gram_identity` quotient (`6‖g₂‖² - 2⟨g₁,g₀⟩ - 2⟨g₂,g₀⟩ + 2⟨g₂,g₁⟩ - 12⟨g₃,g₂⟩`), omitting the `‖g₀ + g₂‖²` quotient already factored out of `‖w‖²` by `norm_grad3_cert_sq`! SymPy verified the true unexpanded quotient is `‖g₀‖² + 7‖g₂‖² - 2⟨g₁,g₀⟩ + 2⟨g₂,g₁⟩ - 12⟨g₃,g₂⟩`. **Post-Fix: ZERO-DRIFT PASS.** |

### 2.2 Detailed Findings & Applied Fixes (`pep_dichotomy_2026`)

1. **[CRITICAL — FIXED] Unmeasured `Err.` Entries in Table 2 for $N = 9, 10$ (`paper.tex` lines 336–337):**
   - *Finding (Referee 2 — Independent Numerical Recomputation):* Re-running Clarabel 0.11.1 (`tol = 1e-12`) on `pep_eg(g_sched[:N])` for $N = 1, \dots, 10$ confirmed exact match for $N = 1..8$, **but caught** that the draft's `Err.` cells for $N = 9$ (`7.1e-10`) and $N = 10$ (`1.6e-9`) did not match Clarabel's actual outputs (`1.10e-13` and `0.00e+00`, i.e., `< 1e-15`).
   - *Fix Applied:* Replaced both cells with the exact measured Clarabel residuals `$1.1\times 10^{-13}$` and `$< 10^{-15}$`.
2. **[MODERATE — FIXED] BibTeX Case-Mangling Bug in Reference [10] (`glg22`) (`references.bib`):**
   - *Finding (Referee 2, visual inspection of Page 16):* Unbraced `$O(1/K)$` in `glg22`'s BibTeX title was lowercased by `plain.bst` to **`o(1/k)`**, altering big-$O$ to little-$o$!
   - *Fix Applied:* Braced `{$O(1/K)$}` in `glg22` and `{$\mathcal{O}(1/k^2)$}` in `yr21`; re-verified visually on Page 16 (`Extragradient method: O(1/K) last-iterate convergence`).
3. **[MODERATE — FIXED] Exact Mod-$(r^2 - 2)$ Quotient Attribution in Proof of Theorem 4.2(IV) (`paper.tex` line 492):**
   - *Finding (Referee 1):* Verified via SymPy that unexpanded Eq. (4.10) has mod-$(r^2 - 2)$ quotient $\norm{g_0}^2 + 7\norm{g_2}^2 - 2\ip{g_1}{g_0} + 2\ip{g_2}{g_1} - 12\ip{g_3}{g_2}$, which splits in Lean 4 into $\norm{g_0 + g_2}^2$ (`norm_grad3_cert_sq`) plus $6\norm{g_2}^2 - 2\ip{g_1}{g_0} - 2\ip{g_2}{g_0} + 2\ip{g_2}{g_1} - 12\ip{g_3}{g_2}$ (`grad3_scalar_gram_identity`).
   - *Fix Applied:* Stated both the exact unexpanded quotient and its two-lemma Lean 4 decomposition verbatim.
4. **[MINOR — FIXED] Uncited `lean`/`mathlib` Bibliography Entries, Missing Accent, and Decimal Glosses in Theorem 3.2:**
   - *Fix Applied:* Cited `\cite{lean,mathlib}` in Section 2, corrected `Frechet` → `Fr\'echet`, moved decimal approximations and $\gamma_p$ uniqueness gloss from Theorem 3.2(IV)–(V) to Remark 3.3, and applied `\small` to References so the manuscript closes cleanly on 16 full balanced pages (eliminating a 2-item Page 17 spill).
5. **[VISUAL & PRIOR-ART VERIFICATION — PASS]:**
   - Visually inspected all 16 rendered PNG pages and standalone vector figures (`fig1_eg_increasing.pdf`, `fig2_cocoercive_dichotomy.pdf`): `0` overlaps (early colorbar/y-label overlap in Fig. 2 draft caught and eliminated before final build), `0` clipped equations, `0` orphan headers, `0` overfull hboxes, `0` Type 3 fonts.
   - Prior-art audit verified completely honest against Gorbunov–Loizou–Gidel~\cite{glg22}, Cai–Oikonomou–Zheng~\cite{coz22}, Gorbunov–Taylor–Gidel~\cite{gtg22}, Gu–Yang~\cite{gy20} (explicitly credited for $h \equiv 1$ rate $N^N/(N+1)^{N+1}$), Baillon–Haddad~\cite{bh77}, Altschuler–Parrilo~\cite{ap23a,ap25} (explicitly credited for the $N=3$ Silver schedule $(\sqrt{2}, 2, \sqrt{2})$), Zhang–Jiang~\cite{zj26}, and honest reporting of the $N = 8$ non-consecutive PEP crossover and numerical-only $N=3$ schedule-space global optimality checks.

---

## Final Reproducibility & Submission Verdict

- **BSU Robust Optimization Preprint (`program_b_2026`):**
  - Audited source PDF SHA-256 · `3aa6154353a9433ff2fe7a041a90eb9691737890d14d7c8e56b6e7b1c0cf0c9a` (17 pages, A4, `0` warnings, `0` overfull hboxes)
  - **FINAL VERDICT:** **`READY_FOR_ARXIV`**
- **PEP Dichotomy Preprint (`pep_dichotomy_2026`):**
  - Audited source PDF SHA-256 · `233de1daa0266c55dea11ca7eae678387df64e95408cfa6d98fc58dc0c366b47` (16 pages, A4, `0` warnings, `0` overfull hboxes)
  - **FINAL VERDICT:** **`READY_FOR_ARXIV`**

## Distribution copies

The two preprints retain their original page drawing instructions. The packaged PDFs omit an email address in embedded CM-Super font comments. The font copyright notices and license references remain. This accounts for the different file hashes.

| Paper | SHA-256 of distributed PDF |
|---|---|
| [Extragradient](2026-pep-extragradient-dichotomy/paper/paper.pdf) | `396f5435e3fc1e055526e29f9ebcb6b340ddb314f8877f4fc548d7dca40d4fcf` |
| [Robust optimization](2026-robust-aro-hierarchies/paper/paper.pdf) | `3672d68cec5040939325d7d313cf7624af5daf472842dc198f7eb35ad48e01e5` |
