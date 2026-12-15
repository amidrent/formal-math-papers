import Pep.Coco.Challenge
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace Solution.NoHedgingLowerBound

open Challenge

/-- Complex eigenvalue `λ_N = (1 + i √N) / (N + 1)` lying on the cocoercivity circle
    `Re(λ_N) = |λ_N|² = 1 / (N + 1)`. -/
noncomputable def cocoEig (N : ℕ) : ℂ :=
  ⟨1 / ((N : ℝ) + 1), Real.sqrt (N : ℝ) / ((N : ℝ) + 1)⟩

/-- 2D rotated linear `(1 / L)`-cocoercive operator `F_N(z) = L * λ_N * z` on `ℂ ≅ ℝ²`. -/
noncomputable def rotCocoOp (N : ℕ) (L : ℝ) (z : ℂ) : ℂ :=
  (L : ℂ) * cocoEig N * z

/-- Exact circle identity: `Complex.normSq (cocoEig N) = 1 / (N + 1)` and `(cocoEig N).re = 1 / (N + 1)`. -/
lemma cocoEig_circle (N : ℕ) :
    Complex.normSq (cocoEig N) = 1 / ((N : ℝ) + 1) ∧ (cocoEig N).re = 1 / ((N : ℝ) + 1) := by
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNp1 : ((N : ℝ) + 1) ≠ 0 := ne_of_gt (by positivity)
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNnn
  constructor
  · rw [Complex.normSq_apply]
    simp only [cocoEig]
    have hmul : (1 / ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1)) +
        (Real.sqrt (N : ℝ) / ((N : ℝ) + 1)) * (Real.sqrt (N : ℝ) / ((N : ℝ) + 1)) =
        (1 + Real.sqrt (N : ℝ) ^ 2) / ((N : ℝ) + 1) ^ 2 := by
      field_simp [hNp1]
    rw [hmul, hsq]
    field_simp [hNp1]
    ring
  · simp [cocoEig]

/-- `rotCocoOp N L` is unconditionally `(1 / L)`-cocoercive on `ℂ` for every `N : ℕ` and `L > 0`. -/
lemma rotCocoOp_cocoercive (N : ℕ) {L : ℝ} (hL : 0 < L) :
    CocoerciveOn L (rotCocoOp N L) where
  L_pos := hL
  cocoercive := by
    intro x y
    have hsub : rotCocoOp N L x - rotCocoOp N L y = (L : ℂ) * cocoEig N * (x - y) := by
      simp only [rotCocoOp]; ring
    rw [hsub]
    have hlhs : ‖(L : ℂ) * cocoEig N * (x - y)‖ ^ 2 =
        L ^ 2 * (1 / ((N : ℝ) + 1)) * ‖x - y‖ ^ 2 := by
      rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hL, ← Complex.normSq_eq_norm_sq, (cocoEig_circle N).1]
    have hrhs : L * @inner ℝ ℂ _ ((L : ℂ) * cocoEig N * (x - y)) (x - y) =
        L ^ 2 * (1 / ((N : ℝ) + 1)) * ‖x - y‖ ^ 2 := by
      rw [Complex.inner]
      have hconj : (starRingEnd ℂ) ((L : ℂ) * cocoEig N * (x - y)) =
          (L : ℂ) * (starRingEnd ℂ) (cocoEig N) * (starRingEnd ℂ) (x - y) := by
        simp [map_mul, Complex.conj_ofReal]
      rw [hconj]
      have hrearr : (x - y) * ((L : ℂ) * (starRingEnd ℂ) (cocoEig N) * (starRingEnd ℂ) (x - y)) =
          ((L : ℂ) * (starRingEnd ℂ) (cocoEig N)) * ((x - y) * (starRingEnd ℂ) (x - y)) := by ring
      rw [hrearr, Complex.mul_conj]
      have hre : (((L : ℂ) * (starRingEnd ℂ) (cocoEig N)) * (Complex.normSq (x - y) : ℂ)).re =
          L * (cocoEig N).re * Complex.normSq (x - y) := by
        simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      rw [hre, (cocoEig_circle N).2, Complex.normSq_eq_norm_sq]
      ring
    linarith

/-- Exact 1-step complex contraction identity for an arbitrary real stepsize `h_k`:
    `‖x_{k+1}‖² = ((N / (N + 1)) * (1 + (1 - h_k)² / N)) * ‖x_k‖²`. -/
lemma rotCocoOp_step_norm_sq {N : ℕ} (hN : 1 ≤ N) {L : ℝ} (hL : 0 < L)
    (h : ℕ → ℝ) (x0 : ℂ) (k : ℕ) :
    ‖forwardIter L (rotCocoOp N L) h x0 (k + 1)‖ ^ 2 =
      ((N : ℝ) / ((N : ℝ) + 1) * (1 + (1 - h k) ^ 2 / (N : ℝ))) *
        ‖forwardIter L (rotCocoOp N L) h x0 k‖ ^ 2 := by
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNne : (N : ℝ) ≠ 0 := ne_of_gt hNpos
  have hNp1 : ((N : ℝ) + 1) ≠ 0 := ne_of_gt (by positivity)
  have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hNpos)
  set xk := forwardIter L (rotCocoOp N L) h x0 k
  have hstep : forwardIter L (rotCocoOp N L) h x0 (k + 1) =
      (1 - (h k : ℂ) * cocoEig N) * xk := by
    simp only [forwardIter, rotCocoOp, Complex.real_smul, Complex.ofReal_div]
    field_simp [hLne]
    ring
  rw [hstep, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq]
  have hns : Complex.normSq (1 - (h k : ℂ) * cocoEig N) =
      (N : ℝ) / ((N : ℝ) + 1) * (1 + (1 - h k) ^ 2 / (N : ℝ)) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, cocoEig]
    have h1 : (1 - (h k * (1 / ((N : ℝ) + 1)) - 0 * (Real.sqrt (N : ℝ) / ((N : ℝ) + 1)))) *
        (1 - (h k * (1 / ((N : ℝ) + 1)) - 0 * (Real.sqrt (N : ℝ) / ((N : ℝ) + 1)))) +
        (0 - (h k * (Real.sqrt (N : ℝ) / ((N : ℝ) + 1)) + 0 * (1 / ((N : ℝ) + 1)))) *
        (0 - (h k * (Real.sqrt (N : ℝ) / ((N : ℝ) + 1)) + 0 * (1 / ((N : ℝ) + 1)))) =
        (1 - h k / ((N : ℝ) + 1)) ^ 2 + (h k) ^ 2 * Real.sqrt (N : ℝ) ^ 2 / ((N : ℝ) + 1) ^ 2 := by
      field_simp [hNp1]
      ring
    rw [h1, hsq]
    field_simp [hNne, hNp1]
    ring
  rw [hns]

/-- Exact `k`-step norm-squared product identity for `rotCocoOp N L` under arbitrary `h : ℕ → ℝ`. -/
lemma rotCocoOp_iter_norm_sq {N : ℕ} (hN : 1 ≤ N) {L : ℝ} (hL : 0 < L)
    (h : ℕ → ℝ) (x0 : ℂ) (m : ℕ) :
    ‖forwardIter L (rotCocoOp N L) h x0 m‖ ^ 2 =
      ((N : ℝ) / ((N : ℝ) + 1)) ^ m *
        (∏ k ∈ Finset.range m, (1 + (1 - h k) ^ 2 / (N : ℝ))) * ‖x0‖ ^ 2 := by
  induction m with
  | zero => simp [forwardIter]
  | succ m ih =>
    rw [rotCocoOp_step_norm_sq hN hL h x0 m, ih, Finset.prod_range_succ, pow_succ]
    ring

/-- Elementary `1 ≤ ∏` lemma over `ℝ` for factors `≥ 1`. -/
lemma one_le_prod_real {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have h2 : 1 ≤ ∏ x ∈ s, f x := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

/-- Product penalty factor is always `≥ 1`, and strictly `> 1` whenever `∃ k < N, h k ≠ 1`. -/
lemma prod_penalty_bounds {N : ℕ} (hN : 1 ≤ N) (h : ℕ → ℝ) :
    1 ≤ (∏ k ∈ Finset.range N, (1 + (1 - h k) ^ 2 / (N : ℝ))) ∧
    ((∃ k : ℕ, k < N ∧ h k ≠ 1) →
      1 < (∏ k ∈ Finset.range N, (1 + (1 - h k) ^ 2 / (N : ℝ)))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hge1 : ∀ k : ℕ, 1 ≤ 1 + (1 - h k) ^ 2 / (N : ℝ) := by
    intro k
    have hnn : 0 ≤ (1 - h k) ^ 2 / (N : ℝ) := div_nonneg (sq_nonneg _) (le_of_lt hNpos)
    linarith
  have hprod_ge : 1 ≤ ∏ k ∈ Finset.range N, (1 + (1 - h k) ^ 2 / (N : ℝ)) :=
    one_le_prod_real fun k _ => hge1 k
  refine ⟨hprod_ge, ?_⟩
  rintro ⟨k0, hk0_lt, hk0_ne⟩
  have hk0_mem : k0 ∈ Finset.range N := Finset.mem_range.mpr hk0_lt
  rw [← Finset.mul_prod_erase (Finset.range N) (fun k => 1 + (1 - h k) ^ 2 / (N : ℝ)) hk0_mem]
  have hgt1 : 1 < 1 + (1 - h k0) ^ 2 / (N : ℝ) := by
    have hsub : 1 - h k0 ≠ 0 := sub_ne_zero.mpr hk0_ne.symm
    have hsq : 0 < (1 - h k0) ^ 2 := sq_pos_of_ne_zero hsub
    have hdiv : 0 < (1 - h k0) ^ 2 / (N : ℝ) := div_pos hsq hNpos
    linarith
  have herase_ge : 1 ≤ ∏ k ∈ (Finset.range N).erase k0, (1 + (1 - h k) ^ 2 / (N : ℝ)) :=
    one_le_prod_real fun k _ => hge1 k
  nlinarith

/-- Main Part 1 theorem: Universal all-`N` quantitative no-hedging impossibility and
    strict uniqueness of constant unit stepsize `h ≡ 1` for `(1 / L)`-cocoercive operators. -/
theorem cocoercive_no_hedging_lower_bound (N : ℕ) (hN : 1 ≤ N) (L R : ℝ)
    (hL : 0 < L) (hR : 0 < R) (h : ℕ → ℝ) :
    ∃ (F : ℂ → ℂ) (x0 : ℂ),
      CocoerciveOn L F ∧
      F 0 = 0 ∧
      ‖x0‖ = R ∧
      ‖F (forwardIter L F h x0 N)‖ ^ 2 =
        cocoRate N * (∏ k ∈ Finset.range N, (1 + (1 - h k) ^ 2 / (N : ℝ))) * L ^ 2 * R ^ 2 ∧
      cocoRate N * L ^ 2 * R ^ 2 ≤ ‖F (forwardIter L F h x0 N)‖ ^ 2 ∧
      ((∃ k : ℕ, k < N ∧ h k ≠ 1) →
        cocoRate N * L ^ 2 * R ^ 2 < ‖F (forwardIter L F h x0 N)‖ ^ 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hNp1_ne : ((N : ℝ) + 1) ≠ 0 := ne_of_gt hNp1_pos
  have hrate_pos : 0 < cocoRate N := by
    unfold cocoRate
    positivity
  have hEq : ‖rotCocoOp N L (forwardIter L (rotCocoOp N L) h (R : ℂ) N)‖ ^ 2 =
      cocoRate N * (∏ k ∈ Finset.range N, (1 + (1 - h k) ^ 2 / (N : ℝ))) * L ^ 2 * R ^ 2 := by
    simp only [rotCocoOp, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL]
    rw [← Complex.normSq_eq_norm_sq (cocoEig N), (cocoEig_circle N).1,
        rotCocoOp_iter_norm_sq hN hL h (R : ℂ) N, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hR]
    unfold cocoRate
    rw [div_pow, pow_succ]
    field_simp [hNp1_ne]
    ring
  have hpen := prod_penalty_bounds hN h
  have hbase_pos : 0 < cocoRate N * L ^ 2 * R ^ 2 := by positivity
  refine ⟨rotCocoOp N L, (R : ℂ), rotCocoOp_cocoercive N hL, ?_, ?_, hEq, ?_, ?_⟩
  · simp [rotCocoOp]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  · rw [hEq]
    have hrew : cocoRate N * (∏ k ∈ Finset.range N, (1 + (1 - h k) ^ 2 / (N : ℝ))) * L ^ 2 * R ^ 2 =
        (cocoRate N * L ^ 2 * R ^ 2) * (∏ k ∈ Finset.range N, (1 + (1 - h k) ^ 2 / (N : ℝ))) := by
      ring
    rw [hrew]
    nlinarith [hpen.1]
  · intro hex
    rw [hEq]
    have hrew : cocoRate N * (∏ k ∈ Finset.range N, (1 + (1 - h k) ^ 2 / (N : ℝ))) * L ^ 2 * R ^ 2 =
        (cocoRate N * L ^ 2 * R ^ 2) * (∏ k ∈ Finset.range N, (1 + (1 - h k) ^ 2 / (N : ℝ))) := by
      ring
    rw [hrew]
    have hgt := hpen.2 hex
    nlinarith

end Solution.NoHedgingLowerBound

namespace Solution.CocoercivePotential

open Challenge

local notation "ip" => @inner ℝ _ _

/-- Pure-scalar exact polynomial identity certifying the 1-step drop of the scaled
    all-`N` telescoping Lyapunov potential `N * Θ_k` for `(1 / L)`-cocoercive forward steps
    at unit stepsize `h ≡ 1`.
    Variables: `N` (as real `n > 0`), `k` (as real `kr`),
    `d2 = L² ‖x_k - x*‖²`, `f2 = ‖F_k‖²`, `g2 = ‖F_{k+1}‖²`,
    `df = L ⟨x_k - x*, F_k⟩`, `dg = L ⟨x_k - x*, F_{k+1}⟩`, `fg = ⟨F_k, F_{k+1}⟩`.
    Notice `L(x_{k+1} - x*) = L(x_k - x*) - F_k`, so:
      `L² ‖x_{k+1} - x*‖² = d2 - 2 df + f2`,
      `L ⟨x_{k+1} - x*, F_{k+1}⟩ = dg - fg`,
      `‖(n + 1) F_{k+1} - L(x_{k+1} - x*) - n F_k‖²`
        `= ‖(n + 1) F_{k+1} - L(x_k - x*) - (n - 1) F_k‖²`. -/
lemma coco_one_step_scalar_identity (n kr d2 f2 g2 df dg fg : ℝ) :
    let lhs_k   := n * ((n - kr) * d2 + kr * (n - 1) * f2 + 2 * kr * df)
    let lhs_kp1 := (n + 1) * ((n - (kr + 1)) * (d2 - 2 * df + f2) +
                    (kr + 1) * (n - 1) * g2 + 2 * (kr + 1) * (dg - fg))
    let sq_term := (n + 1) ^ 2 * g2 + d2 + (n - 1) ^ 2 * f2 -
                    2 * (n + 1) * dg - 2 * (n + 1) * (n - 1) * fg + 2 * (n - 1) * df
    lhs_k - lhs_kp1 =
      2 * (kr + 1) * n * (n + 1) * (fg - g2) +
      2 * (n - 1 - kr) * n * (df - f2) +
      (kr + 1) * sq_term := by
  dsimp only
  ring

/-- Scaled telescoping potential `N * Θ_m` for fixed horizon `N ≥ 1` and `0 ≤ m ≤ N`:
    `cocoPot N L F x0 xStar m = (N^(N - m) / (N + 1)^(N + 1 - m)) * ((N - m) L² ‖x_m - x*‖² + m (N - 1) ‖F_m‖² + 2 m L ⟨x_m - x*, F_m⟩)`.
    Uses strictly natural-number exponents `N - m` and `N + 1 - m`. -/
noncomputable def cocoPot {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (L : ℝ) (F : E → E) (x0 xStar : E) (m : ℕ) : ℝ :=
  let xm := forwardIter L F (fun _ => 1) x0 m
  let fm := F xm
  let dm := xm - xStar
  ((N : ℝ) ^ (N - m) / ((N : ℝ) + 1) ^ (N + 1 - m)) *
    (((N : ℝ) - (m : ℝ)) * L ^ 2 * ‖dm‖ ^ 2 +
     (m : ℝ) * ((N : ℝ) - 1) * ‖fm‖ ^ 2 +
     2 * (m : ℝ) * L * ip dm fm)

/-- 1-step monotonicity `cocoPot N (k + 1) ≤ cocoPot N k` for every `k < N`. -/
lemma cocoPot_step_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N k : ℕ} (hN : 1 ≤ N) (hk : k < N)
    {L : ℝ} {F : E → E} (hF : CocoerciveOn L F) (x0 xStar : E) (hzero : F xStar = 0) :
    cocoPot N L F x0 xStar (k + 1) ≤ cocoPot N L F x0 xStar k := by
  have hL : 0 < L := hF.L_pos
  have hLne : L ≠ 0 := ne_of_gt hL
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNp1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  set xk := forwardIter L F (fun _ => 1) x0 k
  set xkp := forwardIter L F (fun _ => 1) x0 (k + 1)
  set fk := F xk
  set fkp := F xkp
  set dk := xk - xStar
  set dkp := xkp - xStar
  have hxkp_eq : xkp = xk - (1 / L) • fk := by simp [xkp, forwardIter, xk, fk]
  have hdkp_eq : dkp = dk - (1 / L) • fk := by simp only [dkp, dk, hxkp_eq]; abel
  -- Local cocoercivity 1: ⟨fk, fkp⟩ - ‖fkp‖² ≥ 0 (from cocoercive xk xkp)
  have hcoco_step : 0 ≤ ip fk fkp - ‖fkp‖ ^ 2 := by
    have hc := hF.cocoercive xk xkp
    have hdx : xk - xkp = (1 / L) • fk := by rw [hxkp_eq]; abel
    rw [hdx, inner_smul_right, inner_sub_left] at hc
    change ‖fk - fkp‖ ^ 2 ≤ L * (1 / L * (ip fk fk - ip fkp fk)) at hc
    rw [real_inner_self_eq_norm_sq, real_inner_comm fk fkp, norm_sub_sq_real] at hc
    have hmul : L * ((1 / L) * (‖fk‖ ^ 2 - ip fk fkp)) = ‖fk‖ ^ 2 - ip fk fkp := by
      field_simp [hLne]
    rw [hmul] at hc
    linarith
  -- Local cocoercivity 2: L ⟨dk, fk⟩ - ‖fk‖² ≥ 0 (from cocoercive xk xStar)
  have hcoco_star : 0 ≤ L * ip dk fk - ‖fk‖ ^ 2 := by
    have hc := hF.cocoercive xk xStar
    rw [hzero, sub_zero] at hc
    change ‖fk‖ ^ 2 ≤ L * ip fk dk at hc
    rw [real_inner_comm dk fk] at hc
    linarith
  -- Auxiliary Hilbert-space square: ‖((N+1) : ℝ) • fkp - (L • dk) - ((N : ℝ) - 1) • fk‖² ≥ 0
  set v : E := (((N : ℝ) + 1) • fkp) - (L • dk) - (((N : ℝ) - 1) • fk)
  have hv_nn : 0 ≤ ‖v‖ ^ 2 := sq_nonneg _
  have hv_exp : ‖v‖ ^ 2 =
      ((N : ℝ) + 1) ^ 2 * ‖fkp‖ ^ 2 + L ^ 2 * ‖dk‖ ^ 2 + ((N : ℝ) - 1) ^ 2 * ‖fk‖ ^ 2 -
      2 * ((N : ℝ) + 1) * (L * ip dk fkp) -
      2 * ((N : ℝ) + 1) * ((N : ℝ) - 1) * ip fk fkp +
      2 * ((N : ℝ) - 1) * (L * ip dk fk) := by
    simp only [v]
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    rw [real_inner_comm fkp dk, real_inner_comm fkp fk, real_inner_comm fk dk]
    ring
  -- Expand dkp terms:
  have hdkp_norm : L ^ 2 * ‖dkp‖ ^ 2 = L ^ 2 * ‖dk‖ ^ 2 - 2 * (L * ip dk fk) + ‖fk‖ ^ 2 := by
    rw [hdkp_eq, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hL),
        mul_pow, inner_smul_right]
    field_simp [hLne]
  have hdkp_ip : L * ip dkp fkp = L * ip dk fkp - ip fk fkp := by
    rw [hdkp_eq, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
    field_simp [hLne]
  -- Nonnegativity of bracket:
  have hN1mk : (0 : ℝ) ≤ (N : ℝ) - 1 - (k : ℝ) := by
    have hle : k + 1 ≤ N := hk
    have hcast : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hle
    linarith
  have hbracket_nn :
      0 ≤ 2 * ((k : ℝ) + 1) * (N : ℝ) * ((N : ℝ) + 1) * (ip fk fkp - ‖fkp‖ ^ 2) +
          2 * ((N : ℝ) - 1 - (k : ℝ)) * (N : ℝ) * (L * ip dk fk - ‖fk‖ ^ 2) +
          ((k : ℝ) + 1) * ‖v‖ ^ 2 := by
    have t1 : 0 ≤ 2 * ((k : ℝ) + 1) * (N : ℝ) * ((N : ℝ) + 1) * (ip fk fkp - ‖fkp‖ ^ 2) :=
      mul_nonneg (by positivity) hcoco_step
    have t2 : 0 ≤ 2 * ((N : ℝ) - 1 - (k : ℝ)) * (N : ℝ) * (L * ip dk fk - ‖fk‖ ^ 2) :=
      mul_nonneg (by positivity) hcoco_star
    have t3 : 0 ≤ ((k : ℝ) + 1) * ‖v‖ ^ 2 := mul_nonneg (by positivity) hv_nn
    linarith
  rw [hv_exp] at hbracket_nn
  have hid := coco_one_step_scalar_identity (N : ℝ) (k : ℝ)
    (L ^ 2 * ‖dk‖ ^ 2) (‖fk‖ ^ 2) (‖fkp‖ ^ 2) (L * ip dk fk) (L * ip dk fkp) (ip fk fkp)
  dsimp only at hid
  rw [← hid] at hbracket_nn
  -- Scale by the positive common factor N^(N - 1 - k) / (N + 1)^(N + 1 - k):
  set fac : ℝ := (N : ℝ) ^ (N - 1 - k) / ((N : ℝ) + 1) ^ (N + 1 - k)
  have hfac_nn : 0 ≤ fac := by positivity
  have hscaled := mul_nonneg hfac_nn hbracket_nn
  have hpowN : N - k = (N - 1 - k) + 1 := by omega
  have hpowP : N + 1 - k = (N + 1 - (k + 1)) + 1 := by omega
  have hpot_diff : cocoPot N L F x0 xStar k - cocoPot N L F x0 xStar (k + 1) =
      fac * ((N : ℝ) * (((N : ℝ) - (k : ℝ)) * (L ^ 2 * ‖dk‖ ^ 2) + (k : ℝ) * ((N : ℝ) - 1) * ‖fk‖ ^ 2 +
              2 * (k : ℝ) * (L * ip dk fk)) -
             ((N : ℝ) + 1) * (((N : ℝ) - ((k : ℝ) + 1)) * (L ^ 2 * ‖dk‖ ^ 2 - 2 * (L * ip dk fk) + ‖fk‖ ^ 2) +
              ((k : ℝ) + 1) * ((N : ℝ) - 1) * ‖fkp‖ ^ 2 +
              2 * ((k : ℝ) + 1) * (L * ip dk fkp - ip fk fkp))) := by
    simp only [cocoPot, fac]
    change ((N : ℝ) ^ (N - k) / ((N : ℝ) + 1) ^ (N + 1 - k)) *
        (((N : ℝ) - (k : ℝ)) * L ^ 2 * ‖dk‖ ^ 2 + (k : ℝ) * ((N : ℝ) - 1) * ‖fk‖ ^ 2 +
          2 * (k : ℝ) * L * ip dk fk) -
      ((N : ℝ) ^ (N - (k + 1)) / ((N : ℝ) + 1) ^ (N + 1 - (k + 1))) *
        (((N : ℝ) - ((k + 1 : ℕ) : ℝ)) * L ^ 2 * ‖dkp‖ ^ 2 +
          ((k + 1 : ℕ) : ℝ) * ((N : ℝ) - 1) * ‖fkp‖ ^ 2 +
          2 * ((k + 1 : ℕ) : ℝ) * L * ip dkp fkp) = _
    have hrew1 : ((N : ℝ) - ((k + 1 : ℕ) : ℝ)) * L ^ 2 * ‖dkp‖ ^ 2 =
        ((N : ℝ) - ((k : ℝ) + 1)) * (L ^ 2 * ‖dkp‖ ^ 2) := by push_cast; ring
    have hrew2 : 2 * ((k + 1 : ℕ) : ℝ) * L * ip dkp fkp =
        2 * ((k : ℝ) + 1) * (L * ip dkp fkp) := by push_cast; ring
    have hrew3 : ((k + 1 : ℕ) : ℝ) * ((N : ℝ) - 1) * ‖fkp‖ ^ 2 =
        ((k : ℝ) + 1) * ((N : ℝ) - 1) * ‖fkp‖ ^ 2 := by push_cast; ring
    rw [hrew1, hrew2, hrew3, hdkp_norm, hdkp_ip]
    have hsub_eq : N - (k + 1) = N - 1 - k := by omega
    rw [hsub_eq, hpowN, pow_succ, hpowP, pow_succ]
    have hNp1_ne : ((N : ℝ) + 1) ≠ 0 := ne_of_gt hNp1
    have hpow_ne : ((N : ℝ) + 1) ^ (N + 1 - (k + 1)) ≠ 0 := pow_ne_zero _ hNp1_ne
    field_simp [hNp1_ne, hpow_ne]
  linarith

/-- Main Part 2 theorem: Universal all-`N` matching upper bound at constant unit stepsize `h ≡ 1`
    on arbitrary real inner product spaces `E`:
    `‖F(x_N)‖² ≤ (N^N / (N + 1)^(N + 1)) * L² * ‖x_0 - x*‖²`. -/
theorem cocoercive_unit_step_upper_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (hN : 1 ≤ N) (L : ℝ) (F : E → E) (hF : CocoerciveOn L F)
    (x0 xStar : E) (hzero : F xStar = 0) :
    ‖F (forwardIter L F (fun _ => 1) x0 N)‖ ^ 2 ≤ cocoRate N * L ^ 2 * ‖x0 - xStar‖ ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNp1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  -- By induction on m ≤ N, cocoPot m ≤ cocoPot 0.
  have hmono : ∀ m : ℕ, m ≤ N → cocoPot N L F x0 xStar m ≤ cocoPot N L F x0 xStar 0 := by
    intro m hm
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      exact le_trans (cocoPot_step_le hN (by omega) hF x0 xStar hzero) (ih (by omega))
  have hN0 := hmono N le_rfl
  -- Evaluate cocoPot at m = 0: N * cocoRate N * L² ‖x_0 - x*‖²
  have hpot0 : cocoPot N L F x0 xStar 0 = (N : ℝ) * (cocoRate N * L ^ 2 * ‖x0 - xStar‖ ^ 2) := by
    simp only [cocoPot, cocoRate, Nat.sub_zero, Nat.cast_zero, sub_zero, zero_mul, add_zero,
      forwardIter]
    ring
  -- Evaluate cocoPot at m = N: ≥ N * ‖F(x_N)‖² via cocoercive (x_N, x*)!
  set xN := forwardIter L F (fun _ => 1) x0 N
  have hcocoN : ‖F xN‖ ^ 2 ≤ L * ip (xN - xStar) (F xN) := by
    have hc := hF.cocoercive xN xStar
    rw [hzero, sub_zero, real_inner_comm (xN - xStar) (F xN)] at hc
    exact hc
  have hpotN : (N : ℝ) * ‖F xN‖ ^ 2 ≤ cocoPot N L F x0 xStar N := by
    simp only [cocoPot, Nat.sub_self, pow_zero, sub_self, zero_mul, zero_add]
    have h1 : N + 1 - N = 1 := by omega
    rw [h1, pow_one]
    change (N : ℝ) * ‖F xN‖ ^ 2 ≤
      (1 / ((N : ℝ) + 1)) * ((N : ℝ) * ((N : ℝ) - 1) * ‖F xN‖ ^ 2 + 2 * (N : ℝ) * L * ip (xN - xStar) (F xN))
    rw [one_div_mul_eq_div, le_div_iff₀ hNp1]
    nlinarith
  have hcomb : (N : ℝ) * ‖F xN‖ ^ 2 ≤ (N : ℝ) * (cocoRate N * L ^ 2 * ‖x0 - xStar‖ ^ 2) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hNpos

end Solution.CocoercivePotential

namespace Solution.SmoothConvexGrad3

open Challenge

local notation "ip" => @inner ℝ _ _

/-- Continuous-domain Baillon–Haddad interpolation inequality derived unconditionally from
    `SmoothConvexOn L f g`:
    `f(x) - f(y) - ⟨g(y), x - y⟩ - (1 / (2 L)) ‖g(x) - g(y)‖² ≥ 0`. -/
lemma pep_bracket_nonneg {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} (hf : SmoothConvexOn L f g) (x y : E) :
    0 ≤ f x - f y - ip (g y) (x - y) - (1 / (2 * L)) * ‖g x - g y‖ ^ 2 := by
  have hL : 0 < L := hf.L_pos
  have hLne : L ≠ 0 := ne_of_gt hL
  set z : E := x - (1 / L) • (g x - g y)
  have hconv : f y + ip (g y) (z - y) ≤ f z := hf.convex y z
  have hsmo : f z ≤ f x + ip (g x) (z - x) + (L / 2) * ‖z - x‖ ^ 2 := hf.smooth x z
  have hzx : z - x = -(1 / L) • (g x - g y) := by simp only [z, neg_smul]; abel
  have hzy : z - y = (x - y) - (1 / L) • (g x - g y) := by simp only [z]; abel
  have hnorm : (L / 2) * ‖z - x‖ ^ 2 = (1 / (2 * L)) * ‖g x - g y‖ ^ 2 := by
    rw [hzx, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos one_pos hL), mul_pow]
    field_simp [hLne]
  have hip1 : ip (g x) (z - x) = -(1 / L) * ip (g x) (g x - g y) := by
    rw [hzx, inner_smul_right]
  have hip2 : ip (g y) (z - y) = ip (g y) (x - y) - (1 / L) * ip (g y) (g x - g y) := by
    rw [hzy, inner_sub_right, inner_smul_right]
  have hdiff : ip (g x) (g x - g y) - ip (g y) (g x - g y) = ‖g x - g y‖ ^ 2 := by
    rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  have hmul : (1 / L) * (ip (g x) (g x - g y) - ip (g y) (g x - g y)) =
      (1 / L) * ‖g x - g y‖ ^ 2 := by rw [hdiff]
  have h2 : (1 / L) * ‖g x - g y‖ ^ 2 - (1 / (2 * L)) * ‖g x - g y‖ ^ 2 =
      (1 / (2 * L)) * ‖g x - g y‖ ^ 2 := by field_simp [hLne]; ring
  linarith

/-- Division-free scaled Baillon–Haddad bracket (`2 L` times `pep_bracket_nonneg`):
    `2 L f(x) - 2 L f(y) - 2 ⟨g(y), L • (x - y)⟩ - ‖g(x) - g(y)‖² ≥ 0`. -/
lemma pep_bracket_scaled {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {f : E → ℝ} {g : E → E} (hf : SmoothConvexOn L f g) (x y : E) :
    0 ≤ 2 * L * f x - 2 * L * f y - 2 * ip (g y) (L • (x - y)) - ‖g x - g y‖ ^ 2 := by
  have hL : 0 < L := hf.L_pos
  have hLne : L ≠ 0 := ne_of_gt hL
  have h1 := pep_bracket_nonneg hf x y
  have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * L) h1
  rw [inner_smul_right]
  have hrew : 2 * L * (f x - f y - ip (g y) (x - y) - 1 / (2 * L) * ‖g x - g y‖ ^ 2) =
      2 * L * f x - 2 * L * f y - 2 * (L * ip (g y) (x - y)) - ‖g x - g y‖ ^ 2 := by
    field_simp [hLne]
  linarith only [h2, hrew]

/-- Main Part 3 theorem: Unconditional Baillon–Haddad embedding `SmoothConvexOn L f g → CocoerciveOn L g`. -/
theorem smoothConvex_imp_cocoercive {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : E → ℝ) (g : E → E) (hf : SmoothConvexOn L f g) : CocoerciveOn L g where
  L_pos := hf.L_pos
  cocoercive := by
    intro x y
    have hL : 0 < L := hf.L_pos
    have hLne : L ≠ 0 := ne_of_gt hL
    have h1 := pep_bracket_nonneg hf x y
    have h2 := pep_bracket_nonneg hf y x
    rw [norm_sub_rev (g y) (g x)] at h2
    have hadd : 0 ≤ -(ip (g y) (x - y) + ip (g x) (y - x)) - (1 / L) * ‖g x - g y‖ ^ 2 := by
      have hhalf : (1 / (2 * L)) * ‖g x - g y‖ ^ 2 + (1 / (2 * L)) * ‖g x - g y‖ ^ 2 =
          (1 / L) * ‖g x - g y‖ ^ 2 := by field_simp [hLne]; ring
      linarith
    have hip : -(ip (g y) (x - y) + ip (g x) (y - x)) = ip (g x - g y) (x - y) := by
      have hny : ip (g x) (y - x) = -ip (g x) (x - y) := by rw [← inner_neg_right, neg_sub]
      rw [hny, inner_sub_left]; ring
    rw [hip] at hadd
    have hmul : 0 ≤ L * (ip (g x - g y) (x - y) - (1 / L) * ‖g x - g y‖ ^ 2) :=
      mul_nonneg (le_of_lt hL) hadd
    have hrew : L * (ip (g x - g y) (x - y) - (1 / L) * ‖g x - g y‖ ^ 2) =
        L * ip (g x - g y) (x - y) - ‖g x - g y‖ ^ 2 := by field_simp [hLne]
    linarith

/-- Tight rational bounds on `√2`: `1414/1000 < √2 < 1415/1000`. -/
lemma sqrt_two_bounds : (1414 / 1000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1415 / 1000 : ℝ) := by
  constructor
  · calc (1414 / 1000 : ℝ) = Real.sqrt ((1414 / 1000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · calc Real.sqrt 2 < Real.sqrt ((1415 / 1000 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = (1415 / 1000 : ℝ) := Real.sqrt_sq (by norm_num)

/-- Pure-integer polynomial certificate identity over `ℤ[r] / (r² - 2)` (zero divisions!)
    certifying the exact rank-1 PEP Gram identity (divided by the unit `(3 - 2√2)² = (17 + 12√2)⁻¹`)
    for `‖g_3‖² ≤ (3 - 2√2)² L² ‖x_0 - x*‖²` under `h = (√2, 2, √2)`.
    All 12 dual multipliers are strictly positive in `ℤ[√2]`, and the single rank-1 Gram
    square is `‖L (x_3 - x*) - g_3‖²`. -/
lemma grad3_scalar_gram_identity (r F0 F1 F2 F3 Fs D0 n1 n2 n3 n4
    p01 p02 p03 p04 p12 p13 p14 p23 p24 p34 : ℝ) (hr2 : r ^ 2 = 2) :
    (1 + r) * (F0 - F1 - 2 * (r * p12) - (n1 - 2 * p12 + n2)) +
    (F1 - F0 + 2 * (r * n1) - (n2 - 2 * p12 + n1)) +
    (2 + r) * (F1 - F2 - 2 * (2 * p23) - (n2 - 2 * p23 + n3)) +
    (1 + r) * (F1 - F3 - 2 * (2 * p24 + r * p34) - (n2 - 2 * p24 + n4)) +
    (7 + 5 * r) * (F2 - F3 - 2 * (r * p34) - (n3 - 2 * p34 + n4)) +
    (1 + r) * (F3 - F1 + 2 * (2 * n2 + r * p23) - (n4 - 2 * p24 + n2)) +
    (5 + 3 * r) * (F3 - F2 + 2 * (r * n3) - (n4 - 2 * p34 + n3)) +
    (3 + 2 * r) * (F3 - Fs - n4) +
    r * (Fs - F0 + 2 * p01 - n1) +
    2 * (Fs - F1 + 2 * (p02 - r * p12) - n2) +
    r * (Fs - F2 + 2 * (p03 - r * p13 - 2 * p23) - n3) +
    (Fs - F3 + 2 * (p04 - r * p14 - 2 * p24 - r * p34) - n4) +
    (D0 + 2 * n1 + 4 * n2 + 2 * n3 + n4 -
      2 * r * p01 - 4 * p02 - 2 * r * p03 - 2 * p04 +
      4 * r * p12 + 4 * p13 + 2 * r * p14 +
      4 * r * p23 + 4 * p24 + 2 * r * p34)
    = D0 - (17 + 12 * r) * n4 := by
  have hF :
      (1 + r) * (F0 - F1) + (F1 - F0) + (2 + r) * (F1 - F2) + (1 + r) * (F1 - F3) +
      (7 + 5 * r) * (F2 - F3) + (1 + r) * (F3 - F1) + (5 + 3 * r) * (F3 - F2) +
      (3 + 2 * r) * (F3 - Fs) + r * (Fs - F0) + 2 * (Fs - F1) + r * (Fs - F2) + (Fs - F3) = 0 := by
    ring
  have hG :
      (1 + r) * (-2 * (r * p12) - (n1 - 2 * p12 + n2)) +
      (2 * (r * n1) - (n2 - 2 * p12 + n1)) +
      (2 + r) * (-2 * (2 * p23) - (n2 - 2 * p23 + n3)) +
      (1 + r) * (-2 * (2 * p24 + r * p34) - (n2 - 2 * p24 + n4)) +
      (7 + 5 * r) * (-2 * (r * p34) - (n3 - 2 * p34 + n4)) +
      (1 + r) * (2 * (2 * n2 + r * p23) - (n4 - 2 * p24 + n2)) +
      (5 + 3 * r) * (2 * (r * n3) - (n4 - 2 * p34 + n3)) +
      (3 + 2 * r) * (-n4) +
      r * (2 * p01 - n1) +
      2 * (2 * (p02 - r * p12) - n2) +
      r * (2 * (p03 - r * p13 - 2 * p23) - n3) +
      (2 * (p04 - r * p14 - 2 * p24 - r * p34) - n4) +
      (2 * n1 + 4 * n2 + 2 * n3 + n4 -
        2 * r * p01 - 4 * p02 - 2 * r * p03 - 2 * p04 +
        4 * r * p12 + 4 * p13 + 2 * r * p14 +
        4 * r * p23 + 4 * p24 + 2 * r * p34) =
      -(17 + 12 * r) * n4 := by
    have hsplit :
        (1 + r) * (-2 * (r * p12) - (n1 - 2 * p12 + n2)) +
        (2 * (r * n1) - (n2 - 2 * p12 + n1)) +
        (2 + r) * (-2 * (2 * p23) - (n2 - 2 * p23 + n3)) +
        (1 + r) * (-2 * (2 * p24 + r * p34) - (n2 - 2 * p24 + n4)) +
        (7 + 5 * r) * (-2 * (r * p34) - (n3 - 2 * p34 + n4)) +
        (1 + r) * (2 * (2 * n2 + r * p23) - (n4 - 2 * p24 + n2)) +
        (5 + 3 * r) * (2 * (r * n3) - (n4 - 2 * p34 + n3)) +
        (3 + 2 * r) * (-n4) +
        r * (2 * p01 - n1) +
        2 * (2 * (p02 - r * p12) - n2) +
        r * (2 * (p03 - r * p13 - 2 * p23) - n3) +
        (2 * (p04 - r * p14 - 2 * p24 - r * p34) - n4) +
        (2 * n1 + 4 * n2 + 2 * n3 + n4 -
          2 * r * p01 - 4 * p02 - 2 * r * p03 - 2 * p04 +
          4 * r * p12 + 4 * p13 + 2 * r * p14 +
          4 * r * p23 + 4 * p24 + 2 * r * p34) +
        (17 + 12 * r) * n4 =
        (r ^ 2 - 2) * (6 * n3 - 2 * p12 - 2 * p13 + 2 * p23 - 12 * p34) := by
      ring
    rw [hr2] at hsplit
    linarith
  linarith

/-- Helper: expand `‖v0 - r•v1 - 2•v2 - r•v3 - v4‖²` in any real inner product space. -/
lemma norm_grad3_cert_sq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) (hr2 : r ^ 2 = 2) (v0 v1 v2 v3 v4 : E) :
    ‖v0 - r • v1 - (2 : ℝ) • v2 - r • v3 - v4‖ ^ 2 =
      ‖v0‖ ^ 2 + 2 * ‖v1‖ ^ 2 + 4 * ‖v2‖ ^ 2 + 2 * ‖v3‖ ^ 2 + ‖v4‖ ^ 2 -
      2 * r * ip v1 v0 - 4 * ip v2 v0 - 2 * r * ip v3 v0 - 2 * ip v4 v0 +
      4 * r * ip v2 v1 + 4 * ip v3 v1 + 2 * r * ip v4 v1 +
      4 * r * ip v3 v2 + 4 * ip v4 v2 + 2 * r * ip v4 v3 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  rw [real_inner_comm v1 v0, real_inner_comm v2 v0, real_inner_comm v3 v0, real_inner_comm v4 v0,
      real_inner_comm v2 v1, real_inner_comm v3 v1, real_inner_comm v4 v1,
      real_inner_comm v3 v2, real_inner_comm v4 v2, real_inner_comm v4 v3]
  have h1 :
      ‖v0‖ ^ 2 - r * ip v1 v0 - 2 * ip v2 v0 - r * ip v3 v0 - ip v4 v0 -
      (r * ip v1 v0 - r * (r * ‖v1‖ ^ 2) - r * (2 * ip v2 v1) - r * (r * ip v3 v1) - r * ip v4 v1) -
      (2 * ip v2 v0 - 2 * (r * ip v2 v1) - 2 * (2 * ‖v2‖ ^ 2) - 2 * (r * ip v3 v2) - 2 * ip v4 v2) -
      (r * ip v3 v0 - r * (r * ip v3 v1) - r * (2 * ip v3 v2) - r * (r * ‖v3‖ ^ 2) - r * ip v4 v3) -
      (ip v4 v0 - r * ip v4 v1 - 2 * ip v4 v2 - r * ip v4 v3 - ‖v4‖ ^ 2) -
      (‖v0‖ ^ 2 + 2 * ‖v1‖ ^ 2 + 4 * ‖v2‖ ^ 2 + 2 * ‖v3‖ ^ 2 + ‖v4‖ ^ 2 -
        2 * r * ip v1 v0 - 4 * ip v2 v0 - 2 * r * ip v3 v0 - 2 * ip v4 v0 +
        4 * r * ip v2 v1 + 4 * ip v3 v1 + 2 * r * ip v4 v1 +
        4 * r * ip v3 v2 + 4 * ip v4 v2 + 2 * r * ip v4 v3) =
      (r ^ 2 - 2) * (‖v1‖ ^ 2 + 2 * ip v3 v1 + ‖v3‖ ^ 2) := by
    ring
  rw [hr2] at h1
  linarith

/-- Main Part 4A theorem: Universal Hilbert-space upper bound for 3-step symmetric long-step
    gradient descent `h = (√2, 2, √2)` on `L`-smooth convex functions:
    `‖g(x_3)‖² ≤ (3 - 2√2)² L² ‖x_0 - x*‖²`. -/
theorem smoothConvex_grad3_upper_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : E → ℝ) (g : E → E) (hf : SmoothConvexOn L f g)
    (x0 xStar : E) (hmin : g xStar = 0) :
    ‖g (forwardIter L g hGrad3 x0 3)‖ ^ 2 ≤
      (3 - 2 * Real.sqrt 2) ^ 2 * L ^ 2 * ‖x0 - xStar‖ ^ 2 := by
  have hL : 0 < L := hf.L_pos
  have hLne : L ≠ 0 := ne_of_gt hL
  set r : ℝ := Real.sqrt 2
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  set c : ℝ := (3 - 2 * r) ^ 2
  have hc_nn : 0 ≤ c := sq_nonneg _
  set x1 := forwardIter L g hGrad3 x0 1
  set x2 := forwardIter L g hGrad3 x0 2
  set x3 := forwardIter L g hGrad3 x0 3
  set g0 := g x0
  set g1 := g x1
  set g2 := g x2
  set g3 := g x3
  set d0 : E := L • (x0 - xStar)
  have hx1_def : x1 = x0 - (r / L) • g0 := rfl
  have hx2_def : x2 = x1 - (2 / L) • g1 := rfl
  have hx3_def : x3 = x2 - (r / L) • g2 := rfl
  have hsmul_r : L • ((r / L) • g0) = r • g0 := by
    rw [smul_smul, mul_div_cancel₀ r hLne]
  have hsmul_2 : L • ((2 / L) • g1) = (2 : ℝ) • g1 := by
    rw [smul_smul, mul_div_cancel₀ (2 : ℝ) hLne]
  have hsmul_r2 : L • ((r / L) • g2) = r • g2 := by
    rw [smul_smul, mul_div_cancel₀ r hLne]
  have hx01 : L • (x0 - x1) = r • g0 := by
    have : x0 - x1 = (r / L) • g0 := by rw [hx1_def]; abel
    rw [this, hsmul_r]
  have hx10 : L • (x1 - x0) = -(r • g0) := by
    have : x1 - x0 = -(x0 - x1) := by abel
    rw [this, smul_neg, hx01]
  have hx12 : L • (x1 - x2) = (2 : ℝ) • g1 := by
    have : x1 - x2 = (2 / L) • g1 := by rw [hx2_def]; abel
    rw [this, hsmul_2]
  have hx23 : L • (x2 - x3) = r • g2 := by
    have : x2 - x3 = (r / L) • g2 := by rw [hx3_def]; abel
    rw [this, hsmul_r2]
  have hx13 : L • (x1 - x3) = (2 : ℝ) • g1 + r • g2 := by
    have : x1 - x3 = (x1 - x2) + (x2 - x3) := by abel
    rw [this, smul_add, hx12, hx23]
  have hx31 : L • (x3 - x1) = -((2 : ℝ) • g1 + r • g2) := by
    have : x3 - x1 = -(x1 - x3) := by abel
    rw [this, smul_neg, hx13]
  have hx32 : L • (x3 - x2) = -(r • g2) := by
    have : x3 - x2 = -(x2 - x3) := by abel
    rw [this, smul_neg, hx23]
  have hx1s : L • (x1 - xStar) = d0 - r • g0 := by
    have : x1 - xStar = (x0 - xStar) - (x0 - x1) := by abel
    rw [this, smul_sub, hx01]
  have hx2s : L • (x2 - xStar) = d0 - r • g0 - (2 : ℝ) • g1 := by
    have : x2 - xStar = (x1 - xStar) - (x1 - x2) := by abel
    rw [this, smul_sub, hx1s, hx12]
  have hx3s : L • (x3 - xStar) = d0 - r • g0 - (2 : ℝ) • g1 - r • g2 := by
    have : x3 - xStar = (x2 - xStar) - (x2 - x3) := by abel
    rw [this, smul_sub, hx2s, hx23]
  have hB01 := pep_bracket_scaled hf x0 x1
  have hB10 := pep_bracket_scaled hf x1 x0
  have hB12 := pep_bracket_scaled hf x1 x2
  have hB13 := pep_bracket_scaled hf x1 x3
  have hB23 := pep_bracket_scaled hf x2 x3
  have hB31 := pep_bracket_scaled hf x3 x1
  have hB32 := pep_bracket_scaled hf x3 x2
  have hB3s : 0 ≤ 2 * L * f x3 - 2 * L * f xStar - ‖g3‖ ^ 2 := by
    have h := pep_bracket_scaled hf x3 xStar
    rw [hmin, inner_zero_left, mul_zero, sub_zero, sub_zero] at h
    exact h
  have hBs0 : 0 ≤ 2 * L * f xStar - 2 * L * f x0 + 2 * ip g0 d0 - ‖g0‖ ^ 2 := by
    have h := pep_bracket_scaled hf xStar x0
    have hnx : L • (xStar - x0) = -d0 := by simp only [d0, ← smul_neg, neg_sub]
    rw [hmin, zero_sub, norm_neg, hnx, inner_neg_right, mul_neg, sub_neg_eq_add] at h
    exact h
  have hBs1 : 0 ≤ 2 * L * f xStar - 2 * L * f x1 + 2 * ip g1 (L • (x1 - xStar)) - ‖g1‖ ^ 2 := by
    have h := pep_bracket_scaled hf xStar x1
    have hnx : L • (xStar - x1) = -(L • (x1 - xStar)) := by rw [← smul_neg, neg_sub]
    rw [hmin, zero_sub, norm_neg, hnx, inner_neg_right, mul_neg, sub_neg_eq_add] at h
    exact h
  have hBs2 : 0 ≤ 2 * L * f xStar - 2 * L * f x2 + 2 * ip g2 (L • (x2 - xStar)) - ‖g2‖ ^ 2 := by
    have h := pep_bracket_scaled hf xStar x2
    have hnx : L • (xStar - x2) = -(L • (x2 - xStar)) := by rw [← smul_neg, neg_sub]
    rw [hmin, zero_sub, norm_neg, hnx, inner_neg_right, mul_neg, sub_neg_eq_add] at h
    exact h
  have hBs3 : 0 ≤ 2 * L * f xStar - 2 * L * f x3 + 2 * ip g3 (L • (x3 - xStar)) - ‖g3‖ ^ 2 := by
    have h := pep_bracket_scaled hf xStar x3
    have hnx : L • (xStar - x3) = -(L • (x3 - xStar)) := by rw [← smul_neg, neg_sub]
    rw [hmin, zero_sub, norm_neg, hnx, inner_neg_right, mul_neg, sub_neg_eq_add] at h
    exact h
  set w : E := d0 - r • g0 - (2 : ℝ) • g1 - r • g2 - g3
  have hw_nn : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
  have hsum_nn :
      0 ≤ (1 + r) * (2 * L * f x0 - 2 * L * f x1 - 2 * ip g1 (L • (x0 - x1)) - ‖g0 - g1‖ ^ 2) +
          (2 * L * f x1 - 2 * L * f x0 - 2 * ip g0 (L • (x1 - x0)) - ‖g1 - g0‖ ^ 2) +
          (2 + r) * (2 * L * f x1 - 2 * L * f x2 - 2 * ip g2 (L • (x1 - x2)) - ‖g1 - g2‖ ^ 2) +
          (1 + r) * (2 * L * f x1 - 2 * L * f x3 - 2 * ip g3 (L • (x1 - x3)) - ‖g1 - g3‖ ^ 2) +
          (7 + 5 * r) * (2 * L * f x2 - 2 * L * f x3 - 2 * ip g3 (L • (x2 - x3)) - ‖g2 - g3‖ ^ 2) +
          (1 + r) * (2 * L * f x3 - 2 * L * f x1 - 2 * ip g1 (L • (x3 - x1)) - ‖g3 - g1‖ ^ 2) +
          (5 + 3 * r) * (2 * L * f x3 - 2 * L * f x2 - 2 * ip g2 (L • (x3 - x2)) - ‖g3 - g2‖ ^ 2) +
          (3 + 2 * r) * (2 * L * f x3 - 2 * L * f xStar - ‖g3‖ ^ 2) +
          r * (2 * L * f xStar - 2 * L * f x0 + 2 * ip g0 d0 - ‖g0‖ ^ 2) +
          2 * (2 * L * f xStar - 2 * L * f x1 + 2 * ip g1 (L • (x1 - xStar)) - ‖g1‖ ^ 2) +
          r * (2 * L * f xStar - 2 * L * f x2 + 2 * ip g2 (L • (x2 - xStar)) - ‖g2‖ ^ 2) +
          (2 * L * f xStar - 2 * L * f x3 + 2 * ip g3 (L • (x3 - xStar)) - ‖g3‖ ^ 2) +
          ‖w‖ ^ 2 := by
    have t1 := mul_nonneg (by linarith only [hr_pos] : (0 : ℝ) ≤ 1 + r) hB01
    have t3 := mul_nonneg (by linarith only [hr_pos] : (0 : ℝ) ≤ 2 + r) hB12
    have t4 := mul_nonneg (by linarith only [hr_pos] : (0 : ℝ) ≤ 1 + r) hB13
    have t5 := mul_nonneg (by linarith only [hr_pos] : (0 : ℝ) ≤ 7 + 5 * r) hB23
    have t6 := mul_nonneg (by linarith only [hr_pos] : (0 : ℝ) ≤ 1 + r) hB31
    have t7 := mul_nonneg (by linarith only [hr_pos] : (0 : ℝ) ≤ 5 + 3 * r) hB32
    have t8 := mul_nonneg (by linarith only [hr_pos] : (0 : ℝ) ≤ 3 + 2 * r) hB3s
    have t9 := mul_nonneg (le_of_lt hr_pos) hBs0
    have t10 := mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hBs1
    have t11 := mul_nonneg (le_of_lt hr_pos) hBs2
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg t1 hB10) t3) t4) t5) t6) t7)
      t8) t9) t10) t11) hBs3) hw_nn
  rw [hx01, hx10, hx12, hx13, hx23, hx31, hx32, hx1s, hx2s, hx3s] at hsum_nn
  simp only [inner_neg_right, inner_add_right, inner_sub_right, inner_smul_right,
    norm_sub_sq_real, real_inner_self_eq_norm_sq, mul_neg, sub_neg_eq_add] at hsum_nn
  rw [norm_grad3_cert_sq r hr2 d0 g0 g1 g2 g3] at hsum_nn
  simp only [real_inner_comm g1 g0, real_inner_comm g2 g1, real_inner_comm g3 g1,
      real_inner_comm g3 g2] at hsum_nn
  have hd0_norm : ‖d0‖ ^ 2 = L ^ 2 * ‖x0 - xStar‖ ^ 2 := by
    simp only [d0, norm_smul, Real.norm_eq_abs, abs_of_pos hL, mul_pow]
  rw [hd0_norm] at hsum_nn
  have hid := grad3_scalar_gram_identity r
    (2 * L * f x0) (2 * L * f x1) (2 * L * f x2) (2 * L * f x3) (2 * L * f xStar)
    (L ^ 2 * ‖x0 - xStar‖ ^ 2) (‖g0‖ ^ 2) (‖g1‖ ^ 2) (‖g2‖ ^ 2) (‖g3‖ ^ 2)
    (ip g0 d0) (ip g1 d0) (ip g2 d0) (ip g3 d0)
    (ip g1 g0) (ip g2 g0) (ip g3 g0)
    (ip g2 g1) (ip g3 g1) (ip g3 g2) hr2
  rw [hid] at hsum_nn
  have hunit : c * (17 + 12 * r) = 1 := by
    dsimp only [c]
    nlinarith only [hr2]
  have hmul : 0 ≤ c * (L ^ 2 * ‖x0 - xStar‖ ^ 2 - (17 + 12 * r) * ‖g3‖ ^ 2) :=
    mul_nonneg hc_nn hsum_nn
  have hfinal : c * (L ^ 2 * ‖x0 - xStar‖ ^ 2 - (17 + 12 * r) * ‖g3‖ ^ 2) =
      c * L ^ 2 * ‖x0 - xStar‖ ^ 2 - ‖g3‖ ^ 2 := by
    calc c * (L ^ 2 * ‖x0 - xStar‖ ^ 2 - (17 + 12 * r) * ‖g3‖ ^ 2)
        = c * L ^ 2 * ‖x0 - xStar‖ ^ 2 - (c * (17 + 12 * r)) * ‖g3‖ ^ 2 := by ring
      _ = c * L ^ 2 * ‖x0 - xStar‖ ^ 2 - ‖g3‖ ^ 2 := by rw [hunit, one_mul]
  linarith only [hmul, hfinal]

/-- Main Part 4B theorem: Strict `> 3.5×` cyclic-monotonicity separation at `N = 3`:
    `(35 / 10) * (3 - 2√2)² < cocoRate 3 = 27 / 256`. -/
theorem cyclic_monotonicity_separation_n3 :
    (35 / 10 : ℝ) * (3 - 2 * Real.sqrt 2) ^ 2 < cocoRate 3 := by
  have hb := sqrt_two_bounds
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  unfold cocoRate
  norm_num
  nlinarith

end Solution.SmoothConvexGrad3

namespace Solution.Main

open Challenge Solution.NoHedgingLowerBound Solution.CocoercivePotential Solution.SmoothConvexGrad3

/-- Main target theorem matching `Challenge.pep_cocoercive_no_hedging_dichotomy` with zero
    statement drift: certifies simultaneously the all-`N` quantitative no-hedging impossibility
    and strict uniqueness of constant unit stepsize `h ≡ 1` for `(1 / L)`-cocoercive operators,
    the matching all-`N` upper bound via an exact telescoping potential, the Baillon–Haddad
    embedding, and the `> 3.5×` cyclic-monotonicity separation witness at `N = 3`. -/
theorem pep_cocoercive_no_hedging_dichotomy : Challenge.pep_cocoercive_no_hedging_dichotomy := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro N hN L R hL hR h
    exact cocoercive_no_hedging_lower_bound N hN L R hL hR h
  · intro E _ _ N hN L F hF x0 xStar hzero
    exact cocoercive_unit_step_upper_bound N hN L F hF x0 xStar hzero
  · intro E _ _ L f g hf
    exact smoothConvex_imp_cocoercive L f g hf
  · refine ⟨?_, cyclic_monotonicity_separation_n3⟩
    intro E _ _ L f g hf x0 xStar hmin
    exact smoothConvex_grad3_upper_bound L f g hf x0 xStar hmin

end Solution.Main
