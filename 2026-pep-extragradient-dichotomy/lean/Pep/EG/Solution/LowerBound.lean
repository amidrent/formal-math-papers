import Pep.EG.Challenge
import Pep.EG.Solution.Schedule
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Solution.LowerBound

open Challenge Solution.Schedule

/-- 2D skew-symmetric linear operator `F(z) = L * i * z` on `ℂ ≅ ℝ²`. -/
noncomputable def skewOp (L : ℝ) (z : ℂ) : ℂ :=
  (L : ℂ) * Complex.I * z

/-- `skewOp L` is unconditionally `L`-Lipschitz and monotone on `ℂ` for every `L > 0`. -/
lemma skewOp_monotoneLipschitz {L : ℝ} (hL : 0 < L) :
    MonotoneLipschitzOn L (skewOp L) where
  L_pos := hL
  monotone := by
    intro x y
    rw [Complex.inner]
    have hsub : skewOp L x - skewOp L y = (L : ℂ) * Complex.I * (x - y) := by
      simp only [skewOp]; ring
    rw [hsub]
    have hconj : (starRingEnd ℂ) ((L : ℂ) * Complex.I * (x - y)) =
        (L : ℂ) * (-Complex.I) * (starRingEnd ℂ) (x - y) := by
      simp [map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hconj]
    have hre : ((x - y) * ((L : ℂ) * -Complex.I * (starRingEnd ℂ) (x - y))).re = 0 := by
      have h1 : (x - y) * ((L : ℂ) * -Complex.I * (starRingEnd ℂ) (x - y)) =
          -Complex.I * ((L : ℂ) * ((x - y) * (starRingEnd ℂ) (x - y))) := by ring
      rw [h1, Complex.mul_conj]
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  lipschitz := by
    intro x y
    have hsub : skewOp L x - skewOp L y = (L : ℂ) * Complex.I * (x - y) := by
      simp only [skewOp]; ring
    rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL,
        Complex.norm_I, mul_one, mul_pow]

/-- Exact 1-step complex contraction factor of Extragradient on `skewOp L`:
    `x_{k+1} = ((1 - g_k²) - g_k * i) * x_k`, hence `‖x_{k+1}‖² = (1 - g_k² + g_k⁴) * ‖x_k‖²`. -/
lemma skewOp_eg_step_norm_sq {L : ℝ} (hL : 0 < L) (g : ℕ → ℝ) (x0 : ℂ) (k : ℕ) :
    ‖egIterate L (skewOp L) g x0 (k + 1)‖ ^ 2 =
      (1 - (g k) ^ 2 + (g k) ^ 4) * ‖egIterate L (skewOp L) g x0 k‖ ^ 2 := by
  have hLne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hL)
  set xk := egIterate L (skewOp L) g x0 k
  have hstep : egIterate L (skewOp L) g x0 (k + 1) =
      (((1 - (g k) ^ 2 : ℝ) : ℂ) - ((g k : ℝ) : ℂ) * Complex.I) * xk := by
    simp only [egIterate, skewOp, Complex.real_smul, Complex.ofReal_div]
    push_cast
    field_simp [hLne]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hstep, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq]
  have hns : Complex.normSq (((1 - (g k) ^ 2 : ℝ) : ℂ) - ((g k : ℝ) : ℂ) * Complex.I) =
      1 - (g k) ^ 2 + (g k) ^ 4 := by
    set a : ℝ := 1 - (g k) ^ 2
    set b : ℝ := g k
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    simp only [a, b]
    ring
  rw [hns]

/-- Exact all-`N` norm-squared formula for `egStep` on `skewOp L`:
    `‖egIterate L (skewOp L) egStep x0 k‖² = egRate k * ‖x0‖²`. -/
lemma skewOp_egStep_norm_sq {L : ℝ} (hL : 0 < L) (x0 : ℂ) (k : ℕ) :
    ‖egIterate L (skewOp L) egStep x0 k‖ ^ 2 = egRate k * ‖x0‖ ^ 2 := by
  induction k with
  | zero => simp [egIterate, egRate]
  | succ k ih =>
    rw [skewOp_eg_step_norm_sq hL egStep x0 k, ih]
    have h2 : (egStep k) ^ 2 = egStepSq k := egStep_sq k
    have h4 : (egStep k) ^ 4 = (egStepSq k) ^ 2 := by
      calc (egStep k) ^ 4 = ((egStep k) ^ 2) ^ 2 := by ring
        _ = (egStepSq k) ^ 2 := by rw [h2]
    rw [h2, h4, egRate_mul_rec k]
    ring

/-- Universal all-`N` matching lower bound on `ℂ ≅ ℝ²` for the increasing-stepsize
    Extragradient schedule `egStep`. -/
theorem eg_increasing_exact_lower_bound (N : ℕ) (_hN : 1 ≤ N) (L R : ℝ)
    (hL : 0 < L) (hR : 0 ≤ R) :
    ∃ (F : ℂ → ℂ) (x0 : ℂ),
      MonotoneLipschitzOn L F ∧
      F 0 = 0 ∧
      ‖x0‖ = R ∧
      ‖F (egIterate L F egStep x0 N)‖ ^ 2 = egRate N * L ^ 2 * R ^ 2 := by
  refine ⟨skewOp L, (R : ℂ), skewOp_monotoneLipschitz hL, ?_, ?_, ?_⟩
  · simp [skewOp]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  · simp only [skewOp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL,
      Complex.norm_I, mul_one, mul_pow]
    rw [skewOp_egStep_norm_sq hL (R : ℂ) N, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
    ring

/-- Existence of the positive reciprocal plastic constant `γp = 1/ψ` solving `γp³ + γp² = 1`. -/
theorem plastic_reciprocal_exists : ∃ γp : ℝ, 0 < γp ∧ γp ^ 3 + γp ^ 2 = 1 := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ 3 + x ^ 2) (Set.Icc (3 / 4 : ℝ) 1) := by
    fun_prop
  have hmem : (1 : ℝ) ∈ Set.Icc (((3 / 4 : ℝ) ^ 3 + (3 / 4 : ℝ) ^ 2)) ((1 : ℝ) ^ 3 + (1 : ℝ) ^ 2) := by
    constructor <;> norm_num
  obtain ⟨γp, hγ_mem, hγ_eq⟩ := intermediate_value_Icc (by norm_num : (3 / 4 : ℝ) ≤ 1) hcont hmem
  exact ⟨γp, by linarith [hγ_mem.1], hγ_eq⟩

/-- Matching 2D exact equality for constant-step 3-step Extragradient at the plastic constant `γp`. -/
theorem eg_plastic_n3_lower_bound {γp : ℝ} (_hγ0 : 0 < γp) (hγeq : γp ^ 3 + γp ^ 2 = 1)
    (L R : ℝ) (hL : 0 < L) (hR : 0 ≤ R) :
    ∃ (F : ℂ → ℂ) (x0 : ℂ),
      MonotoneLipschitzOn L F ∧
      F 0 = 0 ∧
      ‖x0‖ = R ∧
      ‖F (egIterate L F (fun _ => γp) x0 3)‖ ^ 2 = γp ^ 3 * L ^ 2 * R ^ 2 := by
  refine ⟨skewOp L, (R : ℂ), skewOp_monotoneLipschitz hL, ?_, ?_, ?_⟩
  · simp [skewOp]
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
  · simp only [skewOp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL,
      Complex.norm_I, mul_one, mul_pow]
    rw [skewOp_eg_step_norm_sq hL (fun _ => γp) (R : ℂ) 2,
        skewOp_eg_step_norm_sq hL (fun _ => γp) (R : ℂ) 1,
        skewOp_eg_step_norm_sq hL (fun _ => γp) (R : ℂ) 0]
    simp only [egIterate, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR]
    have h_alpha : 1 - γp ^ 2 + γp ^ 4 = γp := by nlinarith
    rw [h_alpha]
    ring

/-- Strict dominance hierarchy at `N = 3`:
    `1 / √2 < γp`, `egRate 3 = (25 - √301) / 18 < γp³ < 4 / 7`. -/
theorem eg_plastic_n3_hierarchy {γp : ℝ} (hγ0 : 0 < γp) (hγeq : γp ^ 3 + γp ^ 2 = 1) :
    1 / Real.sqrt 2 < γp ∧ egRate 3 < γp ^ 3 ∧ γp ^ 3 < 4 / 7 := by
  -- Tight rational bracket: 3/4 < γp < 755/1000
  have hlo : (3 / 4 : ℝ) < γp := by
    by_contra hle; push Not at hle
    have h2 : γp ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by nlinarith
    have h3 : γp ^ 3 ≤ (3 / 4 : ℝ) ^ 3 := by nlinarith
    linarith
  have hhi : γp < (755 / 1000 : ℝ) := by
    by_contra hge; push Not at hge
    have h2 : (755 / 1000 : ℝ) ^ 2 ≤ γp ^ 2 := by nlinarith
    have h3 : (755 / 1000 : ℝ) ^ 3 ≤ γp ^ 3 := by nlinarith
    linarith
  have h1 : 1 / Real.sqrt 2 < γp := by
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h14 : (14 / 10 : ℝ) < Real.sqrt 2 := by
      calc (14 / 10 : ℝ) = Real.sqrt ((14 / 10 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [div_lt_iff₀ hs2_pos]
    nlinarith
  have h2 : egRate 3 < γp ^ 3 := by
    have hP3_lt : egRate 3 < 4251 / 10000 := egRate_small_bounds.1
    have hγ3_gt : (429 / 1000 : ℝ) < γp ^ 3 := by nlinarith
    linarith
  have h3 : γp ^ 3 < 4 / 7 := by nlinarith
  exact ⟨h1, h2, h3⟩

end Solution.LowerBound
