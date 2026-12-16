import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# Master Decreasing-Weight Variational ODE & Discrete Induction (Subtrack A)

For any curvature-gain parameter `κ ∈ (0, 2)`, defines the exact Euler–Lagrange
extremals on `s ∈ [0, 1]` with `z(s) = 4 - (4 - κ) s ∈ [κ, 4]` and `m = (4 - 2 κ) / (4 - κ)`:
  - `WVar κ s = (4^(2 - m) / (4 - κ)) * (z(s)^(m - 1) - κ * z(s)^(m - 2))`
  - `aVar κ s = (4^(1 - m) / (4 - κ)) * (4 * z(s)^(m - 1) - z(s)^m)`
  - `gVar κ s = (2 * κ / z(s)) * aVar κ s`

Proves the unified 4-line discrete MVT induction theorem:
  `recA κ N N ≥ (N - c) * (4 / κ) ^ (κ / (4 - κ))` for every `c ≥ 2 + 8 / κ` and `N > c`,
plus exact rational lower bounds on the three flagship algebraic constants.
-/

namespace Solution.MasterVariational

open Real

/-- Helper: `x * x ^ p = x ^ (p + 1)` for `x > 0`. -/
lemma mul_rpow_self {x p : ℝ} (hx : 0 < x) : x * x ^ p = x ^ (p + 1) := by
  rw [mul_comm, ← Real.rpow_add_one hx.ne']

/-- Linear coordinate `z(s) = 4 - (4 - κ) s` mapping `[0, 1]` onto `[κ, 4]`. -/
noncomputable def zVar (κ s : ℝ) : ℝ :=
  4 - (4 - κ) * s

/-- Exact rational Euler–Lagrange exponent `m(κ) = (4 - 2 κ) / (4 - κ)`. -/
noncomputable def mExp (κ : ℝ) : ℝ :=
  (4 - 2 * κ) / (4 - κ)

/-- Exact decreasing distance weight `W(s)` with `W(0) = 1`, `W(1) = 0`. -/
noncomputable def WVar (κ s : ℝ) : ℝ :=
  ((4 : ℝ) ^ (2 - mExp κ) / (4 - κ)) *
    ((zVar κ s) ^ (mExp κ - 1) - κ * (zVar κ s) ^ (mExp κ - 2))

/-- Exact scaled Lyapunov accumulation `a(s)` with `a(0) = 0`, `a(1) = (4/κ)^(κ/(4-κ))`. -/
noncomputable def aVar (κ s : ℝ) : ℝ :=
  ((4 : ℝ) ^ (1 - mExp κ) / (4 - κ)) *
    (4 * (zVar κ s) ^ (mExp κ - 1) - (zVar κ s) ^ (mExp κ))

/-- Auxiliary drift function `g(s) = (2 κ / z(s)) * a(s)`. -/
noncomputable def gVar (κ s : ℝ) : ℝ :=
  (2 * κ / zVar κ s) * aVar κ s

/-- Discrete weight sequence `W_k = WVar κ (k / N)` for horizon `N`. -/
noncomputable def WDisc (κ : ℝ) (N k : ℕ) : ℝ :=
  WVar κ ((k : ℝ) / (N : ℝ))

/-- Pure square-root discrete accumulation recurrence:
    `A_0 = 0`, `A_{k+1} = A_k + W_{k+1} + √(κ * (W_k - W_{k+1}) * A_k)`. -/
noncomputable def recA (κ : ℝ) (N : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    recA κ N k + WDisc κ N (k + 1) +
      Real.sqrt (κ * (WDisc κ N k - WDisc κ N (k + 1)) * recA κ N k)

/-! ### Basic properties of `zVar`, `mExp`, `WVar`, `aVar`, `gVar` -/

lemma zVar_bounds {κ s : ℝ} (hκ4 : κ < 4) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    κ ≤ zVar κ s ∧ zVar κ s ≤ 4 := by
  unfold zVar
  constructor <;> nlinarith

lemma zVar_pos {κ s : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 < zVar κ s :=
  lt_of_lt_of_le hκ0 (zVar_bounds hκ4 hs0 hs1).1

lemma mExp_identities {κ : ℝ} (hκ4 : κ < 4) :
    mExp κ - 1 = -κ / (4 - κ) ∧
    mExp κ - 2 = -4 / (4 - κ) ∧
    1 - mExp κ = κ / (4 - κ) ∧
    2 - mExp κ = 4 / (4 - κ) := by
  unfold mExp
  have hne : (4 : ℝ) - κ ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

lemma WVar_zero {κ : ℝ} (hκ4 : κ < 4) : WVar κ 0 = 1 := by
  unfold WVar zVar
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hne : (4 : ℝ) - κ ≠ 0 := by linarith
  simp only [mul_zero, sub_zero]
  set m := mExp κ
  have h1 : (4 : ℝ) ^ (2 - m) * (4 : ℝ) ^ (m - 1) = 4 := by
    rw [← Real.rpow_add h4pos]
    have hexp : (2 - m) + (m - 1) = (1 : ℝ) := by ring
    rw [hexp, Real.rpow_one]
  have h2 : (4 : ℝ) ^ (2 - m) * (4 : ℝ) ^ (m - 2) = 1 := by
    rw [← Real.rpow_add h4pos]
    have hexp : (2 - m) + (m - 2) = (0 : ℝ) := by ring
    rw [hexp, Real.rpow_zero]
  calc
    (4 : ℝ) ^ (2 - m) / (4 - κ) * ((4 : ℝ) ^ (m - 1) - κ * (4 : ℝ) ^ (m - 2))
        = ((4 : ℝ) ^ (2 - m) * (4 : ℝ) ^ (m - 1) -
            κ * ((4 : ℝ) ^ (2 - m) * (4 : ℝ) ^ (m - 2))) / (4 - κ) := by ring
    _ = (4 - κ * 1) / (4 - κ) := by rw [h1, h2]
    _ = 1 := by field_simp

lemma WVar_one {κ : ℝ} (hκ0 : 0 < κ) : WVar κ 1 = 0 := by
  unfold WVar zVar
  have hz : 4 - (4 - κ) * 1 = κ := by ring
  rw [hz]
  have hpow : κ * κ ^ (mExp κ - 2) = κ ^ (mExp κ - 1) := by
    rw [mul_rpow_self hκ0]; congr 1; ring
  rw [hpow, sub_self, mul_zero]

lemma aVar_zero {κ : ℝ} : aVar κ 0 = 0 := by
  unfold aVar zVar
  simp only [mul_zero, sub_zero]
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hpow : (4 : ℝ) * (4 : ℝ) ^ (mExp κ - 1) = (4 : ℝ) ^ (mExp κ) := by
    rw [mul_rpow_self h4pos]; congr 1; ring
  rw [hpow, sub_self, mul_zero]

lemma aVar_one {κ : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) :
    aVar κ 1 = (4 / κ) ^ (κ / (4 - κ)) := by
  unfold aVar zVar
  have hz : 4 - (4 - κ) * 1 = κ := by ring
  rw [hz]
  have hne : (4 : ℝ) - κ ≠ 0 := by linarith
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hpow : κ ^ (mExp κ) = κ * κ ^ (mExp κ - 1) := by
    rw [mul_rpow_self hκ0]; congr 1; ring
  have hfactor : 4 * κ ^ (mExp κ - 1) - κ ^ (mExp κ) = (4 - κ) * κ ^ (mExp κ - 1) := by
    rw [hpow]; ring
  rw [hfactor]
  have hcancel : (4 : ℝ) ^ (1 - mExp κ) / (4 - κ) * ((4 - κ) * κ ^ (mExp κ - 1)) =
      (4 : ℝ) ^ (1 - mExp κ) * κ ^ (mExp κ - 1) := by field_simp
  rw [hcancel]
  have h1m : 1 - mExp κ = κ / (4 - κ) := (mExp_identities hκ4).2.2.1
  have hm1 : mExp κ - 1 = -(1 - mExp κ) := by ring
  rw [hm1, Real.rpow_neg hκ0.le, ← div_eq_mul_inv, ← Real.div_rpow h4pos.le hκ0.le, h1m]

lemma WVar_nonneg {κ s : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ WVar κ s := by
  unfold WVar
  have hzb := zVar_bounds hκ4 hs0 hs1
  have hzpos : 0 < zVar κ s := lt_of_lt_of_le hκ0 hzb.1
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hpow : (zVar κ s) ^ (mExp κ - 1) = zVar κ s * (zVar κ s) ^ (mExp κ - 2) := by
    rw [mul_rpow_self hzpos]; congr 1; ring
  rw [hpow]
  have hfactor : zVar κ s * (zVar κ s) ^ (mExp κ - 2) - κ * (zVar κ s) ^ (mExp κ - 2) =
      (zVar κ s - κ) * (zVar κ s) ^ (mExp κ - 2) := by ring
  rw [hfactor]
  apply mul_nonneg
  · exact div_nonneg (Real.rpow_nonneg h4pos.le _) (by linarith)
  · exact mul_nonneg (by linarith [hzb.1]) (Real.rpow_nonneg hzpos.le _)

lemma aVar_nonneg {κ s : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ aVar κ s := by
  unfold aVar
  have hzb := zVar_bounds hκ4 hs0 hs1
  have hzpos : 0 < zVar κ s := lt_of_lt_of_le hκ0 hzb.1
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hpow : (zVar κ s) ^ (mExp κ) = zVar κ s * (zVar κ s) ^ (mExp κ - 1) := by
    rw [mul_rpow_self hzpos]; congr 1; ring
  rw [hpow]
  have hfactor : 4 * (zVar κ s) ^ (mExp κ - 1) - zVar κ s * (zVar κ s) ^ (mExp κ - 1) =
      (4 - zVar κ s) * (zVar κ s) ^ (mExp κ - 1) := by ring
  rw [hfactor]
  apply mul_nonneg
  · exact div_nonneg (Real.rpow_nonneg h4pos.le _) (by linarith)
  · exact mul_nonneg (by linarith [hzb.2]) (Real.rpow_nonneg hzpos.le _)

lemma gVar_nonneg {κ s : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ gVar κ s := by
  unfold gVar
  exact mul_nonneg (div_nonneg (by linarith) (zVar_pos hκ0 hκ4 hs0 hs1).le)
    (aVar_nonneg hκ0 hκ4 hs0 hs1)

lemma gVar_zero {κ : ℝ} : gVar κ 0 = 0 := by
  unfold gVar
  rw [aVar_zero, mul_zero]

/-! ### Exact derivatives of `WVar`, `aVar`, `gVar` -/

lemma hasDerivAt_zVar (κ s : ℝ) : HasDerivAt (zVar κ) (-(4 - κ)) s := by
  have h1 : HasDerivAt (fun t : ℝ => (4 : ℝ) - (4 - κ) * t) (0 - (4 - κ) * 1) s :=
    (hasDerivAt_const s (4 : ℝ)).sub ((hasDerivAt_id s).const_mul (4 - κ))
  refine h1.congr_deriv (by ring)

lemma hasDerivAt_zVar_rpow {κ s p : ℝ} (hz : zVar κ s ≠ 0) :
    HasDerivAt (fun t : ℝ => (zVar κ t) ^ p) (-(4 - κ) * (p * (zVar κ s) ^ (p - 1))) s := by
  exact (HasDerivAt.rpow_const (p := p) (hasDerivAt_zVar κ s) (Or.inl hz)).congr_deriv (by ring)

lemma hasDerivAt_WVar {κ s : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasDerivAt (WVar κ) (-(4 * κ / (zVar κ s) ^ 2) * aVar κ s) s := by
  have hzpos := zVar_pos hκ0 hκ4 hs0 hs1
  have hzne : zVar κ s ≠ 0 := hzpos.ne'
  have hne : (4 : ℝ) - κ ≠ 0 := by linarith
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hm := mExp_identities hκ4
  have hd1 := hasDerivAt_zVar_rpow (p := mExp κ - 1) hzne
  have hd2 := (hasDerivAt_zVar_rpow (p := mExp κ - 2) hzne).const_mul κ
  have hd : HasDerivAt (WVar κ)
      (((4 : ℝ) ^ (2 - mExp κ) / (4 - κ)) *
        (-(4 - κ) * ((mExp κ - 1) * (zVar κ s) ^ (mExp κ - 1 - 1)) -
          κ * (-(4 - κ) * ((mExp κ - 2) * (zVar κ s) ^ (mExp κ - 2 - 1))))) s :=
    (hd1.sub hd2).const_mul ((4 : ℝ) ^ (2 - mExp κ) / (4 - κ))
  refine hd.congr_deriv ?_
  unfold aVar
  have h4split : (4 : ℝ) ^ (2 - mExp κ) = 4 * (4 : ℝ) ^ (1 - mExp κ) := by
    rw [mul_rpow_self h4pos]; congr 1; ring
  have hz_m2 : (zVar κ s) ^ (mExp κ - 1 - 1) = (zVar κ s) ^ (mExp κ) / (zVar κ s) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hzne)]
    have hsq : (zVar κ s) ^ 2 = (zVar κ s) ^ (2 : ℝ) := (Real.rpow_two _).symm
    rw [hsq, ← Real.rpow_add hzpos]; congr 1; ring
  have hz_m3 : (zVar κ s) ^ (mExp κ - 2 - 1) = (zVar κ s) ^ (mExp κ - 1) / (zVar κ s) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hzne)]
    have hsq : (zVar κ s) ^ 2 = (zVar κ s) ^ (2 : ℝ) := (Real.rpow_two _).symm
    rw [hsq, ← Real.rpow_add hzpos]; congr 1; ring
  rw [h4split, hz_m2, hz_m3]
  set p1 := (zVar κ s) ^ (mExp κ - 1)
  set p0 := (zVar κ s) ^ (mExp κ)
  rw [hm.1, hm.2.1]
  field_simp [hne, hzne]
  ring

lemma hasDerivAt_aVar {κ s : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasDerivAt (aVar κ) (WVar κ s + gVar κ s) s := by
  have hzpos := zVar_pos hκ0 hκ4 hs0 hs1
  have hzne : zVar κ s ≠ 0 := hzpos.ne'
  have hne : (4 : ℝ) - κ ≠ 0 := by linarith
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have hm := mExp_identities hκ4
  have hd1 := (hasDerivAt_zVar_rpow (p := mExp κ - 1) hzne).const_mul 4
  have hd2 := hasDerivAt_zVar_rpow (p := mExp κ) hzne
  have hd : HasDerivAt (aVar κ)
      (((4 : ℝ) ^ (1 - mExp κ) / (4 - κ)) *
        (4 * (-(4 - κ) * ((mExp κ - 1) * (zVar κ s) ^ (mExp κ - 1 - 1))) -
          -(4 - κ) * (mExp κ * (zVar κ s) ^ (mExp κ - 1)))) s :=
    (hd1.sub hd2).const_mul ((4 : ℝ) ^ (1 - mExp κ) / (4 - κ))
  refine hd.congr_deriv ?_
  unfold WVar gVar aVar
  have h4split : (4 : ℝ) ^ (2 - mExp κ) = 4 * (4 : ℝ) ^ (1 - mExp κ) := by
    rw [mul_rpow_self h4pos]; congr 1; ring
  have hz_m2 : (zVar κ s) ^ (mExp κ - 1 - 1) = (zVar κ s) ^ (mExp κ - 2) := by congr 1; ring
  have hz_m1_div : (zVar κ s) ^ (mExp κ - 1) / zVar κ s = (zVar κ s) ^ (mExp κ - 2) := by
    rw [div_eq_iff hzne, mul_comm, mul_rpow_self hzpos]; congr 1; ring
  have hz_m_div : (zVar κ s) ^ (mExp κ) / zVar κ s = (zVar κ s) ^ (mExp κ - 1) := by
    rw [div_eq_iff hzne, mul_comm, mul_rpow_self hzpos]; congr 1; ring
  rw [h4split, hz_m2]
  have hterm : (2 * κ / zVar κ s) *
      ((4 : ℝ) ^ (1 - mExp κ) / (4 - κ) * (4 * (zVar κ s) ^ (mExp κ - 1) - (zVar κ s) ^ (mExp κ))) =
      (4 : ℝ) ^ (1 - mExp κ) / (4 - κ) *
        (2 * κ * (4 * ((zVar κ s) ^ (mExp κ - 1) / zVar κ s) - (zVar κ s) ^ (mExp κ) / zVar κ s)) := by
    ring
  rw [hterm, hz_m1_div, hz_m_div]
  set p1 := (zVar κ s) ^ (mExp κ - 1)
  set p2 := (zVar κ s) ^ (mExp κ - 2)
  have hm_eq : mExp κ = (4 - 2 * κ) / (4 - κ) := rfl
  rw [hm.1, hm_eq]
  field_simp [hne]
  ring

lemma hasDerivAt_gVar {κ s : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasDerivAt (gVar κ) ((2 * κ / zVar κ s) * WVar κ s + ((4 + κ) / zVar κ s) * gVar κ s) s := by
  have hzpos := zVar_pos hκ0 hκ4 hs0 hs1
  have hzne : zVar κ s ≠ 0 := hzpos.ne'
  have hinv : HasDerivAt (fun t : ℝ => 2 * κ / zVar κ t)
      ((0 * zVar κ s - 2 * κ * (-(4 - κ))) / (zVar κ s) ^ 2) s :=
    (hasDerivAt_const s (2 * κ)).div (hasDerivAt_zVar κ s) hzne
  have hd : HasDerivAt (gVar κ) _ s := hinv.mul (hasDerivAt_aVar hκ0 hκ4 hs0 hs1)
  refine hd.congr_deriv ?_
  unfold gVar
  field_simp [hzne]
  ring

/-! ### Monotonicity of `aVar`, `gVar`, `aVar'`, `gVar'`, and `-WVar'` on `[0, 1]` -/

lemma aVar_mono {κ : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) :
    MonotoneOn (aVar κ) (Set.Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro s hs
    exact (hasDerivAt_aVar hκ0 hκ4 hs.1 hs.2).continuousAt.continuousWithinAt
  · intro s hs
    exact (hasDerivAt_aVar hκ0 hκ4 (interior_subset hs).1 (interior_subset hs).2).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs' := interior_subset hs
    rw [(hasDerivAt_aVar hκ0 hκ4 hs'.1 hs'.2).deriv]
    exact add_nonneg (WVar_nonneg hκ0 hκ4 hs'.1 hs'.2) (gVar_nonneg hκ0 hκ4 hs'.1 hs'.2)

lemma gVar_mono {κ : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) :
    MonotoneOn (gVar κ) (Set.Icc 0 1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro s hs
    exact (hasDerivAt_gVar hκ0 hκ4 hs.1 hs.2).continuousAt.continuousWithinAt
  · intro s hs
    exact (hasDerivAt_gVar hκ0 hκ4 (interior_subset hs).1 (interior_subset hs).2).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs' := interior_subset hs
    rw [(hasDerivAt_gVar hκ0 hκ4 hs'.1 hs'.2).deriv]
    have hzpos := zVar_pos hκ0 hκ4 hs'.1 hs'.2
    exact add_nonneg
      (mul_nonneg (div_nonneg (by linarith) hzpos.le) (WVar_nonneg hκ0 hκ4 hs'.1 hs'.2))
      (mul_nonneg (div_nonneg (by linarith) hzpos.le) (gVar_nonneg hκ0 hκ4 hs'.1 hs'.2))

lemma WVar_antitone {κ : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) :
    AntitoneOn (WVar κ) (Set.Icc 0 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
  · intro s hs
    exact (hasDerivAt_WVar hκ0 hκ4 hs.1 hs.2).continuousAt.continuousWithinAt
  · intro s hs
    exact (hasDerivAt_WVar hκ0 hκ4 (interior_subset hs).1 (interior_subset hs).2).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs' := interior_subset hs
    rw [(hasDerivAt_WVar hκ0 hκ4 hs'.1 hs'.2).deriv]
    have hnonneg : 0 ≤ (4 * κ / (zVar κ s) ^ 2) * aVar κ s :=
      mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (aVar_nonneg hκ0 hκ4 hs'.1 hs'.2)
    linarith

/-- `-WVar'(s) = 4 κ a(s) / z(s)²` is monotone increasing on `[0, 1]`. -/
lemma neg_WVar_deriv_mono {κ s₁ s₂ : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4)
    (hs1 : s₁ ∈ Set.Icc (0 : ℝ) 1) (hs2 : s₂ ∈ Set.Icc (0 : ℝ) 1) (hle : s₁ ≤ s₂) :
    (4 * κ / (zVar κ s₁) ^ 2) * aVar κ s₁ ≤ (4 * κ / (zVar κ s₂) ^ 2) * aVar κ s₂ := by
  have hz1 := zVar_pos hκ0 hκ4 hs1.1 hs1.2
  have hz2 := zVar_pos hκ0 hκ4 hs2.1 hs2.2
  have hzle : zVar κ s₂ ≤ zVar κ s₁ := by unfold zVar; nlinarith
  have hsq : (zVar κ s₂) ^ 2 ≤ (zVar κ s₁) ^ 2 := sq_le_sq' (by linarith) hzle
  have hdiv : 4 * κ / (zVar κ s₁) ^ 2 ≤ 4 * κ / (zVar κ s₂) ^ 2 :=
    div_le_div_of_nonneg_left (by linarith) (pow_pos hz2 2) hsq
  have ha : aVar κ s₁ ≤ aVar κ s₂ := aVar_mono hκ0 hκ4 hs1 hs2 hle
  exact mul_le_mul hdiv ha (aVar_nonneg hκ0 hκ4 hs1.1 hs1.2)
    (div_nonneg (by linarith) (sq_nonneg _))

/-- `aVar'(s) = W(s) + g(s)` is monotone increasing on `[0, 1]`. -/
lemma aVar_deriv_mono {κ : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) :
    MonotoneOn (fun s => WVar κ s + gVar κ s) (Set.Icc 0 1) := by
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => WVar κ t + gVar κ t)
        (-(4 * κ / (zVar κ s) ^ 2) * aVar κ s +
          ((2 * κ / zVar κ s) * WVar κ s + ((4 + κ) / zVar κ s) * gVar κ s)) s := fun s hs =>
    (hasDerivAt_WVar hκ0 hκ4 hs.1 hs.2).add (hasDerivAt_gVar hκ0 hκ4 hs.1 hs.2)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro s hs; exact (hderiv s hs).continuousAt.continuousWithinAt
  · intro s hs; exact (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs' := interior_subset hs
    rw [(hderiv s hs').deriv]
    have hzpos := zVar_pos hκ0 hκ4 hs'.1 hs'.2
    have hzne : zVar κ s ≠ 0 := hzpos.ne'
    have hrew : -(4 * κ / (zVar κ s) ^ 2) * aVar κ s +
        ((2 * κ / zVar κ s) * WVar κ s + ((4 + κ) / zVar κ s) * gVar κ s) =
        (2 * κ / zVar κ s) * WVar κ s + (2 * κ * (2 + κ) / (zVar κ s) ^ 2) * aVar κ s := by
      unfold gVar; field_simp [hzne]; ring
    rw [hrew]
    exact add_nonneg
      (mul_nonneg (div_nonneg (by linarith) hzpos.le) (WVar_nonneg hκ0 hκ4 hs'.1 hs'.2))
      (mul_nonneg (div_nonneg (by nlinarith) (sq_nonneg _)) (aVar_nonneg hκ0 hκ4 hs'.1 hs'.2))

/-- `gVar'(s) = (2 κ / z) W + ((4 + κ) / z) g` is monotone increasing on `[0, 1]`. -/
lemma gVar_deriv_mono {κ : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4) :
    MonotoneOn (fun s => (2 * κ / zVar κ s) * WVar κ s + ((4 + κ) / zVar κ s) * gVar κ s)
      (Set.Icc 0 1) := by
  have hd_g' : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (2 * κ / zVar κ t) * WVar κ t + ((4 + κ) / zVar κ t) * gVar κ t)
        (((2 * κ * (4 - κ)) / (zVar κ s) ^ 2) * WVar κ s +
         (2 * κ / zVar κ s) * (-(4 * κ / (zVar κ s) ^ 2) * aVar κ s) +
         (((4 + κ) * (4 - κ)) / (zVar κ s) ^ 2) * gVar κ s +
         ((4 + κ) / zVar κ s) * ((2 * κ / zVar κ s) * WVar κ s + ((4 + κ) / zVar κ s) * gVar κ s)) s := by
    intro s hs
    have hzpos := zVar_pos hκ0 hκ4 hs.1 hs.2
    have hzne : zVar κ s ≠ 0 := hzpos.ne'
    have h1 : HasDerivAt (fun t : ℝ => 2 * κ / zVar κ t) ((2 * κ * (4 - κ)) / (zVar κ s) ^ 2) s := by
      have h := (hasDerivAt_const s (2 * κ)).div (hasDerivAt_zVar κ s) hzne
      refine h.congr_deriv ?_; ring
    have h2 : HasDerivAt (fun t : ℝ => (4 + κ) / zVar κ t) (((4 + κ) * (4 - κ)) / (zVar κ s) ^ 2) s := by
      have h := (hasDerivAt_const s (4 + κ)).div (hasDerivAt_zVar κ s) hzne
      refine h.congr_deriv ?_; ring
    have ha := h1.mul (hasDerivAt_WVar hκ0 hκ4 hs.1 hs.2)
    have hb := h2.mul (hasDerivAt_gVar hκ0 hκ4 hs.1 hs.2)
    refine (ha.add hb).congr_deriv ?_; ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
  · intro s hs
    exact (hd_g' s hs).continuousAt.continuousWithinAt
  · intro s hs
    exact (hd_g' s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs
    have hs' := interior_subset hs
    rw [(hd_g' s hs').deriv]
    have hzpos := zVar_pos hκ0 hκ4 hs'.1 hs'.2
    have hzne : zVar κ s ≠ 0 := hzpos.ne'
    have hrew :
        (2 * κ * (4 - κ)) / (zVar κ s) ^ 2 * WVar κ s +
        (2 * κ / zVar κ s) * (-(4 * κ / (zVar κ s) ^ 2) * aVar κ s) +
        ((4 + κ) * (4 - κ)) / (zVar κ s) ^ 2 * gVar κ s +
        ((4 + κ) / zVar κ s) * ((2 * κ / zVar κ s) * WVar κ s + ((4 + κ) / zVar κ s) * gVar κ s) =
        (16 * κ / (zVar κ s) ^ 2) * WVar κ s +
        ((4 * κ * (16 + 2 * κ)) / (zVar κ s) ^ 3) * aVar κ s := by
      unfold gVar; field_simp [hzne]; ring
    rw [hrew]
    exact add_nonneg
      (mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (WVar_nonneg hκ0 hκ4 hs'.1 hs'.2))
      (mul_nonneg (div_nonneg (by nlinarith) (pow_nonneg hzpos.le 3)) (aVar_nonneg hκ0 hκ4 hs'.1 hs'.2))

/-! ### Mean-Value step bounds on `[k/N, (k+1)/N]` -/

lemma WVar_sub_ge {κ s₁ s₂ : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4)
    (hs1 : 0 ≤ s₁) (hle : s₁ < s₂) (hs2 : s₂ ≤ 1) :
    (s₂ - s₁) * ((4 * κ / (zVar κ s₁) ^ 2) * aVar κ s₁) ≤ WVar κ s₁ - WVar κ s₂ := by
  have hcont : ContinuousOn (WVar κ) (Set.Icc s₁ s₂) := fun t ht =>
    (hasDerivAt_WVar hκ0 hκ4 (le_trans hs1 ht.1) (le_trans ht.2 hs2)).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo s₁ s₂, HasDerivAt (WVar κ) (-(4 * κ / (zVar κ t) ^ 2) * aVar κ t) t :=
    fun t ht => hasDerivAt_WVar hκ0 hκ4 (le_trans hs1 ht.1.le) (le_trans ht.2.le hs2)
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (WVar κ) _ hle hcont hdiff
  have hslope : WVar κ s₁ - WVar κ s₂ = (s₂ - s₁) * ((4 * κ / (zVar κ ξ) ^ 2) * aVar κ ξ) := by
    have hne : s₂ - s₁ ≠ 0 := by linarith
    have h1 := (eq_div_iff hne).mp heq
    linarith
  rw [hslope]
  have hmono := neg_WVar_deriv_mono hκ0 hκ4 ⟨hs1, le_trans hle.le hs2⟩
    ⟨le_trans hs1 hξ.1.le, le_trans hξ.2.le hs2⟩ hξ.1.le
  exact mul_le_mul_of_nonneg_left hmono (by linarith)

lemma aVar_sub_le {κ s₁ s₂ : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4)
    (hs1 : 0 ≤ s₁) (hle : s₁ < s₂) (hs2 : s₂ ≤ 1) :
    aVar κ s₂ - aVar κ s₁ ≤ (s₂ - s₁) * (WVar κ s₂ + gVar κ s₂) := by
  have hcont : ContinuousOn (aVar κ) (Set.Icc s₁ s₂) := fun t ht =>
    (hasDerivAt_aVar hκ0 hκ4 (le_trans hs1 ht.1) (le_trans ht.2 hs2)).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo s₁ s₂, HasDerivAt (aVar κ) (WVar κ t + gVar κ t) t :=
    fun t ht => hasDerivAt_aVar hκ0 hκ4 (le_trans hs1 ht.1.le) (le_trans ht.2.le hs2)
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (aVar κ) _ hle hcont hdiff
  have hslope : aVar κ s₂ - aVar κ s₁ = (s₂ - s₁) * (WVar κ ξ + gVar κ ξ) := by
    have hne : s₂ - s₁ ≠ 0 := by linarith
    have h1 := (eq_div_iff hne).mp heq
    linarith
  rw [hslope]
  have hmono := aVar_deriv_mono hκ0 hκ4 ⟨le_trans hs1 hξ.1.le, le_trans hξ.2.le hs2⟩
    ⟨le_trans hs1 hle.le, hs2⟩ hξ.2.le
  exact mul_le_mul_of_nonneg_left hmono (by linarith)

lemma gVar_sub_le {κ s₁ s₂ : ℝ} (hκ0 : 0 < κ) (hκ4 : κ < 4)
    (hs1 : 0 ≤ s₁) (hle : s₁ < s₂) (hs2 : s₂ ≤ 1) :
    gVar κ s₂ - gVar κ s₁ ≤
      (s₂ - s₁) * ((2 * κ / zVar κ s₂) * WVar κ s₂ + ((4 + κ) / zVar κ s₂) * gVar κ s₂) := by
  have hcont : ContinuousOn (gVar κ) (Set.Icc s₁ s₂) := fun t ht =>
    (hasDerivAt_gVar hκ0 hκ4 (le_trans hs1 ht.1) (le_trans ht.2 hs2)).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo s₁ s₂,
      HasDerivAt (gVar κ) ((2 * κ / zVar κ t) * WVar κ t + ((4 + κ) / zVar κ t) * gVar κ t) t :=
    fun t ht => hasDerivAt_gVar hκ0 hκ4 (le_trans hs1 ht.1.le) (le_trans ht.2.le hs2)
  obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (gVar κ) _ hle hcont hdiff
  have hslope : gVar κ s₂ - gVar κ s₁ =
      (s₂ - s₁) * ((2 * κ / zVar κ ξ) * WVar κ ξ + ((4 + κ) / zVar κ ξ) * gVar κ ξ) := by
    have hne : s₂ - s₁ ≠ 0 := by linarith
    have h1 := (eq_div_iff hne).mp heq
    linarith
  rw [hslope]
  have hmono := gVar_deriv_mono hκ0 hκ4 ⟨le_trans hs1 hξ.1.le, le_trans hξ.2.le hs2⟩
    ⟨le_trans hs1 hle.le, hs2⟩ hξ.2.le
  exact mul_le_mul_of_nonneg_left hmono (by linarith)

/-! ### The Unified 4-Line Discrete Induction Theorem -/

lemma WDisc_antitone_step {κ : ℝ} {N k : ℕ} (hκ0 : 0 < κ) (hκ4 : κ < 4) (hN : 0 < N) (hk : k < N) :
    WDisc κ N (k + 1) ≤ WDisc κ N k := by
  unfold WDisc
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs1 : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k) hNpos.le, (div_le_one hNpos).mpr (by exact_mod_cast hk.le)⟩
  have hs2 : ((k + 1 : ℕ) : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le, (div_le_one hNpos).mpr (by exact_mod_cast hk)⟩
  have hle : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNpos.le
  exact WVar_antitone hκ0 hκ4 hs1 hs2 hle

lemma WDisc_nonneg {κ : ℝ} {N k : ℕ} (hκ0 : 0 < κ) (hκ4 : κ < 4) (hN : 0 < N) (hk : k ≤ N) :
    0 ≤ WDisc κ N k := by
  unfold WDisc
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  exact WVar_nonneg hκ0 hκ4 (div_nonneg (Nat.cast_nonneg k) hNpos.le)
    ((div_le_one hNpos).mpr (by exact_mod_cast hk))

lemma WDisc_le_one {κ : ℝ} {N k : ℕ} (hκ0 : 0 < κ) (hκ4 : κ < 4) (hN : 0 < N) (hk : k ≤ N) :
    WDisc κ N k ≤ 1 := by
  unfold WDisc
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k) hNpos.le, (div_le_one hNpos).mpr (by exact_mod_cast hk)⟩
  rw [← WVar_zero hκ4]
  exact WVar_antitone hκ0 hκ4 ⟨le_rfl, zero_le_one⟩ hs hs.1

lemma recA_nonneg {κ : ℝ} {N : ℕ} (hκ0 : 0 < κ) (hκ4 : κ < 4) (hN : 0 < N) :
    ∀ k ≤ N, 0 ≤ recA κ N k
  | 0, _ => by simp [recA]
  | k + 1, hk => by
    unfold recA
    have hprev := recA_nonneg hκ0 hκ4 hN k (Nat.le_of_succ_le hk)
    have hW := WDisc_nonneg hκ0 hκ4 hN hk
    have hsq : 0 ≤ Real.sqrt (κ * (WDisc κ N k - WDisc κ N (k + 1)) * recA κ N k) :=
      Real.sqrt_nonneg _
    linarith

/-- Unified master lower bound on the discrete recurrence `recA κ N k` for ALL `κ ∈ (0, 2)`
    and ANY offset `c ≥ 2 + 8 / κ` with `c < N`:
      `recA κ N k ≥ (N - c) * aVar κ (k / N)` for all `0 ≤ k ≤ N`. -/
theorem recA_ge_scaled_aVar {κ c : ℝ} {N : ℕ}
    (hκ0 : 0 < κ) (hκ2 : κ < 2) (hc : 2 + 8 / κ ≤ c) (hcN : c < (N : ℝ)) :
    ∀ k ≤ N, ((N : ℝ) - c) * aVar κ ((k : ℝ) / (N : ℝ)) ≤ recA κ N k := by
  have hκ4 : κ < 4 := by linarith
  have hc2 : 2 ≤ c := by
    have : 0 < 8 / κ := div_pos (by norm_num) hκ0
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hNc_pos : 0 < (N : ℝ) - c := by linarith
  intro k
  induction k with
  | zero =>
    intro _
    simp [recA, aVar_zero]
  | succ k ih =>
    intro hk
    have hk_le : k ≤ N := Nat.le_of_succ_le hk
    have hprev := ih hk_le
    set s₁ : ℝ := (k : ℝ) / (N : ℝ)
    set s₂ : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    have hs1_0 : 0 ≤ s₁ := div_nonneg (Nat.cast_nonneg k) hNpos.le
    have hs2_1 : s₂ ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hk)
    have hstep : s₂ - s₁ = 1 / (N : ℝ) := by
      simp only [s₁, s₂, Nat.cast_add, Nat.cast_one]
      field_simp [hNpos.ne']; ring
    have hs_lt : s₁ < s₂ := by linarith [div_pos one_pos hNpos]
    have hs2_0 : 0 ≤ s₂ := le_trans hs1_0 hs_lt.le
    have hs1_1 : s₁ ≤ 1 := le_trans hs_lt.le hs2_1
    have hdW : (1 / (N : ℝ)) * ((4 * κ / (zVar κ s₁) ^ 2) * aVar κ s₁) ≤ WVar κ s₁ - WVar κ s₂ := by
      rw [← hstep]; exact WVar_sub_ge hκ0 hκ4 hs1_0 hs_lt hs2_1
    have ha1_nn : 0 ≤ aVar κ s₁ := aVar_nonneg hκ0 hκ4 hs1_0 hs1_1
    have hB_nn : 0 ≤ ((N : ℝ) - c) * aVar κ s₁ := mul_nonneg hNc_pos.le ha1_nn
    have hW_diff_nn : 0 ≤ WVar κ s₁ - WVar κ s₂ :=
      sub_nonneg.mpr (WVar_antitone hκ0 hκ4 ⟨hs1_0, hs1_1⟩ ⟨hs2_0, hs2_1⟩ hs_lt.le)
    have hsqrt_lb : Real.sqrt (((N : ℝ) - c) / (N : ℝ)) * gVar κ s₁ ≤
        Real.sqrt (κ * (WVar κ s₁ - WVar κ s₂) * recA κ N k) := by
      have hlhs_nn : 0 ≤ Real.sqrt (((N : ℝ) - c) / (N : ℝ)) * gVar κ s₁ :=
        mul_nonneg (Real.sqrt_nonneg _) (gVar_nonneg hκ0 hκ4 hs1_0 hs1_1)
      rw [← Real.sqrt_sq hlhs_nn]
      apply Real.sqrt_le_sqrt
      rw [mul_pow, Real.sq_sqrt (div_nonneg hNc_pos.le hNpos.le)]
      have hsq_eq : (((N : ℝ) - c) / (N : ℝ)) * (gVar κ s₁) ^ 2 =
          κ * ((1 / (N : ℝ)) * ((4 * κ / (zVar κ s₁) ^ 2) * aVar κ s₁)) * (((N : ℝ) - c) * aVar κ s₁) := by
        unfold gVar; field_simp [hNpos.ne', (zVar_pos hκ0 hκ4 hs1_0 hs1_1).ne']; ring
      rw [hsq_eq]
      calc
        κ * ((1 / (N : ℝ)) * ((4 * κ / (zVar κ s₁) ^ 2) * aVar κ s₁)) * (((N : ℝ) - c) * aVar κ s₁)
            ≤ κ * (WVar κ s₁ - WVar κ s₂) * (((N : ℝ) - c) * aVar κ s₁) := by
              apply mul_le_mul_of_nonneg_right _ hB_nn
              exact mul_le_mul_of_nonneg_left hdW hκ0.le
        _ ≤ κ * (WVar κ s₁ - WVar κ s₂) * recA κ N k :=
              mul_le_mul_of_nonneg_left hprev (mul_nonneg hκ0.le hW_diff_nn)
    have ha_diff : aVar κ s₂ - aVar κ s₁ ≤ (1 / (N : ℝ)) * (WVar κ s₂ + gVar κ s₂) := by
      rw [← hstep]; exact aVar_sub_le hκ0 hκ4 hs1_0 hs_lt hs2_1
    have hg_diff : gVar κ s₂ - gVar κ s₁ ≤
        (1 / (N : ℝ)) * ((2 * κ / zVar κ s₂) * WVar κ s₂ + ((4 + κ) / zVar κ s₂) * gVar κ s₂) := by
      rw [← hstep]; exact gVar_sub_le hκ0 hκ4 hs1_0 hs_lt hs2_1
    have hz2_ge : κ ≤ zVar κ s₂ := (zVar_bounds hκ4 hs2_0 hs2_1).1
    have hcoef1 : 2 * κ / zVar κ s₂ ≤ 2 := by
      rw [div_le_iff₀ (zVar_pos hκ0 hκ4 hs2_0 hs2_1)]; linarith
    have hcoef2 : (4 + κ) / zVar κ s₂ ≤ (4 + κ) / κ :=
      div_le_div_of_nonneg_left (by linarith) hκ0 hz2_ge
    have hg_step : (1 - (4 + κ) / (κ * (N : ℝ))) * gVar κ s₂ ≤
        gVar κ s₁ + (2 / (N : ℝ)) * WVar κ s₂ := by
      have hW2_nn := WVar_nonneg hκ0 hκ4 hs2_0 hs2_1
      have hg2_nn := gVar_nonneg hκ0 hκ4 hs2_0 hs2_1
      have h1 : (2 * κ / zVar κ s₂) * WVar κ s₂ ≤ 2 * WVar κ s₂ :=
        mul_le_mul_of_nonneg_right hcoef1 hW2_nn
      have h2 : ((4 + κ) / zVar κ s₂) * gVar κ s₂ ≤ ((4 + κ) / κ) * gVar κ s₂ :=
        mul_le_mul_of_nonneg_right hcoef2 hg2_nn
      have h3 : gVar κ s₂ - gVar κ s₁ ≤ (1 / (N : ℝ)) * (2 * WVar κ s₂ + ((4 + κ) / κ) * gVar κ s₂) :=
        le_trans hg_diff (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (div_nonneg zero_le_one hNpos.le))
      have h4 : (1 / (N : ℝ)) * (2 * WVar κ s₂ + ((4 + κ) / κ) * gVar κ s₂) =
          (2 / (N : ℝ)) * WVar κ s₂ + ((4 + κ) / (κ * (N : ℝ))) * gVar κ s₂ := by
        field_simp [hNpos.ne', hκ0.ne']
      linarith
    set r : ℝ := Real.sqrt (((N : ℝ) - c) / (N : ℝ))
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hr_le1 : r ≤ 1 := by
      rw [Real.sqrt_le_one]
      exact (div_le_one hNpos).mpr (by linarith)
    have hfactor_nonneg : 0 ≤ 1 - (4 + κ) / (κ * (N : ℝ)) := by
      have hlt : (4 + κ) / κ < (N : ℝ) := by
        have h1 : 2 * ((4 + κ) / κ) = 2 + 8 / κ := by field_simp [hκ0.ne']; ring
        have hpos : 0 < (4 + κ) / κ := div_pos (by linarith) hκ0
        linarith
      rw [sub_nonneg, div_le_one (mul_pos hκ0 hNpos)]
      have := (div_lt_iff₀ hκ0).mp hlt
      linarith
    have hfactor_ge_r : r ≤ 1 - (4 + κ) / (κ * (N : ℝ)) := by
      rw [Real.sqrt_le_left hfactor_nonneg]
      have hsq_id : (1 - (4 + κ) / (κ * (N : ℝ))) ^ 2 - (((N : ℝ) - c) / (N : ℝ)) =
          (c - (2 + 8 / κ)) / (N : ℝ) + ((4 + κ) / (κ * (N : ℝ))) ^ 2 := by
        field_simp [hNpos.ne', hκ0.ne']; ring
      have hnonneg : 0 ≤ (c - (2 + 8 / κ)) / (N : ℝ) + ((4 + κ) / (κ * (N : ℝ))) ^ 2 :=
        add_nonneg (div_nonneg (by linarith) hNpos.le) (sq_nonneg _)
      linarith
    have hr_sq : r * r = ((N : ℝ) - c) / (N : ℝ) := Real.mul_self_sqrt (div_nonneg hNc_pos.le hNpos.le)
    have hcore : (((N : ℝ) - c) / (N : ℝ)) * gVar κ s₂ ≤
        r * gVar κ s₁ + (2 / (N : ℝ)) * WVar κ s₂ := by
      have hW2_nn := WVar_nonneg hκ0 hκ4 hs2_0 hs2_1
      have hg2_nn := gVar_nonneg hκ0 hκ4 hs2_0 hs2_1
      calc
        (((N : ℝ) - c) / (N : ℝ)) * gVar κ s₂
            = r * (r * gVar κ s₂) := by rw [← mul_assoc, hr_sq]
        _ ≤ r * ((1 - (4 + κ) / (κ * (N : ℝ))) * gVar κ s₂) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfactor_ge_r hg2_nn) hr_nn
        _ ≤ r * (gVar κ s₁ + (2 / (N : ℝ)) * WVar κ s₂) :=
            mul_le_mul_of_nonneg_left hg_step hr_nn
        _ = r * gVar κ s₁ + r * ((2 / (N : ℝ)) * WVar κ s₂) := mul_add _ _ _
        _ ≤ r * gVar κ s₁ + 1 * ((2 / (N : ℝ)) * WVar κ s₂) := by gcongr
        _ = r * gVar κ s₁ + (2 / (N : ℝ)) * WVar κ s₂ := by ring
    have hstep_comb : ((N : ℝ) - c) * (aVar κ s₂ - aVar κ s₁) ≤
        WVar κ s₂ + r * gVar κ s₁ := by
      have hW2_nn := WVar_nonneg hκ0 hκ4 hs2_0 hs2_1
      have h1 : ((N : ℝ) - c) * (aVar κ s₂ - aVar κ s₁) ≤
          (((N : ℝ) - c) / (N : ℝ)) * WVar κ s₂ + (((N : ℝ) - c) / (N : ℝ)) * gVar κ s₂ := by
        have hrew : ((N : ℝ) - c) * ((1 / (N : ℝ)) * (WVar κ s₂ + gVar κ s₂)) =
            (((N : ℝ) - c) / (N : ℝ)) * WVar κ s₂ + (((N : ℝ) - c) / (N : ℝ)) * gVar κ s₂ := by ring
        rw [← hrew]
        exact mul_le_mul_of_nonneg_left ha_diff hNc_pos.le
      have hW_coef : (((N : ℝ) - c) / (N : ℝ)) + 2 / (N : ℝ) ≤ 1 := by
        have : (((N : ℝ) - c) / (N : ℝ)) + 2 / (N : ℝ) = 1 - (c - 2) / (N : ℝ) := by
          field_simp [hNpos.ne']; ring
        rw [this]
        have : 0 ≤ (c - 2) / (N : ℝ) := div_nonneg (by linarith) hNpos.le
        linarith
      calc
        ((N : ℝ) - c) * (aVar κ s₂ - aVar κ s₁)
            ≤ (((N : ℝ) - c) / (N : ℝ)) * WVar κ s₂ + (r * gVar κ s₁ + (2 / (N : ℝ)) * WVar κ s₂) := by
              linarith
        _ = ((((N : ℝ) - c) / (N : ℝ)) + 2 / (N : ℝ)) * WVar κ s₂ + r * gVar κ s₁ := by ring
        _ ≤ 1 * WVar κ s₂ + r * gVar κ s₁ := by gcongr
        _ = WVar κ s₂ + r * gVar κ s₁ := by ring
    change ((N : ℝ) - c) * aVar κ s₂ ≤ recA κ N k + WVar κ s₂ +
        Real.sqrt (κ * (WVar κ s₁ - WVar κ s₂) * recA κ N k)
    linarith

/-- Corollary at `k = N`: exact variational constant `(4 / κ)^(κ / (4 - κ)) * (N - c)`. -/
theorem recA_final_ge {κ c : ℝ} {N : ℕ}
    (hκ0 : 0 < κ) (hκ2 : κ < 2) (hc : 2 + 8 / κ ≤ c) (hcN : c < (N : ℝ)) :
    ((N : ℝ) - c) * (4 / κ) ^ (κ / (4 - κ)) ≤ recA κ N N := by
  have hNpos : (0 : ℝ) < N := by
    have : 0 < 8 / κ := div_pos (by norm_num) hκ0
    linarith
  have h := recA_ge_scaled_aVar hκ0 hκ2 hc hcN N le_rfl
  rw [div_self hNpos.ne', aVar_one hκ0 (by linarith)] at h
  exact h

/-! ### Exact rational lower bounds on the three flagship algebraic constants -/

lemma const_A1_gt : (3174 : ℝ) / 1000 < 2 * (4 : ℝ) ^ ((1 : ℝ) / 3) := by
  have h1 : ((1587 : ℝ) / 1000) ^ (3 : ℝ) < (4 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have hpow : ((1587 : ℝ) / 1000) ^ (3 : ℝ) = ((1587 : ℝ) / 1000) ^ (3 : ℕ) :=
      Real.rpow_natCast _ 3
    rw [hpow]; norm_num
  have h2 : (1587 : ℝ) / 1000 < (4 : ℝ) ^ ((1 : ℝ) / 3) := by
    have hr := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 3)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1587 / 1000)] at hr
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)] at hr
    norm_num at hr
    exact hr
  linarith

lemma const_A2_gt : (3602 : ℝ) / 1000 < 2 * ((8 : ℝ) / 3) ^ ((3 : ℝ) / 5) := by
  have h1 : ((1801 : ℝ) / 1000) ^ (5 : ℝ) < ((8 : ℝ) / 3) ^ (3 : ℝ) := by
    have hp1 : ((1801 : ℝ) / 1000) ^ (5 : ℝ) = ((1801 : ℝ) / 1000) ^ (5 : ℕ) :=
      Real.rpow_natCast _ 5
    have hp2 : ((8 : ℝ) / 3) ^ (3 : ℝ) = ((8 : ℝ) / 3) ^ (3 : ℕ) :=
      Real.rpow_natCast _ 3
    rw [hp1, hp2]; norm_num
  have h2 : (1801 : ℝ) / 1000 < ((8 : ℝ) / 3) ^ ((3 : ℝ) / 5) := by
    have hr := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 5)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1801 / 1000)] at hr
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 8 / 3)] at hr
    norm_num at hr
    exact hr
  linarith

lemma const_A4_gt : (421 : ℝ) / 100 < (7 : ℝ) / 2 * (16 : ℝ) ^ ((1 : ℝ) / 15) := by
  have hcube : ((421 : ℝ) / 350) ^ (3 : ℕ) < (1741 : ℝ) / 1000 := by norm_num
  have hfive : ((1741 : ℝ) / 1000) ^ (5 : ℕ) < 16 := by norm_num
  have h1 : ((421 : ℝ) / 350) ^ (15 : ℝ) < (16 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    have hp : ((421 : ℝ) / 350) ^ (15 : ℝ) = ((421 : ℝ) / 350) ^ (15 : ℕ) :=
      Real.rpow_natCast _ 15
    have hpow15 : ((421 : ℝ) / 350) ^ (15 : ℕ) = (((421 : ℝ) / 350) ^ (3 : ℕ)) ^ (5 : ℕ) := by ring
    rw [hp, hpow15]
    exact lt_trans (pow_lt_pow_left₀ hcube (by positivity) (by norm_num)) hfive
  have h2 : (421 : ℝ) / 350 < (16 : ℝ) ^ ((1 : ℝ) / 15) := by
    have hr := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 15)
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 421 / 350)] at hr
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)] at hr
    norm_num at hr
    exact hr
  linarith

end Solution.MasterVariational
