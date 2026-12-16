import StarConvex.Challenge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# Explicit 1D Nonconvex `C^{1,1}` Star-Convex Separation Witness (Theorem A5)

Constructs an explicit odd-gradient (`f` even), piecewise-quadratic `C^{1,1}` `L`-smooth
star-convex function `f : ℝ → ℝ` with breakpoints `a = R / 2` and `b = 7 R / 10`:
  - `g_unit(x) = x` on `[0, 1/2]`
  - `g_unit(x) = 1 - x` on `[1/2, 7/10]`
  - `g_unit(x) = 3/10` on `[7/10, ∞)`
  - `g_unit(-x) = -g_unit(x)`.

Scaled to arbitrary `L > 0, R > 0`:
  `f(x) = L * R^2 * f_unit(x / R)`, `g(x) = L * R * g_unit(x / R)`.

Proves:
  1. `SmoothStarConvexOn L f g 0` (exact two-sided quadratic sandwich, star-convex at `0`, global min at `0`).
  2. Strictly nonconvex: `f(7R/10) < f(R/2) + g(R/2) * (7R/10 - R/2)`.
  3. Exact 1-step unit-step GD value: `f(R - g(R)/L) - f(0) = (41 / 200) * L * R^2 > (1/6) * L * R^2`,
     strictly separating `L`-smooth star-convex GD from `L`-smooth convex GD (`1/6`).
-/

namespace Solution.NonconvexWitness

open Challenge

/-- Unit-scale even `C^{1,1}` nonconvex star-convex potential `f_u : ℝ → ℝ` (`L = 1, R = 1`). -/
noncomputable def fUnitPos (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then t ^ 2 / 2
  else if t ≤ 7 / 10 then -(1 / 4) + t - t ^ 2 / 2
  else 41 / 200 + (3 / 10) * (t - 7 / 10)

noncomputable def fUnit (x : ℝ) : ℝ := fUnitPos |x|

/-- Unit-scale odd 1-Lipschitz derivative `g_u : ℝ → ℝ`. -/
noncomputable def gUnitPos (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then t
  else if t ≤ 7 / 10 then 1 - t
  else 3 / 10

noncomputable def gUnit (x : ℝ) : ℝ :=
  if 0 ≤ x then gUnitPos x else -gUnitPos (-x)

lemma gUnit_neg (x : ℝ) : gUnit (-x) = -gUnit x := by
  unfold gUnit gUnitPos
  by_cases hx : 0 ≤ x
  · by_cases hx0 : x = 0
    · subst hx0; norm_num
    · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hlt : ¬ (0 ≤ -x) := by linarith
      simp [hx, hlt]
  · have hpos : 0 ≤ -x := by linarith
    simp [hx, hpos]

lemma fUnit_neg (x : ℝ) : fUnit (-x) = fUnit x := by
  unfold fUnit; rw [abs_neg]

lemma fUnitPos_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fUnitPos t := by
  unfold fUnitPos
  split_ifs with h1 h2 <;> nlinarith

lemma fUnit_zero : fUnit 0 = 0 := by
  unfold fUnit fUnitPos; norm_num

lemma fUnit_nonneg (x : ℝ) : 0 ≤ fUnit x :=
  fUnitPos_nonneg (abs_nonneg x)

lemma fUnit_star_convex_pos {t : ℝ} (ht : 0 ≤ t) :
    fUnitPos t ≤ gUnitPos t * t := by
  unfold fUnitPos gUnitPos
  split_ifs with h1 h2 <;> nlinarith

lemma fUnit_star_convex (x : ℝ) : fUnit x - fUnit 0 ≤ gUnit x * x := by
  rw [fUnit_zero, sub_zero]
  unfold fUnit gUnit
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]; simp only [hx, ↓reduceIte]
    exact fUnit_star_convex_pos hx
  · push Not at hx
    rw [abs_of_neg hx]; simp only [not_le.mpr hx, ↓reduceIte]
    have h := fUnit_star_convex_pos (by linarith : 0 ≤ -x)
    linarith

/-- Exact two-sided quadratic sandwich for the unit-scale potential (`L = 1`). -/
lemma fUnit_sandwich (x y : ℝ) :
    fUnit x + gUnit x * (y - x) - (y - x) ^ 2 / 2 ≤ fUnit y ∧
    fUnit y ≤ fUnit x + gUnit x * (y - x) + (y - x) ^ 2 / 2 := by
  -- Use symmetry: WLOG `0 ≤ x` (since replacing `(x, y)` by `(-x, -y)` negates `gUnit` and `y - x`)
  suffices hpos : ∀ u v : ℝ, 0 ≤ u →
      fUnit u + gUnit u * (v - u) - (v - u) ^ 2 / 2 ≤ fUnit v ∧
      fUnit v ≤ fUnit u + gUnit u * (v - u) + (v - u) ^ 2 / 2 by
    by_cases hx : 0 ≤ x
    · exact hpos x y hx
    · have h := hpos (-x) (-y) (by linarith)
      rw [fUnit_neg, fUnit_neg, gUnit_neg] at h
      have h1 : -gUnit x * (-y - -x) = gUnit x * (y - x) := by ring
      have h2 : (-y - -x) ^ 2 = (y - x) ^ 2 := by ring
      rw [h1, h2] at h
      exact h
  intro u v hu
  unfold fUnit gUnit
  rw [abs_of_nonneg hu]; simp only [hu, ↓reduceIte]
  by_cases hv : 0 ≤ v
  · rw [abs_of_nonneg hv]
    unfold fUnitPos gUnitPos
    split_ifs <;> constructor <;> nlinarith
  · push Not at hv
    rw [abs_of_neg hv]
    unfold fUnitPos gUnitPos
    split_ifs <;> constructor <;> nlinarith

/-- Theorem A5: Explicit 1D nonconvex `C^{1,1}` star-convex separation witness for all `L > 0, R > 0`. -/
theorem nonconvex_star_convex_separation (L R : ℝ) (hL : 0 < L) (hR : 0 < R) :
    ∃ (f g : ℝ → ℝ),
      SmoothStarConvexOn L f g 0 ∧
      (¬ ∀ x y : ℝ, f x + g x * (y - x) ≤ f y) ∧
      f (gdIterate L g (fun _ => 1) R 1) - f 0 = (41 / 200 : ℝ) * L * R ^ 2 ∧
      (1 / 6 : ℝ) < (41 / 200 : ℝ) := by
  let f : ℝ → ℝ := fun x => L * R ^ 2 * fUnit (x / R)
  let g : ℝ → ℝ := fun x => L * R * gUnit (x / R)
  refine ⟨f, g, ?_, ?_, ?_, by norm_num⟩
  · refine ⟨hL, ?_, ?_, ?_, ?_⟩
    · intro x y
      have h := (fUnit_sandwich (x / R) (y / R)).2
      have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg hL.le (sq_nonneg R))
      have hinner : @inner ℝ ℝ _ (g x) (y - x) = g x * (y - x) := by
        show (y - x) * g x = g x * (y - x); ring
      rw [hinner]
      have hnorm : ‖y - x‖ ^ 2 = (y - x) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm]
      have hrew : L * R ^ 2 * (fUnit (x / R) + gUnit (x / R) * (y / R - x / R) + (y / R - x / R) ^ 2 / 2) =
          f x + g x * (y - x) + L / 2 * (y - x) ^ 2 := by
        simp only [f, g]; field_simp [hR.ne']
      linarith
    · intro x y
      have h := (fUnit_sandwich (x / R) (y / R)).1
      have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg hL.le (sq_nonneg R))
      have hinner : @inner ℝ ℝ _ (g x) (y - x) = g x * (y - x) := by
        show (y - x) * g x = g x * (y - x); ring
      rw [hinner]
      have hnorm : ‖y - x‖ ^ 2 = (y - x) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm]
      have hrew : L * R ^ 2 * (fUnit (x / R) + gUnit (x / R) * (y / R - x / R) - (y / R - x / R) ^ 2 / 2) =
          f x + g x * (y - x) - L / 2 * (y - x) ^ 2 := by
        simp only [f, g]; field_simp [hR.ne']
      linarith
    · intro x
      have h := fUnit_star_convex (x / R)
      have hmul := mul_le_mul_of_nonneg_left h (mul_nonneg hL.le (sq_nonneg R))
      have hinner : @inner ℝ ℝ _ (g x) (x - 0) = g x * x := by
        show (x - 0) * g x = g x * x; ring
      rw [hinner]
      have h0 : f 0 = 0 := by simp [f, fUnit_zero]
      rw [h0, sub_zero]
      have hrew : L * R ^ 2 * (gUnit (x / R) * (x / R)) = g x * x := by
        simp only [g]; field_simp [hR.ne']
      have hrew2 : L * R ^ 2 * (fUnit (x / R) - fUnit 0) = f x := by
        simp only [f, fUnit_zero, sub_zero]
      linarith
    · intro x
      have h0 : f 0 = 0 := by simp [f, fUnit_zero]
      rw [h0]
      exact mul_nonneg (mul_nonneg hL.le (sq_nonneg R)) (fUnit_nonneg (x / R))
  · -- Strictly nonconvex at x = R/2, y = 7R/10
    intro hconv
    have hc := hconv (R / 2) (7 * R / 10)
    have h1 : (R / 2) / R = (1 / 2 : ℝ) := by field_simp [hR.ne']
    have h2 : (7 * R / 10) / R = (7 / 10 : ℝ) := by field_simp [hR.ne']
    have hf1 : f (R / 2) = L * R ^ 2 * (1 / 8) := by
      simp only [f, h1, fUnit, fUnitPos]; norm_num
    have hg1 : g (R / 2) = L * R * (1 / 2) := by
      simp only [g, h1, gUnit, gUnitPos]; norm_num
    have hf2 : f (7 * R / 10) = L * R ^ 2 * (41 / 200) := by
      simp only [f, h2, fUnit, fUnitPos]; norm_num
    rw [hf1, hg1, hf2] at hc
    have hpos : 0 < L * R ^ 2 := mul_pos hL (pow_pos hR 2)
    nlinarith
  · -- Exact 1-step unit-step GD evaluation: x_1 = R - (1/L) g(R) = (7/10) R, f(x_1) = (41/200) L R^2
    have hRdiv : R / R = 1 := div_self hR.ne'
    have hgR : g R = L * R * (3 / 10) := by
      simp only [g, hRdiv, gUnit, gUnitPos]; norm_num
    have hx1 : gdIterate L g (fun _ => 1) R 1 = (7 / 10 : ℝ) * R := by
      simp only [gdIterate, smul_eq_mul, hgR]
      field_simp [hL.ne']; ring
    have hx1div : ((7 / 10 : ℝ) * R) / R = 7 / 10 := by field_simp [hR.ne']
    rw [hx1]
    simp only [f, hx1div, zero_div, fUnit, fUnitPos]
    norm_num; ring

end Solution.NonconvexWitness
