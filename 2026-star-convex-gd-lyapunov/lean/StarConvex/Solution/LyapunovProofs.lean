import StarConvex.Challenge
import StarConvex.Solution.MasterVariational
import Mathlib.Tactic.Abel

/-!
# Lyapunov & Telescoping Proofs for Theorems A1, A2, A3, and A4 (Subtrack A)

Proves on arbitrary real inner product spaces `E`:
  - `descent_step`: elementary descent lemma along any GD step `x_{k+1} = x_k - (h / L) g(x_k)`.
  - `thg_unit_step`: unconditional midpoint (THG) smoothness lemma for `h = 1`:
      `f(x_k) - f(x_{k+1}) ≥ (1/(2L)) ‖g(x_k)‖² + (1/(4L)) ‖g(x_{k+1})‖²`.
  - `theorem_A1`: unit-step GD (`h ≡ 1`), elementary rate `2 * 4^(1/3) = 2^(5/3)`.
  - `theorem_A2`: unit-step GD (`h ≡ 1`), THG-boosted variational rate `2 * (8/3)^(3/5)`.
  - `theorem_A3`: exact zero-slack all-`N` increasing schedule `scIncStep` (`2 A_{N-1} ~ 4 N`).
  - `theorem_A4`: 6-step warmup + `h = 7/4` schedule (`(7/2) * 16^(1/15) > 4.21 > 4`).
-/

namespace Solution.LyapunovProofs

open Challenge Solution.MasterVariational

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Core Hilbert-space inner-product & smoothness identities -/

/-- Completing-the-square inequality on an arbitrary real inner product space `E`:
    if `L > 0`, `dW ≥ 0`, `C ≥ 0`, `δ ≥ 0`, and `δ² ≤ dW * C`, then
    `(L/2) dW ‖u‖² - δ ⟨v, u⟩ + (C / (2L)) ‖v‖² ≥ 0`. -/
lemma quad_nonneg {L dW C δ : ℝ} (hL : 0 < L) (hdW : 0 ≤ dW) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hdet : δ ^ 2 ≤ dW * C) (u v : E) :
    0 ≤ (L / 2) * dW * ‖u‖ ^ 2 - δ * @inner ℝ E _ v u + (C / (2 * L)) * ‖v‖ ^ 2 := by
  by_cases h0 : dW = 0
  · subst h0
    have hδ0 : δ = 0 := by nlinarith
    subst hδ0
    simp only [mul_zero, zero_mul, sub_zero, zero_add]
    exact mul_nonneg (div_nonneg hC (by linarith)) (sq_nonneg _)
  · have hdW_pos : 0 < dW := lt_of_le_of_ne hdW (Ne.symm h0)
    set t : ℝ := δ / (L * dW)
    have hnorm_sq : ‖u - t • v‖ ^ 2 = ‖u‖ ^ 2 - 2 * t * @inner ℝ E _ v u + t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_smul_right, real_inner_comm]
      ring
    have hsq1 : 0 ≤ (L / 2) * dW * ‖u - t • v‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hdW_pos.le) (sq_nonneg _)
    have hrem : 0 ≤ ((dW * C - δ ^ 2) / (2 * L * dW)) * ‖v‖ ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)
    have hid : (L / 2) * dW * ‖u‖ ^ 2 - δ * @inner ℝ E _ v u + (C / (2 * L)) * ‖v‖ ^ 2 =
        (L / 2) * dW * ‖u - t • v‖ ^ 2 + ((dW * C - δ ^ 2) / (2 * L * dW)) * ‖v‖ ^ 2 := by
      rw [hnorm_sq]
      simp only [t]
      field_simp [hL.ne', hdW_pos.ne']
      ring
    linarith

/-- Elementary descent lemma along any GD step `y = x - (h / L) • g x`. -/
lemma descent_step {L h : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hf : SmoothStarConvexOn L f g xStar) (x : E) :
    (h * (2 - h) / (2 * L)) * ‖g x‖ ^ 2 ≤ f x - f (x - (h / L) • g x) := by
  have hL := hf.L_pos
  have hu := hf.smooth_upper x (x - (h / L) • g x)
  have hsub : x - (h / L) • g x - x = -((h / L) • g x) := by abel
  rw [hsub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hu
  have hrew : -((h / L) * ‖g x‖ ^ 2) + L / 2 * ((h / L) ^ 2 * ‖g x‖ ^ 2) =
      -(h * (2 - h) / (2 * L)) * ‖g x‖ ^ 2 := by
    field_simp [hL.ne']; ring
  linarith

/-- Unconditional midpoint (THG) smoothness lemma for a unit GD step `y = x - (1 / L) • g x`:
    `f(x) - f(y) ≥ (1 / (2 L)) ‖g x‖² + (1 / (4 L)) ‖g y‖²`. -/
lemma thg_unit_step {L : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hf : SmoothStarConvexOn L f g xStar) (x : E) :
    (1 / (2 * L)) * ‖g x‖ ^ 2 + (1 / (4 * L)) * ‖g (x - (1 / L) • g x)‖ ^ 2 ≤
      f x - f (x - (1 / L) • g x) := by
  have hL := hf.L_pos
  set y : E := x - (1 / L) • g x
  set m : E := y + (1 / (2 * L)) • g y
  have hlo := hf.smooth_lower y m
  have hup := hf.smooth_upper x m
  have hmy : m - y = (1 / (2 * L)) • g y := by simp only [m]; abel
  have hmx : m - x = (1 / (2 * L)) • g y - (1 / L) • g x := by simp only [m, y]; abel
  rw [hmy, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hlo
  rw [hmx, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right] at hup
  have hlo' : f y + (3 / (8 * L)) * ‖g y‖ ^ 2 ≤ f m := by
    have hrew : (1 / (2 * L)) * ‖g y‖ ^ 2 - L / 2 * ((1 / (2 * L)) ^ 2 * ‖g y‖ ^ 2) =
        (3 / (8 * L)) * ‖g y‖ ^ 2 := by
      field_simp [hL.ne']; ring
    linarith
  have hup' : f m ≤ f x - (1 / (2 * L)) * ‖g x‖ ^ 2 + (1 / (8 * L)) * ‖g y‖ ^ 2 := by
    have hcomm : @inner ℝ E _ (g y) (g x) = @inner ℝ E _ (g x) (g y) := real_inner_comm _ _
    rw [hcomm] at hup
    have hrew :
        (1 / (2 * L)) * @inner ℝ E _ (g x) (g y) - (1 / L) * ‖g x‖ ^ 2 +
        L / 2 * ((1 / (2 * L)) ^ 2 * ‖g y‖ ^ 2 -
          2 * ((1 / (2 * L)) * ((1 / L) * @inner ℝ E _ (g x) (g y))) +
          (1 / L) ^ 2 * ‖g x‖ ^ 2) =
        -(1 / (2 * L)) * ‖g x‖ ^ 2 + (1 / (8 * L)) * ‖g y‖ ^ 2 := by
      field_simp [hL.ne']; ring
    simp only [starRingEnd_apply, star_trivial] at hup
    linarith
  have h84 : (3 / (8 * L)) * ‖g y‖ ^ 2 - (1 / (8 * L)) * ‖g y‖ ^ 2 = (1 / (4 * L)) * ‖g y‖ ^ 2 := by
    field_simp [hL.ne']; ring
  linarith

/-- Distance expansion along a GD step `x_{k+1} = x_k - (h / L) • g(x_k)`. -/
lemma dist_sq_step {L h : ℝ} (hL : 0 < L) (x xStar g : E) :
    (L / 2) * ‖(x - (h / L) • g) - xStar‖ ^ 2 =
      (L / 2) * ‖x - xStar‖ ^ 2 - h * @inner ℝ E _ g (x - xStar) + (h ^ 2 / (2 * L)) * ‖g‖ ^ 2 := by
  have hsub : (x - (h / L) • g) - xStar = (x - xStar) - (h / L) • g := by abel
  rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      inner_smul_right, real_inner_comm]
  field_simp [hL.ne']

/-! ### Theorem A1: Unit-step GD (`h ≡ 1`), Elementary Descent Lemma (`2 * 4^(1/3) = 2^(5/3)`) -/

theorem theorem_A1 (N : ℕ) (hN : 11 ≤ N) (L : ℝ) (f : E → ℝ) (g : E → E) (xStar : E)
    (hf : SmoothStarConvexOn L f g xStar) (x0 : E) :
    f (gdIterate L g (fun _ => 1) x0 N) - f xStar ≤
      L * ‖x0 - xStar‖ ^ 2 / ((2 * (4 : ℝ) ^ ((1 : ℝ) / 3)) * ((N : ℝ) - 10)) := by
  have hL := hf.L_pos
  have hNpos : 0 < N := by omega
  let x : ℕ → E := gdIterate L g (fun _ => 1) x0
  let Φ : ℕ → ℝ := fun k =>
    recA 1 N k * (f (x k) - f xStar) + (L / 2) * WDisc 1 N k * ‖x k - xStar‖ ^ 2
  have hstep : ∀ k < N, Φ (k + 1) ≤ Φ k := by
    intro k hk
    have hk_le : k ≤ N := hk.le
    have hk1_le : k + 1 ≤ N := hk
    set Ak := recA 1 N k
    set Wk := WDisc 1 N k
    set Wk1 := WDisc 1 N (k + 1)
    set dW := Wk - Wk1
    set δ := Real.sqrt (1 * dW * Ak)
    have hAk_nn : 0 ≤ Ak := recA_nonneg (by norm_num) (by norm_num) hNpos k hk_le
    have hWk1_nn : 0 ≤ Wk1 := WDisc_nonneg (by norm_num) (by norm_num) hNpos hk1_le
    have hdW_nn : 0 ≤ dW := sub_nonneg.mpr (WDisc_antitone_step (by norm_num) (by norm_num) hNpos hk)
    have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
    have hAk1 : recA 1 N (k + 1) = Ak + Wk1 + δ := rfl
    have hAk1_nn : 0 ≤ recA 1 N (k + 1) := by linarith
    have hdesc := descent_step (h := 1) hf (x k)
    have hsc := hf.star_convex (x k)
    have hdist := dist_sq_step (h := 1) hL (x k) xStar (g (x k))
    have hdet : δ ^ 2 ≤ dW * (Ak + δ) := by
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_one hdW_nn) hAk_nn)]
      nlinarith
    have hquad := quad_nonneg hL hdW_nn (by linarith : 0 ≤ Ak + δ) hδ_nn hdet (x k - xStar) (g (x k))
    have hstep_x : x (k + 1) = x k - (1 / L) • g (x k) := rfl
    simp only [Φ, hstep_x]
    rw [hAk1]
    have hdist_mul : (L / 2) * Wk1 * ‖(x k - (1 / L) • g (x k)) - xStar‖ ^ 2 =
        Wk1 * ((L / 2) * ‖(x k - (1 / L) • g (x k)) - xStar‖ ^ 2) := by ring
    rw [hdist_mul, hdist]
    have h1 : (Ak + Wk1 + δ) * ((1 * (2 - 1) / (2 * L)) * ‖g (x k)‖ ^ 2) ≤
        (Ak + Wk1 + δ) * (f (x k) - f (x k - (1 / L) • g (x k))) :=
      mul_le_mul_of_nonneg_left hdesc hAk1_nn
    have h2 : (Wk1 + δ) * (f (x k) - f xStar) ≤ (Wk1 + δ) * @inner ℝ E _ (g (x k)) (x k - xStar) :=
      mul_le_mul_of_nonneg_left hsc (by linarith)
    have hident :
        ((Ak * (f (x k) - f xStar) + L / 2 * Wk * ‖x k - xStar‖ ^ 2) -
         ((Ak + Wk1 + δ) * (f (x k - (1 / L) • g (x k)) - f xStar) +
          Wk1 * (L / 2 * ‖x k - xStar‖ ^ 2 - 1 * @inner ℝ E _ (g (x k)) (x k - xStar) +
            1 ^ 2 / (2 * L) * ‖g (x k)‖ ^ 2))) =
        (Ak + Wk1 + δ) * (f (x k) - f (x k - (1 / L) • g (x k)) - (1 * (2 - 1) / (2 * L)) * ‖g (x k)‖ ^ 2) +
        (Wk1 + δ) * (@inner ℝ E _ (g (x k)) (x k - xStar) - (f (x k) - f xStar)) +
        ((L / 2) * dW * ‖x k - xStar‖ ^ 2 - δ * @inner ℝ E _ (g (x k)) (x k - xStar) +
          ((Ak + δ) / (2 * L)) * ‖g (x k)‖ ^ 2) := by
      simp only [dW]; field_simp [hL.ne']; ring
    linarith
  have htele : ∀ k ≤ N, Φ k ≤ Φ 0 := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih => intro hk; exact le_trans (hstep k hk) (ih (Nat.le_of_succ_le hk))
  have hfinal := htele N le_rfl
  have hΦ0 : Φ 0 = (L / 2) * ‖x0 - xStar‖ ^ 2 := by
    simp only [Φ, x, gdIterate, recA, WDisc, Nat.cast_zero, zero_div]
    rw [WVar_zero (by norm_num)]; ring
  have hΦN_lb : recA 1 N N * (f (x N) - f xStar) ≤ Φ N := by
    simp only [Φ]
    have hWN : 0 ≤ WDisc 1 N N := WDisc_nonneg (by norm_num) (by norm_num) hNpos le_rfl
    have hterm : 0 ≤ (L / 2) * WDisc 1 N N * ‖x N - xStar‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hWN) (sq_nonneg _)
    linarith
  have hA_lb : ((N : ℝ) - 10) * (4 : ℝ) ^ ((1 : ℝ) / 3) ≤ recA 1 N N := by
    have h := recA_final_ge (κ := 1) (c := 10) (N := N) (by norm_num) (by norm_num)
      (by norm_num) (by exact_mod_cast (by omega : 10 < N))
    norm_num at h
    exact h
  have hdenom_pos : 0 < (2 * (4 : ℝ) ^ ((1 : ℝ) / 3)) * ((N : ℝ) - 10) := by
    have h1 : (0 : ℝ) < (N : ℝ) - 10 := by
      have : (10 : ℝ) < N := by exact_mod_cast (by omega : 10 < N)
      linarith
    have h2 : (0 : ℝ) < (4 : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hfg : 0 ≤ f (x N) - f xStar := sub_nonneg.mpr (hf.global_min (x N))
  rw [le_div_iff₀ hdenom_pos]
  have hcomb : (((N : ℝ) - 10) * (4 : ℝ) ^ ((1 : ℝ) / 3)) * (f (x N) - f xStar) ≤
      (L / 2) * ‖x0 - xStar‖ ^ 2 := by
    calc
      (((N : ℝ) - 10) * (4 : ℝ) ^ ((1 : ℝ) / 3)) * (f (x N) - f xStar)
          ≤ recA 1 N N * (f (x N) - f xStar) := mul_le_mul_of_nonneg_right hA_lb hfg
      _ ≤ Φ N := hΦN_lb
      _ ≤ Φ 0 := hfinal
      _ = (L / 2) * ‖x0 - xStar‖ ^ 2 := hΦ0
  linarith

/-! ### Theorem A2: Unit-step GD (`h ≡ 1`), THG-Boosted Variational Constant `2 * (8/3)^(3/5)` -/

theorem theorem_A2 (N : ℕ) (hN : 9 ≤ N) (L : ℝ) (f : E → ℝ) (g : E → E) (xStar : E)
    (hf : SmoothStarConvexOn L f g xStar) (x0 : E) :
    f (gdIterate L g (fun _ => 1) x0 N) - f xStar ≤
      L * ‖x0 - xStar‖ ^ 2 / ((2 * ((8 : ℝ) / 3) ^ ((3 : ℝ) / 5)) * ((N : ℝ) - 8)) := by
  have hL := hf.L_pos
  have hNpos : 0 < N := by omega
  let x : ℕ → E := gdIterate L g (fun _ => 1) x0
  let Φ : ℕ → ℝ := fun k =>
    recA (3 / 2) N k * (f (x k) - f xStar) +
    (L / 2) * WDisc (3 / 2) N k * ‖x k - xStar‖ ^ 2 +
    (recA (3 / 2) N k / (4 * L)) * ‖g (x k)‖ ^ 2
  have hstep : ∀ k < N, Φ (k + 1) ≤ Φ k := by
    intro k hk
    have hk_le : k ≤ N := hk.le
    have hk1_le : k + 1 ≤ N := hk
    set Ak := recA (3 / 2) N k
    set Wk := WDisc (3 / 2) N k
    set Wk1 := WDisc (3 / 2) N (k + 1)
    set dW := Wk - Wk1
    set δ := Real.sqrt ((3 / 2) * dW * Ak)
    have hAk_nn : 0 ≤ Ak := recA_nonneg (by norm_num) (by norm_num) hNpos k hk_le
    have hWk1_nn : 0 ≤ Wk1 := WDisc_nonneg (by norm_num) (by norm_num) hNpos hk1_le
    have hdW_nn : 0 ≤ dW := sub_nonneg.mpr (WDisc_antitone_step (by norm_num) (by norm_num) hNpos hk)
    have hδ_nn : 0 ≤ δ := Real.sqrt_nonneg _
    have hAk1 : recA (3 / 2) N (k + 1) = Ak + Wk1 + δ := rfl
    have hAk1_nn : 0 ≤ recA (3 / 2) N (k + 1) := by linarith
    have hthg := thg_unit_step hf (x k)
    have hsc := hf.star_convex (x k)
    have hdist := dist_sq_step (h := 1) hL (x k) xStar (g (x k))
    have hdet : δ ^ 2 ≤ dW * ((3 / 2) * Ak + δ) := by
      rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hdW_nn) hAk_nn)]
      nlinarith
    have hquad := quad_nonneg hL hdW_nn (by linarith : 0 ≤ (3 / 2) * Ak + δ) hδ_nn hdet
      (x k - xStar) (g (x k))
    have hstep_x : x (k + 1) = x k - (1 / L) • g (x k) := rfl
    simp only [Φ, hstep_x]
    rw [hAk1]
    have hdist_mul : (L / 2) * Wk1 * ‖(x k - (1 / L) • g (x k)) - xStar‖ ^ 2 =
        Wk1 * ((L / 2) * ‖(x k - (1 / L) • g (x k)) - xStar‖ ^ 2) := by ring
    rw [hdist_mul, hdist]
    have h1 : (Ak + Wk1 + δ) * ((1 / (2 * L)) * ‖g (x k)‖ ^ 2 +
        (1 / (4 * L)) * ‖g (x k - (1 / L) • g (x k))‖ ^ 2) ≤
        (Ak + Wk1 + δ) * (f (x k) - f (x k - (1 / L) • g (x k))) :=
      mul_le_mul_of_nonneg_left hthg hAk1_nn
    have h2 : (Wk1 + δ) * (f (x k) - f xStar) ≤ (Wk1 + δ) * @inner ℝ E _ (g (x k)) (x k - xStar) :=
      mul_le_mul_of_nonneg_left hsc (by linarith)
    have hident :
        ((Ak * (f (x k) - f xStar) + L / 2 * Wk * ‖x k - xStar‖ ^ 2 +
          Ak / (4 * L) * ‖g (x k)‖ ^ 2) -
         ((Ak + Wk1 + δ) * (f (x k - (1 / L) • g (x k)) - f xStar) +
          Wk1 * (L / 2 * ‖x k - xStar‖ ^ 2 - 1 * @inner ℝ E _ (g (x k)) (x k - xStar) +
            1 ^ 2 / (2 * L) * ‖g (x k)‖ ^ 2) +
          (Ak + Wk1 + δ) / (4 * L) * ‖g (x k - (1 / L) • g (x k))‖ ^ 2)) =
        (Ak + Wk1 + δ) * (f (x k) - f (x k - (1 / L) • g (x k)) -
          ((1 / (2 * L)) * ‖g (x k)‖ ^ 2 + (1 / (4 * L)) * ‖g (x k - (1 / L) • g (x k))‖ ^ 2)) +
        (Wk1 + δ) * (@inner ℝ E _ (g (x k)) (x k - xStar) - (f (x k) - f xStar)) +
        ((L / 2) * dW * ‖x k - xStar‖ ^ 2 - δ * @inner ℝ E _ (g (x k)) (x k - xStar) +
          (((3 / 2) * Ak + δ) / (2 * L)) * ‖g (x k)‖ ^ 2) := by
      simp only [dW]; field_simp [hL.ne']; ring
    linarith
  have htele : ∀ k ≤ N, Φ k ≤ Φ 0 := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih => intro hk; exact le_trans (hstep k hk) (ih (Nat.le_of_succ_le hk))
  have hfinal := htele N le_rfl
  have hΦ0 : Φ 0 = (L / 2) * ‖x0 - xStar‖ ^ 2 := by
    simp only [Φ, x, gdIterate, recA, WDisc, Nat.cast_zero, zero_div]
    rw [WVar_zero (by norm_num)]; ring
  have hΦN_lb : recA (3 / 2) N N * (f (x N) - f xStar) ≤ Φ N := by
    simp only [Φ]
    have hWN : 0 ≤ WDisc (3 / 2) N N := WDisc_nonneg (by norm_num) (by norm_num) hNpos le_rfl
    have hAN : 0 ≤ recA (3 / 2) N N := recA_nonneg (by norm_num) (by norm_num) hNpos N le_rfl
    have hterm1 : 0 ≤ (L / 2) * WDisc (3 / 2) N N * ‖x N - xStar‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hWN) (sq_nonneg _)
    have hterm2 : 0 ≤ (recA (3 / 2) N N / (4 * L)) * ‖g (x N)‖ ^ 2 :=
      mul_nonneg (div_nonneg hAN (by linarith)) (sq_nonneg _)
    linarith
  have hA_lb : ((N : ℝ) - 8) * ((8 : ℝ) / 3) ^ ((3 : ℝ) / 5) ≤ recA (3 / 2) N N := by
    have h := recA_final_ge (κ := 3 / 2) (c := 8) (N := N) (by norm_num) (by norm_num)
      (by norm_num) (by exact_mod_cast (by omega : 8 < N))
    norm_num at h
    exact h
  have hdenom_pos : 0 < (2 * ((8 : ℝ) / 3) ^ ((3 : ℝ) / 5)) * ((N : ℝ) - 8) := by
    have h1 : (0 : ℝ) < (N : ℝ) - 8 := by
      have : (8 : ℝ) < N := by exact_mod_cast (by omega : 8 < N)
      linarith
    have h2 : (0 : ℝ) < ((8 : ℝ) / 3) ^ ((3 : ℝ) / 5) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hfg : 0 ≤ f (x N) - f xStar := sub_nonneg.mpr (hf.global_min (x N))
  rw [le_div_iff₀ hdenom_pos]
  have hcomb : (((N : ℝ) - 8) * ((8 : ℝ) / 3) ^ ((3 : ℝ) / 5)) * (f (x N) - f xStar) ≤
      (L / 2) * ‖x0 - xStar‖ ^ 2 := by
    calc
      (((N : ℝ) - 8) * ((8 : ℝ) / 3) ^ ((3 : ℝ) / 5)) * (f (x N) - f xStar)
          ≤ recA (3 / 2) N N * (f (x N) - f xStar) := mul_le_mul_of_nonneg_right hA_lb hfg
      _ ≤ Φ N := hΦN_lb
      _ ≤ Φ 0 := hfinal
      _ = (L / 2) * ‖x0 - xStar‖ ^ 2 := hΦ0
  linarith

/-! ### Theorem A3: Exact Zero-Slack All-`N` Increasing Schedule `scIncStep -> 2⁻` (`2 A_{N-1} ~ 4 N`) -/

lemma scIncAccum_ge_succ : ∀ k : ℕ, (k : ℝ) + 1 ≤ scIncAccum k
  | 0 => by simp [scIncAccum]
  | k + 1 => by
    have ih := scIncAccum_ge_succ k
    simp only [scIncAccum, Nat.cast_add, Nat.cast_one]
    set a := scIncAccum k
    have ha1 : 1 ≤ a := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hsq : (a + 1) ^ 2 ≤ (a - 1) ^ 2 + 8 * a := by nlinarith
    have hsqrt : a + 1 ≤ Real.sqrt ((a - 1) ^ 2 + 8 * a) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ a + 1)]
      exact Real.sqrt_le_sqrt hsq
    linarith

lemma scIncStep_bounds (k : ℕ) : 1 ≤ scIncStep k ∧ scIncStep k < 2 := by
  cases k with
  | zero => simp [scIncStep]
  | succ k =>
    simp only [scIncStep]
    set a := scIncAccum k
    have ha1 : 1 ≤ a := by linarith [scIncAccum_ge_succ k, Nat.cast_nonneg (α := ℝ) k]
    constructor
    · have hsq : (a + 1) ^ 2 ≤ (a - 1) ^ 2 + 8 * a := by nlinarith
      have hsqrt : a + 1 ≤ Real.sqrt ((a - 1) ^ 2 + 8 * a) := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ a + 1)]
        exact Real.sqrt_le_sqrt hsq
      linarith
    · have hsq : (a - 1) ^ 2 + 8 * a < (a + 3) ^ 2 := by nlinarith
      have hsqrt : Real.sqrt ((a - 1) ^ 2 + 8 * a) < a + 3 := by
        rw [← Real.sqrt_sq (by linarith : 0 ≤ a + 3)]
        exact Real.sqrt_lt_sqrt (by nlinarith) hsq
      linarith

lemma scIncAccum_succ (k : ℕ) : scIncAccum (k + 1) = scIncAccum k + scIncStep (k + 1) := rfl

/-- Exact zero-slack quadratic identity: `A_k * (2 - h_k) = h_k` for every `k ≥ 0`. -/
lemma scInc_zero_slack (k : ℕ) : scIncAccum k * (2 - scIncStep k) = scIncStep k := by
  cases k with
  | zero => simp [scIncAccum, scIncStep]; norm_num
  | succ k =>
    simp only [scIncAccum, scIncStep]
    set a := scIncAccum k
    have ha0 : 0 ≤ a := by linarith [scIncAccum_ge_succ k, Nat.cast_nonneg (α := ℝ) k]
    have hdisc : 0 ≤ (a - 1) ^ 2 + 8 * a := by nlinarith
    have hsq := Real.sq_sqrt hdisc
    set s := Real.sqrt ((a - 1) ^ 2 + 8 * a)
    nlinarith [hsq]

/-- Exact zero-slack all-`N` upper bound for `scIncStep` on arbitrary real inner product spaces. -/
theorem theorem_A3_upper (N : ℕ) (hN : 1 ≤ N) (L : ℝ) (f : E → ℝ) (g : E → E) (xStar : E)
    (hf : SmoothStarConvexOn L f g xStar) (x0 : E) :
    f (gdIterate L g scIncStep x0 N) - f xStar ≤
      L * ‖x0 - xStar‖ ^ 2 / (2 * scIncAccum (N - 1)) := by
  have hL := hf.L_pos
  let x : ℕ → E := gdIterate L g scIncStep x0
  let Aprev : ℕ → ℝ := fun k => if k = 0 then 0 else scIncAccum (k - 1)
  let Φ : ℕ → ℝ := fun k => Aprev k * (f (x k) - f xStar) + (L / 2) * ‖x k - xStar‖ ^ 2
  have hstep : ∀ k : ℕ, Φ (k + 1) ≤ Φ k := by
    intro k
    have hA_diff : Aprev (k + 1) - Aprev k = scIncStep k := by
      cases k with
      | zero => simp [Aprev, scIncAccum, scIncStep]
      | succ k => simp [Aprev, scIncAccum_succ]
    have hA_val : Aprev (k + 1) = scIncAccum k := by simp [Aprev]
    have hAk_pos : 0 < scIncAccum k := by
      linarith [scIncAccum_ge_succ k, Nat.cast_nonneg (α := ℝ) k]
    have hh := scIncStep_bounds k
    have hzs := scInc_zero_slack k
    have hdesc := descent_step (h := scIncStep k) hf (x k)
    have hsc := hf.star_convex (x k)
    have hdist := dist_sq_step (h := scIncStep k) hL (x k) xStar (g (x k))
    have hstep_x : x (k + 1) = x k - (scIncStep k / L) • g (x k) := rfl
    simp only [Φ, hstep_x, hA_val]
    rw [hdist]
    have h1 : scIncAccum k * ((scIncStep k * (2 - scIncStep k) / (2 * L)) * ‖g (x k)‖ ^ 2) ≤
        scIncAccum k * (f (x k) - f (x k - (scIncStep k / L) • g (x k))) :=
      mul_le_mul_of_nonneg_left hdesc hAk_pos.le
    have h2 : scIncStep k * (f (x k) - f xStar) ≤
        scIncStep k * @inner ℝ E _ (g (x k)) (x k - xStar) :=
      mul_le_mul_of_nonneg_left hsc (by linarith [hh.1])
    have hg_eq : scIncAccum k * (scIncStep k * (2 - scIncStep k) / (2 * L)) =
        scIncStep k ^ 2 / (2 * L) := by
      have : scIncAccum k * (scIncStep k * (2 - scIncStep k)) = scIncStep k ^ 2 := by
        calc
          scIncAccum k * (scIncStep k * (2 - scIncStep k))
              = scIncStep k * (scIncAccum k * (2 - scIncStep k)) := by ring
          _ = scIncStep k * scIncStep k := by rw [hzs]
          _ = scIncStep k ^ 2 := by ring
      field_simp [hL.ne']; linarith
    have hAprev_eq : Aprev k = scIncAccum k - scIncStep k := by linarith
    rw [hAprev_eq]
    have h1' : scIncStep k ^ 2 / (2 * L) * ‖g (x k)‖ ^ 2 ≤
        scIncAccum k * (f (x k) - f (x k - (scIncStep k / L) • g (x k))) := by
      calc
        scIncStep k ^ 2 / (2 * L) * ‖g (x k)‖ ^ 2
            = scIncAccum k * ((scIncStep k * (2 - scIncStep k) / (2 * L)) * ‖g (x k)‖ ^ 2) := by
              rw [← mul_assoc, hg_eq]
        _ ≤ scIncAccum k * (f (x k) - f (x k - (scIncStep k / L) • g (x k))) := h1
    linarith
  have htele : ∀ k : ℕ, Φ k ≤ Φ 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact le_trans (hstep k) ih
  have hfinal := htele N
  have hΦ0 : Φ 0 = (L / 2) * ‖x0 - xStar‖ ^ 2 := by simp [Φ, Aprev, x, gdIterate]
  have hNne : N ≠ 0 := by omega
  have hΦN : scIncAccum (N - 1) * (f (x N) - f xStar) ≤ Φ N := by
    simp only [Φ, Aprev, hNne, ↓reduceIte]
    have : 0 ≤ (L / 2) * ‖x N - xStar‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hAN_pos : 0 < 2 * scIncAccum (N - 1) := by
    linarith [scIncAccum_ge_succ (N - 1), Nat.cast_nonneg (α := ℝ) (N - 1)]
  rw [le_div_iff₀ hAN_pos]
  linarith

/-- Exact `4 N` asymptotic guarantee for `2 * scIncAccum (N - 1)`. -/
theorem theorem_A3_asymp (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (4 - ε) * (N : ℝ) ≤ 2 * scIncAccum (N - 1) := by
  -- From A_k (2 - h_k) = h_k, we have h_k = 2 A_k / (A_k + 1) = 2 - 2 / (A_k + 1) ≥ 2 - 2 / (k + 2)
  have hstep_lb : ∀ k : ℕ, 2 - 2 / ((k : ℝ) + 2) ≤ scIncStep k := by
    intro k
    have hzs := scInc_zero_slack k
    have hAk := scIncAccum_ge_succ k
    have hAk1_pos : 0 < scIncAccum k + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hstep_eq : scIncStep k = 2 - 2 / (scIncAccum k + 1) := by
      field_simp [hAk1_pos.ne']; linarith
    rw [hstep_eq]
    have hdiv : 2 / (scIncAccum k + 1) ≤ 2 / ((k : ℝ) + 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (8 / ε)
  have hM_step : ∀ k : ℕ, M ≤ k → 2 - ε / 4 ≤ scIncStep k := by
    intro k hk
    have h1 := hstep_lb k
    have hk_r : (M : ℝ) ≤ k := Nat.cast_le.mpr hk
    have hk2 : 8 / ε < (k : ℝ) + 2 := by linarith
    have hdiv : 2 / ((k : ℝ) + 2) ≤ ε / 4 := by
      rw [div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      have hmul := (div_lt_iff₀ hε).mp hk2
      linarith
    linarith
  have hshift : ∀ j : ℕ, scIncAccum M + (j : ℝ) * (2 - ε / 4) ≤ scIncAccum (M + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : M + (j + 1) = (M + j) + 1 := by omega
      rw [h1, scIncAccum_succ]
      have hs := hM_step (M + j + 1) (by omega)
      push_cast
      linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max ((M : ℝ) + 2) ((4 * (M : ℝ) + 4) / (ε / 2)))
  refine ⟨N0, ?_⟩
  intro N hN
  have hNr : (N0 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hNM : M + 1 ≤ N := by
    have h1 : (M : ℝ) + 2 < N0 := lt_of_le_of_lt (le_max_left _ _) hN0
    have h2 : (M : ℝ) + 1 < N := by linarith
    exact_mod_cast h2.le
  set j : ℕ := (N - 1) - M
  have hj_eq : M + j = N - 1 := by omega
  have hA := hshift j
  rw [hj_eq] at hA
  have hAM_nn : 0 ≤ scIncAccum M := by linarith [scIncAccum_ge_succ M, Nat.cast_nonneg (α := ℝ) M]
  have hj_cast : (j : ℝ) = (N : ℝ) - 1 - (M : ℝ) := by
    have : M + j + 1 = N := by omega
    have h2 : ((M + j + 1 : ℕ) : ℝ) = (N : ℝ) := congrArg Nat.cast this
    push_cast at h2; linarith
  rw [hj_cast] at hA
  have hbig : (4 * (M : ℝ) + 4) / (ε / 2) < N :=
    lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN0) hNr
  have hmul : 4 * (M : ℝ) + 4 < (N : ℝ) * (ε / 2) := (div_lt_iff₀ (by linarith)).mp hbig
  nlinarith

/-! ### Theorem A4: Warmup + `7/4` Schedule Beating Smooth Convex Unit-Step GD (`> 4.21 > 4`) -/

/-- Standalone single-step Lyapunov monotonicity for Phase 2 (`h = 7/4`, `κ = 1/4`) of Theorem A4. -/
private lemma theorem_A4_phase2_step {L : ℝ} {f : E → ℝ} {g : E → E} {xStar : E}
    (hf : SmoothStarConvexOn L f g xStar) {M j : ℕ} (hMpos : 0 < M) (hj : j < M) (u : E) :
    let y := u - ((7 / 4 : ℝ) / L) • g u
    let A := 6 + (7 / 4 : ℝ) * recA (1 / 4) M j
    let A' := 6 + (7 / 4 : ℝ) * recA (1 / 4) M (j + 1)
    A' * (f y - f xStar) + (L / 2) * WDisc (1 / 4) M (j + 1) * ‖y - xStar‖ ^ 2 ≤
      A * (f u - f xStar) + (L / 2) * WDisc (1 / 4) M j * ‖u - xStar‖ ^ 2 := by
  intro y A A'
  have hL := hf.L_pos
  set tA : ℝ := recA (1 / 4) M j
  set Wj : ℝ := WDisc (1 / 4) M j
  set Wj1 : ℝ := WDisc (1 / 4) M (j + 1)
  set dW : ℝ := Wj - Wj1
  set δt : ℝ := Real.sqrt ((1 / 4 : ℝ) * dW * tA)
  set δ : ℝ := (7 / 4 : ℝ) * δt
  have htA_nn : 0 ≤ tA := recA_nonneg (by norm_num) (by norm_num) hMpos j hj.le
  have hWj1_nn : 0 ≤ Wj1 := WDisc_nonneg (by norm_num) (by norm_num) hMpos hj
  have hWj1_le1 : Wj1 ≤ 1 := WDisc_le_one (by norm_num) (by norm_num) hMpos hj
  have hdW_nn : 0 ≤ dW := sub_nonneg.mpr (WDisc_antitone_step (by norm_num) (by norm_num) hMpos hj)
  have hδt_nn : 0 ≤ δt := Real.sqrt_nonneg _
  have hδ_nn : 0 ≤ δ := mul_nonneg (by norm_num) hδt_nn
  have hA'_eq : A' = A + (7 / 4 : ℝ) * Wj1 + δ := by
    show 6 + (7 / 4 : ℝ) * recA (1 / 4) M (j + 1) =
      (6 + (7 / 4 : ℝ) * tA) + (7 / 4 : ℝ) * Wj1 + (7 / 4 : ℝ) * δt
    unfold recA; ring
  have hA'_nn : 0 ≤ A' := by
    rw [hA'_eq]
    have hA_nn : 0 ≤ A := by change 0 ≤ 6 + (7 / 4 : ℝ) * tA; linarith
    linarith
  set Ccoef : ℝ := A' * ((7 / 4 : ℝ) * (2 - 7 / 4)) - Wj1 * (7 / 4 : ℝ) ^ 2
  have hC_ge : (7 / 4 : ℝ) ^ 2 * ((1 / 4 : ℝ) * tA) ≤ Ccoef := by
    have hA_def : A = 6 + (7 / 4 : ℝ) * tA := rfl
    have hC_def : Ccoef = A' * ((7 / 4 : ℝ) * (2 - 7 / 4)) - Wj1 * (7 / 4 : ℝ) ^ 2 := rfl
    rw [hC_def, hA'_eq, hA_def]
    nlinarith
  have hC_nn : 0 ≤ Ccoef := le_trans (by positivity) hC_ge
  have hdet : δ ^ 2 ≤ dW * Ccoef := by
    have hsq : δ ^ 2 = dW * ((7 / 4 : ℝ) ^ 2 * ((1 / 4 : ℝ) * tA)) := by
      have : δ = (7 / 4 : ℝ) * δt := rfl
      rw [this, mul_pow]
      have hsqt : δt ^ 2 = (1 / 4 : ℝ) * dW * tA :=
        Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num) hdW_nn) htA_nn)
      rw [hsqt]; ring
    rw [hsq]
    exact mul_le_mul_of_nonneg_left hC_ge hdW_nn
  have hquad := quad_nonneg hL hdW_nn hC_nn hδ_nn hdet (u - xStar) (g u)
  have hdesc := descent_step (h := 7 / 4) hf u
  have hsc := hf.star_convex u
  have hdist := dist_sq_step (h := 7 / 4) hL u xStar (g u)
  have hy_dist : (L / 2) * Wj1 * ‖y - xStar‖ ^ 2 =
      Wj1 * ((L / 2) * ‖u - xStar‖ ^ 2 - (7 / 4 : ℝ) * @inner ℝ E _ (g u) (u - xStar) +
        (7 / 4 : ℝ) ^ 2 / (2 * L) * ‖g u‖ ^ 2) := by
    have h1 : (L / 2) * Wj1 * ‖y - xStar‖ ^ 2 = Wj1 * ((L / 2) * ‖y - xStar‖ ^ 2) := by ring
    rw [h1]; exact congrArg (Wj1 * ·) hdist
  have h1 := mul_le_mul_of_nonneg_left hdesc hA'_nn
  have h2 := mul_le_mul_of_nonneg_left hsc (by linarith : 0 ≤ (7 / 4 : ℝ) * Wj1 + δ)
  have hident :
      (A * (f u - f xStar) + (L / 2) * Wj * ‖u - xStar‖ ^ 2) -
      (A' * (f y - f xStar) +
        Wj1 * ((L / 2) * ‖u - xStar‖ ^ 2 - (7 / 4 : ℝ) * @inner ℝ E _ (g u) (u - xStar) +
          (7 / 4 : ℝ) ^ 2 / (2 * L) * ‖g u‖ ^ 2)) =
      A' * (f u - f y - ((7 / 4 : ℝ) * (2 - 7 / 4) / (2 * L)) * ‖g u‖ ^ 2) +
      ((7 / 4 : ℝ) * Wj1 + δ) * (@inner ℝ E _ (g u) (u - xStar) - (f u - f xStar)) +
      ((L / 2) * dW * ‖u - xStar‖ ^ 2 - δ * @inner ℝ E _ (g u) (u - xStar) +
        (Ccoef / (2 * L)) * ‖g u‖ ^ 2) := by
    have hdW_def : dW = Wj - Wj1 := rfl
    have hC_def : Ccoef = A' * ((7 / 4 : ℝ) * (2 - 7 / 4)) - Wj1 * (7 / 4 : ℝ) ^ 2 := rfl
    rw [hC_def, hdW_def, hA'_eq]
    field_simp [hL.ne']; ring
  change A' * (f y - f xStar) + (L / 2) * Wj1 * ‖y - xStar‖ ^ 2 ≤
    A * (f u - f xStar) + (L / 2) * Wj * ‖u - xStar‖ ^ 2
  rw [hy_dist]
  have hy_eq : f u - f (u - ((7 / 4 : ℝ) / L) • g u) = f u - f y := rfl
  rw [hy_eq] at h1
  linarith

theorem theorem_A4 (N : ℕ) (hN : 41 ≤ N) (L : ℝ) (f : E → ℝ) (g : E → E) (xStar : E)
    (hf : SmoothStarConvexOn L f g xStar) (x0 : E) :
    f (gdIterate L g scFastStep x0 N) - f xStar ≤
      L * ‖x0 - xStar‖ ^ 2 / (((7 : ℝ) / 2 * (16 : ℝ) ^ ((1 : ℝ) / 15)) * ((N : ℝ) - 40)) := by
  have hL := hf.L_pos
  let x : ℕ → E := gdIterate L g scFastStep x0
  -- Phase 1: 6 warmup steps at h = 1 give Φ_warm(6) ≤ Φ_warm(0) with A_6 = 6, W_6 = 1
  let Φw : ℕ → ℝ := fun k => (k : ℝ) * (f (x k) - f xStar) + (L / 2) * ‖x k - xStar‖ ^ 2
  have hwarm_step : ∀ k < 6, Φw (k + 1) ≤ Φw k := by
    intro k hk
    have hfk : scFastStep k = 1 := by simp [scFastStep, hk]
    have hstep_x : x (k + 1) = x k - (1 / L) • g (x k) := by
      simp only [x, gdIterate, hfk]
    have hdesc := descent_step (h := 1) hf (x k)
    have hsc := hf.star_convex (x k)
    have hdist := dist_sq_step (h := 1) hL (x k) xStar (g (x k))
    simp only [Φw, hstep_x, Nat.cast_add, Nat.cast_one]
    rw [hdist]
    have hk1_nn : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hdesc hk1_nn
    have h2 : (1 * (2 - 1) / (2 * L)) * ‖g (x k)‖ ^ 2 = (1 / (2 * L)) * ‖g (x k)‖ ^ 2 := by ring
    rw [h2] at h1
    have h3 : (1 / (2 * L)) * ‖g (x k)‖ ^ 2 ≤ ((k : ℝ) + 1) * ((1 / (2 * L)) * ‖g (x k)‖ ^ 2) := by
      have : 0 ≤ (k : ℝ) * ((1 / (2 * L)) * ‖g (x k)‖ ^ 2) :=
        mul_nonneg (Nat.cast_nonneg k) (mul_nonneg (by positivity) (sq_nonneg _))
      linarith
    linarith
  have hwarm6 : Φw 6 ≤ Φw 0 := by
    have h01 := hwarm_step 0 (by omega)
    have h12 := hwarm_step 1 (by omega)
    have h23 := hwarm_step 2 (by omega)
    have h34 := hwarm_step 3 (by omega)
    have h45 := hwarm_step 4 (by omega)
    have h56 := hwarm_step 5 (by omega)
    linarith
  -- Phase 2: M = N - 6 steps at constant h = 7/4, using recA (1/4) M with A_{6+j} = 6 + (7/4) * recA (1/4) M j!
  set M : ℕ := N - 6
  have hM : 35 ≤ M := by omega
  have hMpos : 0 < M := by omega
  let A2 : ℕ → ℝ := fun j => 6 + (7 / 4 : ℝ) * recA (1 / 4) M j
  let Φ2 : ℕ → ℝ := fun j =>
    A2 j * (f (x (6 + j)) - f xStar) + (L / 2) * WDisc (1 / 4) M j * ‖x (6 + j) - xStar‖ ^ 2
  have hphase2_step : ∀ j < M, Φ2 (j + 1) ≤ Φ2 j := by
    intro j hj
    have hnotlt : ¬ (6 + j < 6) := by omega
    have hfj : scFastStep (6 + j) = 7 / 4 := by
      simp only [scFastStep, hnotlt, ↓reduceIte]
    have hstep_x : x (6 + (j + 1)) = x (6 + j) - ((7 / 4 : ℝ) / L) • g (x (6 + j)) := by
      have hidx : 6 + (j + 1) = (6 + j) + 1 := by omega
      rw [hidx]; simp only [x, gdIterate, hfj]
    change A2 (j + 1) * (f (x (6 + (j + 1))) - f xStar) +
        (L / 2) * WDisc (1 / 4) M (j + 1) * ‖x (6 + (j + 1)) - xStar‖ ^ 2 ≤
      A2 j * (f (x (6 + j)) - f xStar) +
        (L / 2) * WDisc (1 / 4) M j * ‖x (6 + j) - xStar‖ ^ 2
    rw [hstep_x]
    exact theorem_A4_phase2_step hf hMpos hj (x (6 + j))
  have htele2 : ∀ j ≤ M, Φ2 j ≤ Φ2 0 := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro hj; exact le_trans (hphase2_step j hj) (ih (Nat.le_of_succ_le hj))
  have hfinal2 := htele2 M le_rfl
  have hΦ2_0 : Φ2 0 = Φw 6 := by
    simp only [Φ2, Φw, A2, recA, WDisc, Nat.cast_zero, zero_div, add_zero]
    rw [WVar_zero (by norm_num)]; norm_num
  have hΦw_0 : Φw 0 = (L / 2) * ‖x0 - xStar‖ ^ 2 := by simp [Φw, x, gdIterate]
  have hidxN : 6 + M = N := by omega
  have hΦ2_M_lb : A2 M * (f (x N) - f xStar) ≤ Φ2 M := by
    simp only [Φ2, hidxN]
    have hWM : 0 ≤ WDisc (1 / 4) M M := WDisc_nonneg (by norm_num) (by norm_num) hMpos le_rfl
    have : 0 ≤ (L / 2) * WDisc (1 / 4) M M * ‖x N - xStar‖ ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hWM) (sq_nonneg _)
    linarith
  have hrec_lb : ((M : ℝ) - 34) * (16 : ℝ) ^ ((1 : ℝ) / 15) ≤ recA (1 / 4) M M := by
    have h := recA_final_ge (κ := 1 / 4) (c := 34) (N := M) (by norm_num) (by norm_num)
      (by norm_num) (by exact_mod_cast (by omega : 34 < M))
    norm_num at h
    exact h
  have hMcast : (M : ℝ) - 34 = (N : ℝ) - 40 := by
    have : (M : ℝ) = (N : ℝ) - 6 := by
      have : M + 6 = N := by omega
      have h2 : ((M + 6 : ℕ) : ℝ) = (N : ℝ) := congrArg Nat.cast this
      push_cast at h2; linarith
    linarith
  have hA2_lb : (7 / 4 : ℝ) * (((N : ℝ) - 40) * (16 : ℝ) ^ ((1 : ℝ) / 15)) ≤ A2 M := by
    simp only [A2]; rw [← hMcast]; linarith
  have hdenom_pos : 0 < ((7 : ℝ) / 2 * (16 : ℝ) ^ ((1 : ℝ) / 15)) * ((N : ℝ) - 40) := by
    have h1 : (0 : ℝ) < (N : ℝ) - 40 := by
      have : (40 : ℝ) < N := by exact_mod_cast (by omega : 40 < N)
      linarith
    have h2 : (0 : ℝ) < (16 : ℝ) ^ ((1 : ℝ) / 15) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  have hfg : 0 ≤ f (x N) - f xStar := sub_nonneg.mpr (hf.global_min (x N))
  rw [le_div_iff₀ hdenom_pos]
  have hcomb : ((7 / 4 : ℝ) * (((N : ℝ) - 40) * (16 : ℝ) ^ ((1 : ℝ) / 15))) * (f (x N) - f xStar) ≤
      (L / 2) * ‖x0 - xStar‖ ^ 2 := by
    calc
      ((7 / 4 : ℝ) * (((N : ℝ) - 40) * (16 : ℝ) ^ ((1 : ℝ) / 15))) * (f (x N) - f xStar)
          ≤ A2 M * (f (x N) - f xStar) := mul_le_mul_of_nonneg_right hA2_lb hfg
      _ ≤ Φ2 M := hΦ2_M_lb
      _ ≤ Φ2 0 := hfinal2
      _ = Φw 6 := hΦ2_0
      _ ≤ Φw 0 := hwarm6
      _ = (L / 2) * ‖x0 - xStar‖ ^ 2 := hΦw_0
  linarith

end Solution.LyapunovProofs
