import Pep.EG.Challenge
import Pep.EG.Solution.Schedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Solution.Potential

open Challenge Solution.Schedule

local notation "ip" => @inner ℝ _ _

/-- Pure-scalar zero-slack (`rank(S) = 0`) polynomial identity underlying the 1-step
    Extragradient potential descent in Case 2 (`Wkp1 * (1 - g²) ≤ tau * g²`).
    Variables represent:
      `d2 = L² ‖x_k - x*‖²`, `u2 = ‖F(x_k)‖²`, `v2 = ‖F(y_k)‖²`, `w2 = ‖F(x_{k+1})‖²`,
      `du = L ⟨x_k - x*, F(x_k)⟩`, `dv = L ⟨x_k - x*, F(y_k)⟩`,
      `uv = ⟨F(x_k), F(y_k)⟩`, `vw = ⟨F(y_k), F(x_{k+1})⟩`. -/
lemma eg_one_step_scalar_identity (g tau Wkp1 d2 u2 v2 w2 _du dv uv vw : ℝ) (hgne : g ≠ 0) :
    let Wk := Wkp1 * (1 - g ^ 2 + g ^ 4) - tau * g ^ 2 * (1 - g ^ 2)
    (Wk * u2 + tau * d2) - (Wkp1 * w2 + tau * (d2 - 2 * g * dv + g ^ 2 * v2)) =
    (2 * tau * g) * (dv - g * uv) +
    (2 * Wkp1 / g) * (g * (uv - vw)) +
    Wkp1 * (g ^ 2 * (v2 - 2 * uv + u2) - (v2 - 2 * vw + w2)) +
    (tau * g ^ 2 - Wkp1 * (1 - g ^ 2)) * (g ^ 2 * u2 - (u2 - 2 * uv + v2)) := by
  dsimp only
  field_simp [hgne]
  ring

/-- Universal 1-step zero-slack Extragradient potential descent on any real inner product space `E`:
    whenever `0 < g`, `0 < tau`, `0 ≤ Wkp1`, and `Wkp1 * (1 - g²) ≤ tau * g²`, setting
    `Wk = Wkp1 * (1 - g² + g⁴) - tau * g² * (1 - g²)` gives
    `Wkp1 * ‖F(x_{k+1})‖² + tau * L² * ‖x_{k+1} - x*‖² ≤ Wk * ‖F(x_k)‖² + tau * L² * ‖x_k - x*‖²`. -/
lemma eg_one_step_potential {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {F : E → E} (hF : MonotoneLipschitzOn L F) {xStar : E} (hzero : F xStar = 0)
    {g tau Wkp1 : ℝ} (hg : 0 < g) (htau : 0 < tau) (hWkp1 : 0 ≤ Wkp1)
    (hcase2 : Wkp1 * (1 - g ^ 2) ≤ tau * g ^ 2) (xk : E) :
    let yk := xk - (g / L) • F xk
    let xkp1 := xk - (g / L) • F yk
    let Wk := Wkp1 * (1 - g ^ 2 + g ^ 4) - tau * g ^ 2 * (1 - g ^ 2)
    Wkp1 * ‖F xkp1‖ ^ 2 + tau * L ^ 2 * ‖xkp1 - xStar‖ ^ 2 ≤
      Wk * ‖F xk‖ ^ 2 + tau * L ^ 2 * ‖xk - xStar‖ ^ 2 := by
  dsimp only
  have hL : 0 < L := hF.L_pos
  have hLne : L ≠ 0 := ne_of_gt hL
  have hgne : g ≠ 0 := ne_of_gt hg
  set yk : E := xk - (g / L) • F xk
  set xkp1 : E := xk - (g / L) • F yk
  set dx : E := xk - xStar
  set u : E := F xk
  set v : E := F yk
  set w : E := F xkp1
  -- The 4 local inequalities from monotonicity and L-Lipschitzness:
  -- (1) L * ⟨F(yk), yk - x*⟩ ≥ 0
  have hmon_y : 0 ≤ L * ip v dx - g * ip u v := by
    have h1 := hF.monotone yk xStar
    rw [hzero, sub_zero] at h1
    have hdy : yk - xStar = dx - (g / L) • u := by simp only [yk, dx, u]; abel
    rw [hdy, inner_sub_right, inner_smul_right] at h1
    change 0 ≤ ip v dx - (g / L) * ip v u at h1
    rw [real_inner_comm u v] at h1
    have h2 : 0 ≤ L * (ip v dx - (g / L) * ip u v) := mul_nonneg (le_of_lt hL) h1
    have hrew : L * (ip v dx - (g / L) * ip u v) = L * ip v dx - g * ip u v := by
      field_simp [hLne]
    linarith
  -- (2) L * ⟨F(xk) - F(xkp1), xk - xkp1⟩ ≥ 0
  have hmon_x : 0 ≤ g * (ip u v - ip v w) := by
    have h1 := hF.monotone xk xkp1
    have hdxk : xk - xkp1 = (g / L) • v := by simp only [xkp1, v]; abel
    rw [hdxk, inner_smul_right, inner_sub_left] at h1
    change 0 ≤ (g / L) * (ip u v - ip w v) at h1
    rw [real_inner_comm v w] at h1
    have h2 : 0 ≤ L * ((g / L) * (ip u v - ip v w)) := mul_nonneg (le_of_lt hL) h1
    have hrew : L * ((g / L) * (ip u v - ip v w)) = g * (ip u v - ip v w) := by
      field_simp [hLne]
    linarith
  -- (3) L² ‖yk - xkp1‖² - ‖F(yk) - F(xkp1)‖² ≥ 0
  have hlip_y : 0 ≤ g ^ 2 * (‖v‖ ^ 2 - 2 * ip u v + ‖u‖ ^ 2) - (‖v‖ ^ 2 - 2 * ip v w + ‖w‖ ^ 2) := by
    have h1 := hF.lipschitz yk xkp1
    have hdyx : yk - xkp1 = (g / L) • (v - u) := by
      simp only [yk, xkp1, u, v, smul_sub]; abel
    rw [hdyx, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hg hL), mul_pow,
        norm_sub_sq_real v u, norm_sub_sq_real v w, real_inner_comm u v] at h1
    have hrew : L ^ 2 * ((g / L) ^ 2 * (‖v‖ ^ 2 - 2 * ip u v + ‖u‖ ^ 2)) =
        g ^ 2 * (‖v‖ ^ 2 - 2 * ip u v + ‖u‖ ^ 2) := by field_simp [hLne]
    rw [hrew] at h1
    linarith
  -- (4) L² ‖xk - yk‖² - ‖F(xk) - F(yk)‖² ≥ 0
  have hlip_x : 0 ≤ g ^ 2 * ‖u‖ ^ 2 - (‖u‖ ^ 2 - 2 * ip u v + ‖v‖ ^ 2) := by
    have h1 := hF.lipschitz xk yk
    have hdxy : xk - yk = (g / L) • u := by simp only [yk, u]; abel
    rw [hdxy, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hg hL), mul_pow,
        norm_sub_sq_real u v] at h1
    have hrew : L ^ 2 * ((g / L) ^ 2 * ‖u‖ ^ 2) = g ^ 2 * ‖u‖ ^ 2 := by field_simp [hLne]
    rw [hrew] at h1
    linarith
  -- Expand L² ‖xkp1 - x*‖²:
  have hnorm_next : L ^ 2 * ‖xkp1 - xStar‖ ^ 2 =
      L ^ 2 * ‖dx‖ ^ 2 - 2 * g * (L * ip v dx) + g ^ 2 * ‖v‖ ^ 2 := by
    have hdn : xkp1 - xStar = dx - (g / L) • v := by simp only [xkp1, dx, v]; abel
    rw [hdn, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hg hL),
        mul_pow, inner_smul_right, real_inner_comm v dx]
    field_simp [hLne]
  have hsum_nn :
      0 ≤ (2 * tau * g) * (L * ip v dx - g * ip u v) +
          (2 * Wkp1 / g) * (g * (ip u v - ip v w)) +
          Wkp1 * (g ^ 2 * (‖v‖ ^ 2 - 2 * ip u v + ‖u‖ ^ 2) - (‖v‖ ^ 2 - 2 * ip v w + ‖w‖ ^ 2)) +
          (tau * g ^ 2 - Wkp1 * (1 - g ^ 2)) * (g ^ 2 * ‖u‖ ^ 2 - (‖u‖ ^ 2 - 2 * ip u v + ‖v‖ ^ 2)) := by
    have t1 := mul_nonneg (by positivity : 0 ≤ 2 * tau * g) hmon_y
    have t2 := mul_nonneg (by positivity : 0 ≤ 2 * Wkp1 / g) hmon_x
    have t3 := mul_nonneg hWkp1 hlip_y
    have t4 := mul_nonneg (by linarith : 0 ≤ tau * g ^ 2 - Wkp1 * (1 - g ^ 2)) hlip_x
    linarith
  have hid := eg_one_step_scalar_identity g tau Wkp1
    (L ^ 2 * ‖dx‖ ^ 2) (‖u‖ ^ 2) (‖v‖ ^ 2) (‖w‖ ^ 2)
    (L * ip u dx) (L * ip v dx) (ip u v) (ip v w) hgne
  rw [← hid] at hsum_nn
  rw [mul_assoc tau (L ^ 2) (‖xkp1 - xStar‖ ^ 2), hnorm_next]
  linarith

/-- Universal all-`N` exact upper bound for the increasing-stepsize Extragradient schedule
    `g_k = egStep k` on any real inner product space `E`:
    `‖F(x_N)‖² ≤ egRate N * L² * ‖x_0 - x*‖²`. -/
theorem eg_increasing_upper_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : ℕ) (_hN : 1 ≤ N) (L : ℝ) (F : E → E) (hF : MonotoneLipschitzOn L F)
    (x0 xStar : E) (hzero : F xStar = 0) :
    ‖F (egIterate L F egStep x0 N)‖ ^ 2 ≤ egRate N * L ^ 2 * ‖x0 - xStar‖ ^ 2 := by
  set tau : ℝ := egRate N
  have htau : 0 < tau := egRate_pos N
  let W : ℕ → ℝ := fun k => tau * (1 / egRate k - 1)
  have htele : ∀ k : ℕ, k ≤ N →
      W k * ‖F (egIterate L F egStep x0 k)‖ ^ 2 +
        tau * L ^ 2 * ‖egIterate L F egStep x0 k - xStar‖ ^ 2 ≤
      tau * L ^ 2 * ‖x0 - xStar‖ ^ 2 := by
    intro k hk
    induction k with
    | zero =>
      simp only [W, egRate, egIterate]
      norm_num
    | succ k ih =>
      have hkN : k + 1 ≤ N := hk
      have hPk_pos : 0 < egRate k := egRate_pos k
      have hPkp1_pos : 0 < egRate (k + 1) := egRate_pos (k + 1)
      have hPkp1_le1 : egRate (k + 1) ≤ 1 := egRate_le_one (k + 1)
      have hWkp1_nn : 0 ≤ W (k + 1) := by
        simp only [W]
        have h1 : 1 ≤ 1 / egRate (k + 1) := by
          rw [le_div_iff₀ hPkp1_pos]; linarith
        exact mul_nonneg (le_of_lt htau) (by linarith)
      have hg_pos : 0 < egStep k := egStep_pos k
      have hg_sq : (egStep k) ^ 2 = egStepSq k := egStep_sq k
      have hcase2 : W (k + 1) * (1 - (egStep k) ^ 2) ≤ tau * (egStep k) ^ 2 := by
        rw [hg_sq]
        simp only [W]
        have hvalid := egStepSq_case2_valid k
        have hdiv : (1 - egStepSq k) / egRate (k + 1) ≤ 1 := by
          rw [div_le_iff₀ hPkp1_pos]; linarith
        have hrew : tau * (1 / egRate (k + 1) - 1) * (1 - egStepSq k) =
            tau * ((1 - egStepSq k) / egRate (k + 1) - 1 + egStepSq k) := by ring
        rw [hrew]
        nlinarith
      have hWk_eq : W k = W (k + 1) * (1 - (egStep k) ^ 2 + (egStep k) ^ 4) -
          tau * (egStep k) ^ 2 * (1 - (egStep k) ^ 2) := by
        have h4 : (egStep k) ^ 4 = (egStepSq k) ^ 2 := by
          calc (egStep k) ^ 4 = ((egStep k) ^ 2) ^ 2 := by ring
            _ = (egStepSq k) ^ 2 := by rw [hg_sq]
        rw [hg_sq, h4]
        simp only [W]
        have hmul := egRate_mul_rec k
        have hpne : egRate k ≠ 0 := ne_of_gt hPk_pos
        have hqne : egRate (k + 1) ≠ 0 := ne_of_gt hPkp1_pos
        field_simp [hpne, hqne]
        nlinarith [hmul]
      have hstep := eg_one_step_potential hF hzero hg_pos htau hWkp1_nn hcase2
        (egIterate L F egStep x0 k)
      dsimp only at hstep
      rw [← hWk_eq] at hstep
      exact le_trans hstep (ih (by omega))
  have hfinal := htele N le_rfl
  have hWN : W N = 1 - tau := by
    simp only [W, tau]
    have hne : egRate N ≠ 0 := ne_of_gt htau
    field_simp [hne]
  rw [hWN] at hfinal
  have hlipN := hF.lipschitz (egIterate L F egStep x0 N) xStar
  rw [hzero, sub_zero] at hlipN
  have hcombine : ‖F (egIterate L F egStep x0 N)‖ ^ 2 ≤
      (1 - tau) * ‖F (egIterate L F egStep x0 N)‖ ^ 2 +
        tau * L ^ 2 * ‖egIterate L F egStep x0 N - xStar‖ ^ 2 := by
    nlinarith
  exact le_trans hcombine hfinal

/-- Exact `N = 3` constant-stepsize Plastic-Constant upper bound:
    for any `γp > 0` solving `γp³ + γp² = 1` (the reciprocal plastic constant `1/ψ ≈ 0.754878`),
    3 steps of constant-stepsize Extragradient achieve `‖F(x_3)‖² ≤ γp³ L² ‖x_0 - x*‖²`. -/
theorem eg_plastic_n3_upper_bound {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γp : ℝ} (hγ0 : 0 < γp) (hγeq : γp ^ 3 + γp ^ 2 = 1)
    (L : ℝ) (F : E → E) (hF : MonotoneLipschitzOn L F)
    (x0 xStar : E) (hzero : F xStar = 0) :
    ‖F (egIterate L F (fun _ => γp) x0 3)‖ ^ 2 ≤ γp ^ 3 * L ^ 2 * ‖x0 - xStar‖ ^ 2 := by
  have hγ1 : γp < 1 := by
    by_contra hge
    push Not at hge
    have h2 : (1 : ℝ) ≤ γp ^ 2 := by nlinarith
    have h3 : (1 : ℝ) ≤ γp ^ 3 := by nlinarith
    linarith
  set tau : ℝ := γp ^ 3
  have htau : 0 < tau := by positivity
  -- Algebraic magic of the plastic constant: 1 - γp² = γp³, 1 - γp² + γp⁴ = γp!
  have h_alpha : 1 - γp ^ 2 + γp ^ 4 = γp := by nlinarith
  set W3 : ℝ := 1 - γp ^ 3
  set W2 : ℝ := γp - γp ^ 3
  set W1 : ℝ := γp ^ 2 - γp ^ 3
  have hW3_nn : 0 ≤ W3 := by simp only [W3]; nlinarith
  have hW2_nn : 0 ≤ W2 := by simp only [W2]; nlinarith
  have hW1_nn : 0 ≤ W1 := by simp only [W1]; nlinarith
  have hc3 : W3 * (1 - γp ^ 2) ≤ tau * γp ^ 2 := by simp only [W3, tau]; nlinarith
  have hc2 : W2 * (1 - γp ^ 2) ≤ tau * γp ^ 2 := by simp only [W2, tau]; nlinarith
  have hc1 : W1 * (1 - γp ^ 2) ≤ tau * γp ^ 2 := by simp only [W1, tau]; nlinarith
  have hr2 : W2 = W3 * (1 - γp ^ 2 + γp ^ 4) - tau * γp ^ 2 * (1 - γp ^ 2) := by
    simp only [W2, W3, tau]; rw [h_alpha]; nlinarith
  have hr1 : W1 = W2 * (1 - γp ^ 2 + γp ^ 4) - tau * γp ^ 2 * (1 - γp ^ 2) := by
    simp only [W1, W2, tau]; rw [h_alpha]; nlinarith
  have hr0 : (0 : ℝ) = W1 * (1 - γp ^ 2 + γp ^ 4) - tau * γp ^ 2 * (1 - γp ^ 2) := by
    simp only [W1, tau]; rw [h_alpha]; nlinarith
  set x1 := egIterate L F (fun _ => γp) x0 1
  set x2 := egIterate L F (fun _ => γp) x0 2
  set x3 := egIterate L F (fun _ => γp) x0 3
  have hs0 := eg_one_step_potential hF hzero hγ0 htau hW1_nn hc1 x0
  dsimp only at hs0
  rw [← hr0] at hs0
  have hs1 := eg_one_step_potential hF hzero hγ0 htau hW2_nn hc2 x1
  dsimp only at hs1
  rw [← hr1] at hs1
  have hs2 := eg_one_step_potential hF hzero hγ0 htau hW3_nn hc3 x2
  dsimp only at hs2
  rw [← hr2] at hs2
  have hchain : W3 * ‖F x3‖ ^ 2 + tau * L ^ 2 * ‖x3 - xStar‖ ^ 2 ≤ tau * L ^ 2 * ‖x0 - xStar‖ ^ 2 := by
    have h0' : W1 * ‖F x1‖ ^ 2 + tau * L ^ 2 * ‖x1 - xStar‖ ^ 2 ≤ tau * L ^ 2 * ‖x0 - xStar‖ ^ 2 := by
      simpa [x1, egIterate] using hs0
    have h1' : W2 * ‖F x2‖ ^ 2 + tau * L ^ 2 * ‖x2 - xStar‖ ^ 2 ≤
        W1 * ‖F x1‖ ^ 2 + tau * L ^ 2 * ‖x1 - xStar‖ ^ 2 := by
      simpa [x2, x1, egIterate] using hs1
    have h2' : W3 * ‖F x3‖ ^ 2 + tau * L ^ 2 * ‖x3 - xStar‖ ^ 2 ≤
        W2 * ‖F x2‖ ^ 2 + tau * L ^ 2 * ‖x2 - xStar‖ ^ 2 := by
      simpa [x3, x2, egIterate] using hs2
    linarith
  have hlip3 := hF.lipschitz x3 xStar
  rw [hzero, sub_zero] at hlip3
  have hcomb : ‖F x3‖ ^ 2 ≤ W3 * ‖F x3‖ ^ 2 + tau * L ^ 2 * ‖x3 - xStar‖ ^ 2 := by
    simp only [W3, tau]; nlinarith
  exact le_trans hcomb hchain

end Solution.Potential
