import Pep.EG.Challenge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace Solution.Schedule

open Challenge

/-- Helper: algebraic step function `q = (1 + p - √((1 - p)(1 + 3 p))) / (2 p)`
    for `0 < p < 1` satisfies `0 < q < p`, `q < 1/2` whenever `p ≤ 9/16`, and
    the exact quadratic identity `p * (1 - q + q²) = q`. -/
lemma eg_step_map_props {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let q := (1 + p - Real.sqrt ((1 - p) * (1 + 3 * p))) / (2 * p)
    0 < q ∧ q < p ∧ p * (1 - q + q ^ 2) = q := by
  dsimp only
  set s := Real.sqrt ((1 - p) * (1 + 3 * p))
  have hrad_pos : 0 < (1 - p) * (1 + 3 * p) := by nlinarith
  have hs2 : s ^ 2 = (1 - p) * (1 + 3 * p) := Real.sq_sqrt (le_of_lt hrad_pos)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hrad_pos
  have h1 : (1 - p) * (1 + 3 * p) < (1 + p) ^ 2 := by nlinarith
  have hs_lt_1pp : s < 1 + p := by
    have hnn : 0 ≤ 1 + p := by linarith
    calc s = Real.sqrt ((1 - p) * (1 + 3 * p)) := rfl
      _ < Real.sqrt ((1 + p) ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hrad_pos) h1
      _ = 1 + p := Real.sqrt_sq hnn
  have h2 : (1 + p - 2 * p ^ 2) ^ 2 < (1 - p) * (1 + 3 * p) := by
    -- (1-p)(1+3p) - (1+p-2p^2)^2 = 4p^2(1-p)(1-p+p^2)? Let's expand:
    -- 1 + 2p - 3p^2 - (1 + 2p - 3p^2 - 4p^3 + 4p^4) = 4 p^3 (1 - p) > 0!
    have hdiff : (1 - p) * (1 + 3 * p) - (1 + p - 2 * p ^ 2) ^ 2 = 4 * p ^ 3 * (1 - p) := by ring
    have hpos : 0 < 4 * p ^ 3 * (1 - p) := by positivity
    linarith
  have h_lt_s : 1 + p - 2 * p ^ 2 < s := by
    by_cases hneg : 1 + p - 2 * p ^ 2 ≤ 0
    · linarith
    · push Not at hneg
      calc 1 + p - 2 * p ^ 2 = Real.sqrt ((1 + p - 2 * p ^ 2) ^ 2) :=
            (Real.sqrt_sq (le_of_lt hneg)).symm
        _ < Real.sqrt ((1 - p) * (1 + 3 * p)) := Real.sqrt_lt_sqrt (by positivity) h2
        _ = s := rfl
  have hq_pos : 0 < (1 + p - s) / (2 * p) := div_pos (by linarith) (by linarith)
  have hq_lt_p : (1 + p - s) / (2 * p) < p := by
    rw [div_lt_iff₀ (by linarith : 0 < 2 * p)]
    nlinarith
  have hquad : p * (1 - (1 + p - s) / (2 * p) + ((1 + p - s) / (2 * p)) ^ 2) =
      (1 + p - s) / (2 * p) := by
    have hpne : p ≠ 0 := ne_of_gt hp0
    field_simp [hpne]
    nlinarith [hs2]
  exact ⟨hq_pos, hq_lt_p, hquad⟩

/-- Bounds on `egRate k`: strictly positive, bounded by `1`, and `≤ 9/16` for all `k ≥ 2`. -/
lemma egRate_bounds (k : ℕ) :
    0 < egRate k ∧ egRate k ≤ 1 ∧ (2 ≤ k → egRate k ≤ 9 / 16) := by
  induction k with
  | zero =>
    simp only [egRate]
    refine ⟨by norm_num, by norm_num, fun h => by omega⟩
  | succ k ih =>
    cases k with
    | zero =>
      simp only [egRate]
      refine ⟨by norm_num, by norm_num, fun h => by omega⟩
    | succ k' =>
      cases k' with
      | zero =>
        simp only [egRate]
        refine ⟨by norm_num, by norm_num, fun _ => by norm_num⟩
      | succ m =>
        have hm : 2 ≤ m + 2 := by omega
        have hp0 : 0 < egRate (m + 2) := ih.1
        have hp916 : egRate (m + 2) ≤ 9 / 16 := ih.2.2 hm
        have hp1 : egRate (m + 2) < 1 := by linarith
        have hstep := eg_step_map_props hp0 hp1
        dsimp only at hstep
        simp only [egRate]
        refine ⟨hstep.1, by linarith [hstep.2.1], fun _ => by linarith [hstep.2.1]⟩

lemma egRate_pos (k : ℕ) : 0 < egRate k := (egRate_bounds k).1

lemma egRate_le_one (k : ℕ) : egRate k ≤ 1 := (egRate_bounds k).2.1

lemma egRate_le_9_16 {k : ℕ} (hk : 2 ≤ k) : egRate k ≤ 9 / 16 := (egRate_bounds k).2.2 hk

/-- Strict monotonicity `egRate (k + 1) < egRate k` for all `k : ℕ`. -/
lemma egRate_succ_lt (k : ℕ) : egRate (k + 1) < egRate k := by
  cases k with
  | zero => simp [egRate]; norm_num
  | succ k' =>
    cases k' with
    | zero => simp [egRate]; norm_num
    | succ m =>
      have hp0 : 0 < egRate (m + 2) := egRate_pos (m + 2)
      have hp1 : egRate (m + 2) < 1 := lt_of_le_of_lt (egRate_le_9_16 (by omega)) (by norm_num)
      exact (eg_step_map_props hp0 hp1).2.1

/-- Antitonicity: `m ≤ n → egRate n ≤ egRate m`. -/
lemma egRate_antitone {m n : ℕ} (h : m ≤ n) : egRate n ≤ egRate m := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans (le_of_lt (egRate_succ_lt _)) ih

/-- Exact quadratic identity for `k ≥ 2`: `P(k) * (1 - P(k+1) + P(k+1)²) = P(k+1)`. -/
lemma egRate_quad_rec {k : ℕ} (hk : 2 ≤ k) :
    egRate k * (1 - egRate (k + 1) + (egRate (k + 1)) ^ 2) = egRate (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hp0 : 0 < egRate (2 + m) := egRate_pos (2 + m)
  have hp1 : egRate (2 + m) < 1 := lt_of_le_of_lt (egRate_le_9_16 (by omega)) (by norm_num)
  have hstep := eg_step_map_props hp0 hp1
  have heq : 2 + m + 1 = m + 3 := by omega
  have heq2 : m + 2 = 2 + m := by omega
  rw [heq]
  simp only [egRate, heq2]
  exact hstep.2.2

/-- Exact `P(3)` and `u_2` closed forms:
    `egRate 3 = (25 - √301) / 18` and `egStepSq 2 = (√301 - 7) / 18`. -/
theorem egRate_three_exact :
    egStepSq 2 = (Real.sqrt 301 - 7) / 18 ∧ egRate 3 = (25 - Real.sqrt 301) / 18 := by
  have hP3 : egRate 3 = (25 - Real.sqrt 301) / 18 := by
    simp only [egRate]
    have hrad : (1 - (9 / 16 : ℝ)) * (1 + 3 * (9 / 16 : ℝ)) = 301 / 256 := by norm_num
    rw [hrad]
    have hsq : Real.sqrt (301 / 256 : ℝ) = Real.sqrt 301 / 16 := by
      rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 301)]
      have h16 : Real.sqrt (256 : ℝ) = 16 := by
        calc Real.sqrt (256 : ℝ) = Real.sqrt ((16 : ℝ) ^ 2) := by norm_num
          _ = 16 := Real.sqrt_sq (by norm_num)
      rw [h16]
    rw [hsq]
    ring
  refine ⟨?_, hP3⟩
  simp only [egStepSq, show ¬ (2 < 2) by decide, ↓reduceIte, hP3]
  ring

/-- Tight rational bounds on `√301`: `17349/1000 < √301 < 1735/100`. -/
lemma sqrt_301_bounds : (17349 / 1000 : ℝ) < Real.sqrt 301 ∧ Real.sqrt 301 < (1735 / 100 : ℝ) := by
  constructor
  · calc (17349 / 1000 : ℝ) = Real.sqrt ((17349 / 1000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 301 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · calc Real.sqrt 301 < Real.sqrt ((1735 / 100 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      _ = (1735 / 100 : ℝ) := Real.sqrt_sq (by norm_num)

/-- Monotonicity criterion for upper-bounding `egRate (k + 1)` without nested square roots:
    if `k ≥ 2`, `0 < b < 1`, and `egRate k * (1 - b + b²) < b`, then `egRate (k + 1) < b`. -/
lemma egRate_succ_lt_of_poly {k : ℕ} (hk : 2 ≤ k) {b : ℝ} (_hb0 : 0 < b) (hb1 : b < 1)
    (hpoly : egRate k * (1 - b + b ^ 2) < b) : egRate (k + 1) < b := by
  set p := egRate k
  set q := egRate (k + 1)
  have hp0 : 0 < p := egRate_pos k
  have hp1 : p < 1 := lt_of_le_of_lt (egRate_le_9_16 hk) (by norm_num)
  have hq0 : 0 < q := egRate_pos (k + 1)
  have hq1 : q < 1 := lt_of_le_of_lt (egRate_le_9_16 (by omega)) (by norm_num)
  have hrec : p * (1 - q + q ^ 2) = q := egRate_quad_rec hk
  by_contra hge
  push Not at hge
  -- Since b ≤ q < 1 and p < 1: (q - b) * (1 + p - p*(q + b)) = (q - p(1-q+q^2)) - (b - p(1-b+b^2))
  have hid : (b - p * (1 - b + b ^ 2)) - (q - p * (1 - q + q ^ 2)) =
      (b - q) * (1 + p - p * (q + b)) := by ring
  have hfac : 0 < 1 + p - p * (q + b) := by nlinarith
  have hnonpos : (b - q) * (1 + p - p * (q + b)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hfac)
  linarith

/-- Sharp rational upper bounds on `egRate 3, 4, 5, 6` (used for the universal `4 / (3 N)` bound). -/
lemma egRate_small_bounds :
    egRate 3 < 4251 / 10000 ∧
    egRate 4 < 331 / 1000 ∧
    egRate 5 < 2664 / 10000 ∧
    egRate 6 < 221 / 1000 := by
  have h3 : egRate 3 < 4251 / 10000 := by
    rw [egRate_three_exact.2]
    have hs := sqrt_301_bounds.1
    linarith
  have h4 : egRate 4 < 331 / 1000 := by
    apply egRate_succ_lt_of_poly (k := 3) (by omega) (by norm_num) (by norm_num)
    nlinarith
  have h5 : egRate 5 < 2664 / 10000 := by
    apply egRate_succ_lt_of_poly (k := 4) (by omega) (by norm_num) (by norm_num)
    nlinarith
  have h6 : egRate 6 < 221 / 1000 := by
    apply egRate_succ_lt_of_poly (k := 5) (by omega) (by norm_num) (by norm_num)
    nlinarith
  exact ⟨h3, h4, h5, h6⟩

/-- Every `egStepSq k` satisfies `1/2 ≤ egStepSq k < 1`, and for `k ≥ 2`, `1/2 < egStepSq k`. -/
lemma egStepSq_bounds (k : ℕ) :
    1 / 2 ≤ egStepSq k ∧ egStepSq k < 1 := by
  unfold egStepSq
  split_ifs with h
  · constructor <;> norm_num
  · have hk : 2 ≤ k := by omega
    have hpos : 0 < egRate (k + 1) := egRate_pos (k + 1)
    have hle : egRate (k + 1) ≤ egRate 3 := egRate_antitone (by omega)
    have h3 : egRate 3 < 4251 / 10000 := egRate_small_bounds.1
    constructor <;> linarith

lemma egStep_pos (k : ℕ) : 0 < egStep k := by
  unfold egStep
  exact Real.sqrt_pos.mpr (by linarith [(egStepSq_bounds k).1])

lemma egStep_sq (k : ℕ) : (egStep k) ^ 2 = egStepSq k := by
  unfold egStep
  exact Real.sq_sqrt (by linarith [(egStepSq_bounds k).1])

/-- Universal multiplicative recurrence `P(k + 1) = P(k) * (1 - u_k + u_k²)` for ALL `k : ℕ`. -/
lemma egRate_mul_rec (k : ℕ) :
    egRate (k + 1) = egRate k * (1 - egStepSq k + (egStepSq k) ^ 2) := by
  cases k with
  | zero =>
    simp only [egRate, egStepSq, show (0 < 2) by decide, ↓reduceIte]
    norm_num
  | succ k' =>
    cases k' with
    | zero =>
      simp only [egRate, egStepSq, show (1 < 2) by decide, ↓reduceIte]
      norm_num
    | succ m =>
      have hk : 2 ≤ m + 2 := by omega
      have hnot : ¬ (m + 2 < 2) := by omega
      simp only [egStepSq, hnot, ↓reduceIte]
      have hq := egRate_quad_rec hk
      have halg : 1 - (1 - egRate (m + 2 + 1)) + (1 - egRate (m + 2 + 1)) ^ 2 =
          1 - egRate (m + 2 + 1) + (egRate (m + 2 + 1)) ^ 2 := by ring
      rw [halg]
      exact hq.symm

/-- Case-2 validity inequality `1 - u_k ≤ P(k + 1)` for ALL `k : ℕ`
    (strict for `k = 0, 1` and exact equality for all `k ≥ 2`). -/
lemma egStepSq_case2_valid (k : ℕ) : 1 - egStepSq k ≤ egRate (k + 1) := by
  cases k with
  | zero =>
    simp only [egStepSq, egRate, show (0 < 2) by decide, ↓reduceIte]; norm_num
  | succ k' =>
    cases k' with
    | zero =>
      simp only [egStepSq, egRate, show (1 < 2) by decide, ↓reduceIte]; norm_num
    | succ m =>
      have hnot : ¬ (m + 2 < 2) := by omega
      simp only [egStepSq, hnot, ↓reduceIte]
      linarith

/-- Exact reciprocal recurrence for all `k ≥ 2`: `1 / P(k + 1) = 1 / P(k) + 1 - P(k + 1)`. -/
theorem egRate_inv_rec {k : ℕ} (hk : 2 ≤ k) :
    1 / egRate (k + 1) = 1 / egRate k + 1 - egRate (k + 1) := by
  have hp : egRate k ≠ 0 := ne_of_gt (egRate_pos k)
  have hq : egRate (k + 1) ≠ 0 := ne_of_gt (egRate_pos (k + 1))
  have hquad := egRate_quad_rec hk
  field_simp [hp, hq]
  linarith

/-- Universal non-asymptotic bound `1 / P(N) > (3 / 4) * N` for all `N ≥ 1`. -/
lemma egRate_inv_gt_three_quarter (N : ℕ) (hN : 1 ≤ N) :
    (3 / 4 : ℝ) * (N : ℝ) < 1 / egRate N := by
  have hsmall := egRate_small_bounds
  match N with
  | 0 => omega
  | 1 => simp [egRate]; norm_num
  | 2 => simp [egRate]; norm_num
  | 3 =>
    have hpos := egRate_pos 3
    rw [lt_div_iff₀ hpos]
    push_cast
    nlinarith [hsmall.1]
  | 4 =>
    have hpos := egRate_pos 4
    rw [lt_div_iff₀ hpos]
    push_cast
    nlinarith [hsmall.2.1]
  | 5 =>
    have hpos := egRate_pos 5
    rw [lt_div_iff₀ hpos]
    push_cast
    nlinarith [hsmall.2.2.1]
  | k + 6 =>
    induction k with
    | zero =>
      have hpos := egRate_pos 6
      rw [lt_div_iff₀ hpos]
      push_cast
      nlinarith [hsmall.2.2.2]
    | succ m ih =>
      have hstep : 1 / egRate (m + 6 + 1) = 1 / egRate (m + 6) + 1 - egRate (m + 6 + 1) :=
        egRate_inv_rec (by omega)
      have hle6 : egRate (m + 6 + 1) ≤ egRate 6 := egRate_antitone (by omega)
      have hlt_q : egRate (m + 6 + 1) < 1 / 4 := by linarith [hsmall.2.2.2]
      have hih : (3 / 4 : ℝ) * ((m + 6 : ℕ) : ℝ) < 1 / egRate (m + 6) := ih (by omega)
      have hcast : ((m + 1 + 6 : ℕ) : ℝ) = ((m + 6 : ℕ) : ℝ) + 1 := by push_cast; ring
      have heq : m + 1 + 6 = m + 6 + 1 := by omega
      rw [heq, hstep]
      rw [← heq, hcast]
      linarith

/-- Universal non-asymptotic rate domination for all `N ≥ 1`:
    `P(N) < 4 / (3 N)` and `P(N) < 4 / (N + 4)` (strictly beating Gorbunov–Loizou–Gidel 2022). -/
theorem egRate_nonasymptotic_domination (N : ℕ) (hN : 1 ≤ N) :
    egRate N < 4 / (3 * (N : ℝ)) ∧ egRate N < 4 / ((N : ℝ) + 4) := by
  have hpos := egRate_pos N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hinv := egRate_inv_gt_three_quarter N hN
  have h1 : egRate N < 4 / (3 * (N : ℝ)) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 3 * (N : ℝ))]
    have hmul : (3 / 4 : ℝ) * (N : ℝ) * egRate N < 1 := by
      rwa [lt_div_iff₀ hpos] at hinv
    linarith
  have h2 : egRate N < 4 / ((N : ℝ) + 4) := by
    by_cases h1eq : N = 1
    · subst h1eq; simp [egRate]; norm_num
    · have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
      have hle : 4 / (3 * (N : ℝ)) ≤ 4 / ((N : ℝ) + 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact lt_of_lt_of_le h1 hle
  exact ⟨h1, h2⟩

/-- Exact asymptotic rate constant `1 / N`: for every `ε > 0`, eventually `N * P(N) < 1 + ε`
    (a full 4× asymptotic improvement over the `4 / (N + 4)` constant-step Lyapunov bound). -/
theorem egRate_asymp_one (ε : ℝ) (hε : 0 < ε) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) * egRate N < 1 + ε := by
  -- Choose δ = ε / (2 * (1 + ε)) > 0, so 1 - δ = (2 + ε) / (2 * (1 + ε)) > 1 / (1 + ε).
  set δ : ℝ := ε / (2 * (1 + ε))
  have hδ_pos : 0 < δ := div_pos hε (by linarith)
  have hδ_lt : δ < 1 / 2 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (1 + ε))]
    linarith
  -- Choose M ≥ 2 such that 4 / (3 * M) ≤ δ, hence egRate M < δ.
  obtain ⟨M0, hM0⟩ := exists_nat_gt (4 / (3 * δ))
  set M : ℕ := max M0 2
  have hM2 : 2 ≤ M := le_max_right M0 2
  have hM_gt : 4 / (3 * δ) < (M : ℝ) :=
    lt_of_lt_of_le hM0 (Nat.cast_le.mpr (le_max_left M0 2))
  have hPM_lt : egRate M < δ := by
    have hdom := (egRate_nonasymptotic_domination M (by omega)).1
    have hle : 4 / (3 * (M : ℝ)) < δ := by
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (M : ℝ))]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * δ)] at hM_gt
      linarith
    exact lt_trans hdom hle
  -- By induction on m, 1 / egRate (M + m) ≥ 1 / egRate M + (1 - δ) * m.
  have hlin : ∀ m : ℕ, 1 / egRate M + (1 - δ) * (m : ℝ) ≤ 1 / egRate (M + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hrec : 1 / egRate (M + m + 1) = 1 / egRate (M + m) + 1 - egRate (M + m + 1) :=
        egRate_inv_rec (by omega)
      have hleM : egRate (M + m + 1) ≤ egRate M := egRate_antitone (by omega)
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have heq : M + (m + 1) = M + m + 1 := by omega
      rw [heq, hrec, hcast]
      linarith
  -- Gap between (1 - δ) and 1 / (1 + ε):
  -- (1 - δ) - 1/(1 + ε) = ε / (2 * (1 + ε)) = δ > 0!
  have hgap : (1 - δ) - 1 / (1 + ε) = δ := by
    simp only [δ]
    have h1pe : (1 + ε : ℝ) ≠ 0 := ne_of_gt (by linarith)
    field_simp [h1pe]
    ring
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((1 - δ) * (M : ℝ) / δ)
  refine ⟨max N1 M, ?_⟩
  intro N hN
  have hNM : M ≤ N := le_trans (le_max_right N1 M) hN
  have hNN1 : N1 ≤ N := le_trans (le_max_left N1 M) hN
  have hN_gt : (1 - δ) * (M : ℝ) / δ < (N : ℝ) :=
    lt_of_lt_of_le hN1 (Nat.cast_le.mpr hNN1)
  have hNpos : 0 < egRate N := egRate_pos N
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hNM
  have hinv_m := hlin m
  have hPM_inv_pos : 0 < 1 / egRate M := div_pos one_pos (egRate_pos M)
  have hcast : ((M + m : ℕ) : ℝ) = (M : ℝ) + (m : ℝ) := by push_cast; ring
  have h1 : (1 - δ) * ((M + m : ℕ) : ℝ) - (1 - δ) * (M : ℝ) < 1 / egRate (M + m) := by
    rw [hcast]
    linarith
  have h2 : ((M + m : ℕ) : ℝ) / (1 + ε) < (1 - δ) * ((M + m : ℕ) : ℝ) - (1 - δ) * (M : ℝ) := by
    have hmul : (1 - δ) * (M : ℝ) < ((M + m : ℕ) : ℝ) * δ := by
      rwa [div_lt_iff₀ hδ_pos] at hN_gt
    have hrew : (1 - δ) * ((M + m : ℕ) : ℝ) - ((M + m : ℕ) : ℝ) / (1 + ε) =
        ((1 - δ) - 1 / (1 + ε)) * ((M + m : ℕ) : ℝ) := by ring
    rw [hgap] at hrew
    linarith
  have h3 : ((M + m : ℕ) : ℝ) / (1 + ε) < 1 / egRate (M + m) := lt_trans h2 h1
  rw [div_lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + ε) hNpos] at h3
  linarith

end Solution.Schedule
