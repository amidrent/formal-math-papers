import Robust.Lifting.Challenge

/-!
# Part III Proof: Exact Multi-Stage Higher-Dimensional Weighted-`ℓ₁` Parametric Quantifier-Gap Law

Proves Part III of `Challenge.p7_o8_causal_lifting_collapse_and_multistage_gap`:
1. Exact 4-level closed forms for `openLoopLevelsND`, `causalMinimaxLevelsND`,
   `prefixMaximinLevelsND`, and `fullMaximinLevelsND` across arbitrary dimension `n`,
   arbitrary horizons `(r, q)`, arbitrary modal gains `lam`, arbitrary initial state `x0`,
   and arbitrary nonnegative weights/bounds `(α, uPre, uSuf, rho)`,
2. Exact higher-dimensional prefix quantifier-gap identity:
   `V({r}) - V_mm^pre = ∑ i, α_i * min (max 0 (R_i - S_i)) (max 0 (P_i - |X_i|))`,
3. Exact vanishing dichotomy exposing both suffix-coverage (`R_i ≤ S_i`) and initial-drift
   saturation (`P_i ≤ |X_i|`).
-/

noncomputable section

open scoped BigOperators
open BridgeFormalV2 Challenge

namespace Solution.MultistageQuantifierGap

/-! ## Section 1: Scalar Sign, Clamp, and Weighted-Sum Realization Lemmas -/

/-- Total sign function taking values in `{-1, +1}`. -/
def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

lemma sgn_abs (x : ℝ) : |sgn x| = 1 := by
  unfold sgn; split_ifs <;> norm_num

lemma sgn_mul_self (x : ℝ) : sgn x * x = |x| := by
  unfold sgn
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]

lemma abs_add_sgn_mul {x r : ℝ} (hr : 0 ≤ r) : |x + sgn x * r| = |x| + r := by
  unfold sgn
  split_ifs with h
  · rw [one_mul, abs_of_nonneg (by linarith), abs_of_nonneg h]
  · have hx : x < 0 := lt_of_not_ge h
    rw [neg_one_mul, abs_of_neg (by linarith), abs_of_neg hx]
    ring

/-- Clamping `x` into `[-M, M]`. -/
def clamp (M x : ℝ) : ℝ := max (-M) (min M x)

lemma clamp_abs_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clamp M x| ≤ M := by
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma abs_add_clamp_neg {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |x + clamp M (-x)| = max 0 (|x| - M) := by
  unfold clamp
  rcases le_or_gt x M with h1 | h1
  · rcases le_or_gt (-M) x with h2 | h2
    · rw [min_eq_right (by linarith), max_eq_right (by linarith), add_neg_cancel, abs_zero]
      have habs : |x| ≤ M := abs_le.mpr ⟨h2, h1⟩
      rw [max_eq_left (by linarith)]
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [abs_of_neg (by linarith), abs_of_neg (by linarith), max_eq_right (by linarith)]
      ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have hsub : x + -M = x - M := by ring
    rw [hsub, abs_of_pos (by linarith), abs_of_pos (by linarith), max_eq_right (by linarith)]

lemma abs_add_ge_max_sub {x u M : ℝ} (hu : |u| ≤ M) :
    max 0 (|x| - M) ≤ |x + u| := by
  apply max_le (abs_nonneg _)
  have htri : |x| ≤ |x + u| + |u| := by
    have : x = (x + u) + (-u) := by ring
    calc |x| = |(x + u) + (-u)| := by rw [← this]
      _ ≤ |x + u| + |-u| := abs_add_le _ _
      _ = |x + u| + |u| := by rw [abs_neg]
  linarith

lemma max_zero_sub_sub {a p s : ℝ} (hs : 0 ≤ s) :
    max 0 (max 0 (a - p) - s) = max 0 (a - p - s) := by
  rcases le_or_gt a p with hle | hgt
  · have h1 : max (0 : ℝ) (a - p) = 0 := max_eq_left (by linarith)
    rw [h1, max_eq_left (by linarith), max_eq_left (by linarith)]
  · have h1 : max (0 : ℝ) (a - p) = a - p := max_eq_right (by linarith)
    rw [h1]

lemma weighted_sum_abs_le {k : ℕ} (c v : Fin k → ℝ) {M : ℝ}
    (hv : ∀ t, |v t| ≤ M) :
    |∑ t : Fin k, c t * v t| ≤ (∑ t : Fin k, |c t|) * M := by
  calc |∑ t : Fin k, c t * v t|
      ≤ ∑ t : Fin k, |c t * v t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ t : Fin k, |c t| * |v t| := by simp_rw [abs_mul]
    _ ≤ ∑ t : Fin k, |c t| * M :=
        Finset.sum_le_sum (fun t _ => mul_le_mul_of_nonneg_left (hv t) (abs_nonneg _))
    _ = (∑ t : Fin k, |c t|) * M := (Finset.sum_mul ..).symm

/-- Constructive coordinate-block realization of any target `s` within the reachable radius. -/
def realizeVec {k : ℕ} (c : Fin k → ℝ) (M s : ℝ) : Fin k → ℝ :=
  let G := (∑ t : Fin k, |c t|) * M
  if G = 0 then fun _ => 0 else fun t => (s / G) * (sgn (c t) * M)

lemma realizeVec_spec {k : ℕ} (c : Fin k → ℝ) {M s : ℝ} (hM : 0 ≤ M)
    (hs : |s| ≤ (∑ t : Fin k, |c t|) * M) :
    (∀ t : Fin k, |realizeVec c M s t| ≤ M) ∧
      ∑ t : Fin k, c t * realizeVec c M s t = s := by
  unfold realizeVec
  set G := (∑ t : Fin k, |c t|) * M
  have hG0 : 0 ≤ G := mul_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) hM
  by_cases hGz : G = 0
  · simp only [hGz, ↓reduceIte]
    have hs0 : s = 0 := by
      have : |s| ≤ 0 := by rwa [hGz] at hs
      exact abs_nonpos_iff.mp this
    refine ⟨fun _ => by simpa using hM, ?_⟩
    simp [hs0]
  · simp only [hGz, ↓reduceIte]
    have hGpos : 0 < G := lt_of_le_of_ne hG0 (Ne.symm hGz)
    constructor
    · intro t
      rw [abs_mul, abs_div, abs_of_pos hGpos, abs_mul, sgn_abs, one_mul, abs_of_nonneg hM]
      have hdiv : |s| / G ≤ 1 := (div_le_one hGpos).mpr hs
      nlinarith
    · have hterm : ∀ t : Fin k, c t * ((s / G) * (sgn (c t) * M)) = (s / G) * (|c t| * M) := by
        intro t
        have h := sgn_mul_self (c t)
        calc c t * ((s / G) * (sgn (c t) * M)) = (s / G) * ((sgn (c t) * c t) * M) := by ring
          _ = (s / G) * (|c t| * M) := by rw [h]
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      change (s / G) * G = s
      exact div_mul_cancel₀ s hGz

/-- Extremal sign-aligned vector achieving `∑ t, c t * v t = σ * (∑ t, |c t|) * M`. -/
def extremalVec {k : ℕ} (c : Fin k → ℝ) (M σ : ℝ) : Fin k → ℝ :=
  fun t => σ * (sgn (c t) * M)

lemma extremalVec_spec {k : ℕ} (c : Fin k → ℝ) {M σ : ℝ} (hM : 0 ≤ M) (hσ : |σ| = 1) :
    (∀ t : Fin k, |extremalVec c M σ t| ≤ M) ∧
      ∑ t : Fin k, c t * extremalVec c M σ t = σ * ((∑ t : Fin k, |c t|) * M) := by
  constructor
  · intro t
    unfold extremalVec
    rw [abs_mul, hσ, one_mul, abs_mul, sgn_abs, one_mul, abs_of_nonneg hM]
  · unfold extremalVec
    have hterm : ∀ t : Fin k, c t * (σ * (sgn (c t) * M)) = σ * (|c t| * M) := by
      intro t
      have h := sgn_mul_self (c t)
      calc c t * (σ * (sgn (c t) * M)) = σ * ((sgn (c t) * c t) * M) := by ring
        _ = σ * (|c t| * M) := by rw [h]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]

/-! ## Section 2: Terminal State Expansion & Four-Level Exact Characterization -/

lemma multiStageTerminal_expand {n r q : ℕ} (lam x0 : Vec n)
    (up wp : Block r n) (us ws : Block q n) (i : Fin n) :
    multiStageTerminal lam x0 up wp us ws i =
      terminalDrift r q lam x0 i +
      (∑ t : Fin r, lam i ^ (r + q - 1 - t.val) * up t i) +
      (∑ t : Fin r, lam i ^ (r + q - 1 - t.val) * wp t i) +
      (∑ t : Fin q, lam i ^ (q - 1 - t.val) * us t i) +
      (∑ t : Fin q, lam i ^ (q - 1 - t.val) * ws t i) := by
  unfold multiStageTerminal multiStagePrefixState terminalDrift
  rw [mul_add, ← mul_assoc, ← pow_add, add_comm q r, Finset.mul_sum]
  have hpre :
      ∑ t : Fin r, lam i ^ q * (lam i ^ (r - 1 - t.val) * (up t i + wp t i)) =
      (∑ t : Fin r, lam i ^ (r + q - 1 - t.val) * up t i) +
      (∑ t : Fin r, lam i ^ (r + q - 1 - t.val) * wp t i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have hexp : q + (r - 1 - t.val) = r + q - 1 - t.val := by
      have ht := t.isLt; omega
    rw [← mul_assoc, ← pow_add, hexp, mul_add]
  have hsuf :
      ∑ t : Fin q, lam i ^ (q - 1 - t.val) * (us t i + ws t i) =
      (∑ t : Fin q, lam i ^ (q - 1 - t.val) * us t i) +
      (∑ t : Fin q, lam i ^ (q - 1 - t.val) * ws t i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _; ring
  rw [hpre, hsuf]
  ring

lemma prefix_abs_sum_eq {n r q : ℕ} (lam : Vec n) (i : Fin n) :
    ∑ t : Fin r, |lam i ^ (r + q - 1 - t.val)| = prefixGainSum r q lam i := by
  unfold prefixGainSum
  simp_rw [abs_pow]

lemma suffix_abs_sum_eq {n q : ℕ} (lam : Vec n) (i : Fin n) :
    ∑ t : Fin q, |lam i ^ (q - 1 - t.val)| = suffixGainSum q lam i := by
  unfold suffixGainSum
  simp_rw [abs_pow]

/-- Exact 4-level infimum characterization and prefix quantifier-gap identity for Part III. -/
theorem part3_o8_multistage_quantifier_gap :
    ∀ (n r q : ℕ) (lam x0 α uPre uSuf rho : Vec n),
      (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ uPre i) → (∀ i, 0 ≤ uSuf i) → (∀ i, 0 ≤ rho i) →
      let X := terminalDrift r q lam x0
      let P := fun i => prefixGainSum r q lam i * uPre i
      let R := fun i => prefixGainSum r q lam i * rho i
      let S := fun i => suffixGainSum q lam i * uSuf i
      let F := fun i => suffixGainSum q lam i * rho i
      sInf (openLoopLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
        ∑ i : Fin n, α i * (max 0 (|X i| - P i - S i) + R i + F i) ∧
      sInf (causalMinimaxLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
        ∑ i : Fin n, α i * (max 0 (max 0 (|X i| - P i) + R i - S i) + F i) ∧
      sInf (prefixMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
        ∑ i : Fin n, α i * (max 0 (|X i| + R i - P i - S i) + F i) ∧
      sInf (fullMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
        ∑ i : Fin n, α i * max 0 (|X i| + R i + F i - P i - S i) ∧
      sInf (causalMinimaxLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) -
          sInf (prefixMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
        ∑ i : Fin n, α i * min (max 0 (R i - S i)) (max 0 (P i - |X i|)) ∧
      (sInf (causalMinimaxLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
          sInf (prefixMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) ↔
        ∀ i : Fin n, 0 < α i → R i ≤ S i ∨ P i ≤ |X i|) := by
  intro n r q lam x0 α uPre uSuf rho hα huPre huSuf hrho
  let X := terminalDrift r q lam x0
  let P := fun i => prefixGainSum r q lam i * uPre i
  let R := fun i => prefixGainSum r q lam i * rho i
  let S := fun i => suffixGainSum q lam i * uSuf i
  let F := fun i => suffixGainSum q lam i * rho i
  let cPre : Fin n → Fin r → ℝ := fun i t => lam i ^ (r + q - 1 - t.val)
  let cSuf : Fin n → Fin q → ℝ := fun i t => lam i ^ (q - 1 - t.val)
  have hP0 : ∀ i, 0 ≤ P i := fun i =>
    mul_nonneg (Finset.sum_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _)) (huPre i)
  have hR0 : ∀ i, 0 ≤ R i := fun i =>
    mul_nonneg (Finset.sum_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _)) (hrho i)
  have hS0 : ∀ i, 0 ≤ S i := fun i =>
    mul_nonneg (Finset.sum_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _)) (huSuf i)
  have hF0 : ∀ i, 0 ≤ F i := fun i =>
    mul_nonneg (Finset.sum_nonneg (fun _ _ => pow_nonneg (abs_nonneg _) _)) (hrho i)
  have hsum_pre_eq : ∀ i, (∑ t : Fin r, |cPre i t|) = prefixGainSum r q lam i :=
    fun i => prefix_abs_sum_eq lam i
  have hsum_suf_eq : ∀ i, (∑ t : Fin q, |cSuf i t|) = suffixGainSum q lam i :=
    fun i => suffix_abs_sum_eq lam i

  -- =========================================================================
  -- 1. Open-loop value V(∅)
  -- =========================================================================
  let vOL := ∑ i : Fin n, α i * (max 0 (|X i| - P i - S i) + R i + F i)
  have hvOL_mem : vOL ∈ openLoopLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho := by
    let tPre : Vec n := fun i => clamp (P i) (-X i)
    let tSuf : Vec n := fun i => clamp (S i) (-(X i + tPre i))
    let up : Block r n := fun t i => realizeVec (cPre i) (uPre i) (tPre i) t
    let us : Block q n := fun t i => realizeVec (cSuf i) (uSuf i) (tSuf i) t
    have hup_sp : ∀ i, (∀ t, |up t i| ≤ uPre i) ∧ ∑ t, cPre i t * up t i = tPre i := by
      intro i
      refine realizeVec_spec (cPre i) (huPre i) ?_
      rw [hsum_pre_eq i]; exact clamp_abs_le (hP0 i) _
    have hus_sp : ∀ i, (∀ t, |us t i| ≤ uSuf i) ∧ ∑ t, cSuf i t * us t i = tSuf i := by
      intro i
      refine realizeVec_spec (cSuf i) (huSuf i) ?_
      rw [hsum_suf_eq i]; exact clamp_abs_le (hS0 i) _
    refine ⟨up, us, fun t i => (hup_sp i).1 t, fun t i => (hus_sp i).1 t, fun wp ws hwp hws => ?_⟩
    unfold weightedL1Cost
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hα i)
    rw [multiStageTerminal_expand]
    have hU : ∑ t : Fin r, cPre i t * up t i = tPre i := (hup_sp i).2
    have hV : ∑ t : Fin q, cSuf i t * us t i = tSuf i := (hus_sp i).2
    have hW : |∑ t : Fin r, cPre i t * wp t i| ≤ R i := by
      dsimp only [P, R]; rw [← hsum_pre_eq i]; exact weighted_sum_abs_le (cPre i) (fun t => wp t i) (fun t => hwp t i)
    have hZ : |∑ t : Fin q, cSuf i t * ws t i| ≤ F i := by
      dsimp only [S, F]; rw [← hsum_suf_eq i]; exact weighted_sum_abs_le (cSuf i) (fun t => ws t i) (fun t => hws t i)
    have hbase : |X i + tPre i + tSuf i| = max 0 (|X i| - P i - S i) := by
      have h1 : |X i + tPre i| = max 0 (|X i| - P i) := abs_add_clamp_neg (hP0 i) (X i)
      have h2 : |(X i + tPre i) + tSuf i| = max 0 (|X i + tPre i| - S i) :=
        abs_add_clamp_neg (hS0 i) (X i + tPre i)
      rw [h2, h1, max_zero_sub_sub (hS0 i)]
    have hrew :
        X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
            (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i) =
          ((X i + tPre i + tSuf i) + (∑ t, cPre i t * wp t i)) + (∑ t, cSuf i t * ws t i) := by
      rw [hU, hV]; ring
    change |X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
      (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i)| ≤ _
    rw [hrew]
    have ht1 := abs_add_le ((X i + tPre i + tSuf i) + ∑ t, cPre i t * wp t i) (∑ t, cSuf i t * ws t i)
    have ht2 := abs_add_le (X i + tPre i + tSuf i) (∑ t, cPre i t * wp t i)
    linarith
  have hvOL_lb : ∀ eta ∈ openLoopLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho, vOL ≤ eta := by
    rintro eta ⟨up, us, hup, hus, hbound⟩
    let base : Vec n := fun i =>
      X i + (∑ t, cPre i t * up t i) + (∑ t, cSuf i t * us t i)
    let wp : Block r n := fun t i => extremalVec (cPre i) (rho i) (sgn (base i)) t
    let ws : Block q n := fun t i => extremalVec (cSuf i) (rho i) (sgn (base i)) t
    have hwp_sp : ∀ i, (∀ t, |wp t i| ≤ rho i) ∧ ∑ t, cPre i t * wp t i = sgn (base i) * R i := by
      intro i
      have h := extremalVec_spec (cPre i) (hrho i) (sgn_abs (base i))
      rwa [hsum_pre_eq i] at h
    have hws_sp : ∀ i, (∀ t, |ws t i| ≤ rho i) ∧ ∑ t, cSuf i t * ws t i = sgn (base i) * F i := by
      intro i
      have h := extremalVec_spec (cSuf i) (hrho i) (sgn_abs (base i))
      rwa [hsum_suf_eq i] at h
    have hle := hbound wp ws (fun t i => (hwp_sp i).1 t) (fun t i => (hws_sp i).1 t)
    refine le_trans ?_ hle
    unfold vOL weightedL1Cost
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hα i)
    rw [multiStageTerminal_expand]
    have hrew :
        X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
            (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i) =
          base i + sgn (base i) * (R i + F i) := by
      rw [(hwp_sp i).2, (hws_sp i).2]; dsimp [base]; ring
    change _ ≤ |X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
      (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i)|
    rw [hrew, abs_add_sgn_mul (add_nonneg (hR0 i) (hF0 i))]
    have hUp : |∑ t, cPre i t * up t i| ≤ P i := by
      dsimp only [P, R]; rw [← hsum_pre_eq i]; exact weighted_sum_abs_le (cPre i) (fun t => up t i) (fun t => hup t i)
    have hUs : |∑ t, cSuf i t * us t i| ≤ S i := by
      dsimp only [S, F]; rw [← hsum_suf_eq i]; exact weighted_sum_abs_le (cSuf i) (fun t => us t i) (fun t => hus t i)
    have hUS : |(∑ t, cPre i t * up t i) + (∑ t, cSuf i t * us t i)| ≤ P i + S i :=
      le_trans (abs_add_le _ _) (add_le_add hUp hUs)
    have hbase_ge : max 0 (|X i| - P i - S i) ≤ |base i| := by
      have : base i = X i + ((∑ t, cPre i t * up t i) + (∑ t, cSuf i t * us t i)) := by
        dsimp [base]; ring
      rw [this]
      have h := abs_add_ge_max_sub (x := X i) hUS
      have heq : |X i| - P i - S i = |X i| - (P i + S i) := by ring
      rwa [heq]
    linarith
  have hsInf_OL : sInf (openLoopLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) = vOL :=
    le_antisymm (csInf_le ⟨vOL, hvOL_lb⟩ hvOL_mem) (le_csInf ⟨_, hvOL_mem⟩ hvOL_lb)

  -- =========================================================================
  -- 2. Causal single-closure minimax value V({r})
  -- =========================================================================
  let vCa := ∑ i : Fin n, α i * (max 0 (max 0 (|X i| - P i) + R i - S i) + F i)
  have hvCa_mem : vCa ∈ causalMinimaxLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho := by
    let tPre : Vec n := fun i => clamp (P i) (-X i)
    let up : Block r n := fun t i => realizeVec (cPre i) (uPre i) (tPre i) t
    let π : Vec n → Block q n := fun xr t i =>
      realizeVec (cSuf i) (uSuf i) (clamp (S i) (-(lam i ^ q * xr i))) t
    have hup_sp : ∀ i, (∀ t, |up t i| ≤ uPre i) ∧ ∑ t, cPre i t * up t i = tPre i := by
      intro i
      refine realizeVec_spec (cPre i) (huPre i) ?_
      rw [hsum_pre_eq i]; exact clamp_abs_le (hP0 i) _
    have hπ_sp : ∀ xr i, (∀ t, |π xr t i| ≤ uSuf i) ∧
        ∑ t, cSuf i t * π xr t i = clamp (S i) (-(lam i ^ q * xr i)) := by
      intro xr i
      refine realizeVec_spec (cSuf i) (huSuf i) ?_
      rw [hsum_suf_eq i]; exact clamp_abs_le (hS0 i) _
    refine ⟨up, π, fun t i => (hup_sp i).1 t, fun xr t i => (hπ_sp xr i).1 t,
      fun wp ws hwp hws => ?_⟩
    unfold weightedL1Cost
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hα i)
    set xr := multiStagePrefixState lam x0 up wp
    have hterm :
        multiStageTerminal lam x0 up wp (π xr) ws i =
          (lam i ^ q * xr i + clamp (S i) (-(lam i ^ q * xr i))) +
            ∑ t : Fin q, cSuf i t * ws t i := by
      unfold multiStageTerminal
      have hsuf :
          ∑ t : Fin q, lam i ^ (q - 1 - t.val) * (π xr t i + ws t i) =
            (∑ t : Fin q, cSuf i t * π xr t i) + (∑ t : Fin q, cSuf i t * ws t i) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro t _; dsimp [cSuf]; ring
      rw [hsuf, (hπ_sp xr i).2]; ring
    have hxr_eq : lam i ^ q * xr i = (X i + tPre i) + ∑ t : Fin r, cPre i t * wp t i := by
      have h1 := multiStageTerminal_expand (q := q) lam x0 up wp 0 0 i
      unfold multiStageTerminal at h1
      simp only [Pi.zero_apply, add_zero, mul_zero, Finset.sum_const_zero] at h1
      change lam i ^ q * xr i = _
      rw [h1, (hup_sp i).2]
    have hW : |∑ t : Fin r, cPre i t * wp t i| ≤ R i := by
      dsimp only [P, R]; rw [← hsum_pre_eq i]; exact weighted_sum_abs_le (cPre i) (fun t => wp t i) (fun t => hwp t i)
    have hZ : |∑ t : Fin q, cSuf i t * ws t i| ≤ F i := by
      dsimp only [S, F]; rw [← hsum_suf_eq i]; exact weighted_sum_abs_le (cSuf i) (fun t => ws t i) (fun t => hws t i)
    have hxr_bd : |lam i ^ q * xr i| ≤ max 0 (|X i| - P i) + R i := by
      rw [hxr_eq]
      calc |(X i + tPre i) + ∑ t, cPre i t * wp t i|
          ≤ |X i + tPre i| + |∑ t, cPre i t * wp t i| := abs_add_le _ _
        _ ≤ max 0 (|X i| - P i) + R i := by
            rw [abs_add_clamp_neg (hP0 i) (X i)]; linarith
    rw [hterm]
    calc |(lam i ^ q * xr i + clamp (S i) (-(lam i ^ q * xr i))) + ∑ t, cSuf i t * ws t i|
        ≤ |lam i ^ q * xr i + clamp (S i) (-(lam i ^ q * xr i))| + |∑ t, cSuf i t * ws t i| :=
          abs_add_le _ _
      _ = max 0 (|lam i ^ q * xr i| - S i) + |∑ t, cSuf i t * ws t i| := by
          rw [abs_add_clamp_neg (hS0 i)]
      _ ≤ max 0 (max 0 (|X i| - P i) + R i - S i) + F i := by
          apply add_le_add _ hZ
          exact max_le_max_left 0 (by linarith)
  have hvCa_lb : ∀ eta ∈ causalMinimaxLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho, vCa ≤ eta := by
    rintro eta ⟨up, π, hup, hπ, hbound⟩
    let z : Vec n := fun i => X i + ∑ t : Fin r, cPre i t * up t i
    let wp : Block r n := fun t i => extremalVec (cPre i) (rho i) (sgn (z i)) t
    have hwp_sp : ∀ i, (∀ t, |wp t i| ≤ rho i) ∧ ∑ t, cPre i t * wp t i = sgn (z i) * R i := by
      intro i
      have h := extremalVec_spec (cPre i) (hrho i) (sgn_abs (z i))
      rwa [hsum_pre_eq i] at h
    let us : Block q n := π (multiStagePrefixState lam x0 up wp)
    let y : Vec n := fun i => z i + sgn (z i) * R i + ∑ t : Fin q, cSuf i t * us t i
    let ws : Block q n := fun t i => extremalVec (cSuf i) (rho i) (sgn (y i)) t
    have hws_sp : ∀ i, (∀ t, |ws t i| ≤ rho i) ∧ ∑ t, cSuf i t * ws t i = sgn (y i) * F i := by
      intro i
      have h := extremalVec_spec (cSuf i) (hrho i) (sgn_abs (y i))
      rwa [hsum_suf_eq i] at h
    have hle := hbound wp ws (fun t i => (hwp_sp i).1 t) (fun t i => (hws_sp i).1 t)
    refine le_trans ?_ hle
    unfold vCa weightedL1Cost
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hα i)
    rw [multiStageTerminal_expand]
    have hrew :
        X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
            (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i) =
          y i + sgn (y i) * F i := by
      rw [(hwp_sp i).2, (hws_sp i).2]
    change _ ≤ |X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
      (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i)|
    rw [hrew, abs_add_sgn_mul (hF0 i)]
    have hUp : |∑ t, cPre i t * up t i| ≤ P i := by
      dsimp only [P, R]; rw [← hsum_pre_eq i]; exact weighted_sum_abs_le (cPre i) (fun t => up t i) (fun t => hup t i)
    have hUs : |∑ t, cSuf i t * us t i| ≤ S i := by
      dsimp only [S]; rw [← hsum_suf_eq i]
      exact weighted_sum_abs_le (cSuf i) (fun t => us t i) (fun t => hπ _ t i)
    have hz_ge : max 0 (|X i| - P i) ≤ |z i| := abs_add_ge_max_sub hUp
    have hzw_eq : |z i + sgn (z i) * R i| = |z i| + R i := abs_add_sgn_mul (hR0 i)
    have hy_ge : max 0 (max 0 (|X i| - P i) + R i - S i) ≤ |y i| := by
      have h1 : max 0 (|z i + sgn (z i) * R i| - S i) ≤ |y i| := abs_add_ge_max_sub hUs
      rw [hzw_eq] at h1
      exact le_trans (max_le_max_left 0 (by linarith)) h1
    linarith
  have hsInf_Ca : sInf (causalMinimaxLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) = vCa :=
    le_antisymm (csInf_le ⟨vCa, hvCa_lb⟩ hvCa_mem) (le_csInf ⟨_, hvCa_mem⟩ hvCa_lb)

  -- =========================================================================
  -- 3. Prefix-clairvoyant maximin value V_mm^pre
  -- =========================================================================
  let vPr := ∑ i : Fin n, α i * (max 0 (|X i| + R i - P i - S i) + F i)
  have hvPr_mem : vPr ∈ prefixMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho := by
    intro wp hwp
    let b : Vec n := fun i => X i + ∑ t : Fin r, cPre i t * wp t i
    let tPre : Vec n := fun i => clamp (P i) (-b i)
    let tSuf : Vec n := fun i => clamp (S i) (-(b i + tPre i))
    let up : Block r n := fun t i => realizeVec (cPre i) (uPre i) (tPre i) t
    let us : Block q n := fun t i => realizeVec (cSuf i) (uSuf i) (tSuf i) t
    have hup_sp : ∀ i, (∀ t, |up t i| ≤ uPre i) ∧ ∑ t, cPre i t * up t i = tPre i := by
      intro i; refine realizeVec_spec (cPre i) (huPre i) ?_
      rw [hsum_pre_eq i]; exact clamp_abs_le (hP0 i) _
    have hus_sp : ∀ i, (∀ t, |us t i| ≤ uSuf i) ∧ ∑ t, cSuf i t * us t i = tSuf i := by
      intro i; refine realizeVec_spec (cSuf i) (huSuf i) ?_
      rw [hsum_suf_eq i]; exact clamp_abs_le (hS0 i) _
    refine ⟨up, us, fun t i => (hup_sp i).1 t, fun t i => (hus_sp i).1 t, fun ws hws => ?_⟩
    unfold weightedL1Cost
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hα i)
    rw [multiStageTerminal_expand]
    have hW : |∑ t, cPre i t * wp t i| ≤ R i := by
      dsimp only [P, R]; rw [← hsum_pre_eq i]; exact weighted_sum_abs_le (cPre i) (fun t => wp t i) (fun t => hwp t i)
    have hZ : |∑ t, cSuf i t * ws t i| ≤ F i := by
      dsimp only [S, F]; rw [← hsum_suf_eq i]; exact weighted_sum_abs_le (cSuf i) (fun t => ws t i) (fun t => hws t i)
    have hb_bd : |b i| ≤ |X i| + R i := by
      dsimp [b]; exact le_trans (abs_add_le _ _) (by linarith)
    have hbase : |b i + tPre i + tSuf i| = max 0 (|b i| - P i - S i) := by
      have h1 : |b i + tPre i| = max 0 (|b i| - P i) := abs_add_clamp_neg (hP0 i) (b i)
      have h2 : |(b i + tPre i) + tSuf i| = max 0 (|b i + tPre i| - S i) :=
        abs_add_clamp_neg (hS0 i) (b i + tPre i)
      rw [h2, h1, max_zero_sub_sub (hS0 i)]
    have hrew :
        X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
            (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i) =
          (b i + tPre i + tSuf i) + ∑ t, cSuf i t * ws t i := by
      rw [(hup_sp i).2, (hus_sp i).2]; dsimp [b]; ring
    change |X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
      (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i)| ≤ _
    rw [hrew]
    calc |(b i + tPre i + tSuf i) + ∑ t, cSuf i t * ws t i|
        ≤ |b i + tPre i + tSuf i| + |∑ t, cSuf i t * ws t i| := abs_add_le _ _
      _ = max 0 (|b i| - P i - S i) + |∑ t, cSuf i t * ws t i| := by rw [hbase]
      _ ≤ max 0 (|X i| + R i - P i - S i) + F i :=
          add_le_add (max_le_max_left 0 (by linarith)) hZ
  have hvPr_lb : ∀ eta ∈ prefixMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho, vPr ≤ eta := by
    intro eta hpref
    let wp : Block r n := fun t i => extremalVec (cPre i) (rho i) (sgn (X i)) t
    have hwp_sp : ∀ i, (∀ t, |wp t i| ≤ rho i) ∧ ∑ t, cPre i t * wp t i = sgn (X i) * R i := by
      intro i
      have h := extremalVec_spec (cPre i) (hrho i) (sgn_abs (X i))
      rwa [hsum_pre_eq i] at h
    obtain ⟨up, us, hup, hus, hbound⟩ := hpref wp (fun t i => (hwp_sp i).1 t)
    let y : Vec n := fun i =>
      X i + sgn (X i) * R i + (∑ t, cPre i t * up t i) + (∑ t, cSuf i t * us t i)
    let ws : Block q n := fun t i => extremalVec (cSuf i) (rho i) (sgn (y i)) t
    have hws_sp : ∀ i, (∀ t, |ws t i| ≤ rho i) ∧ ∑ t, cSuf i t * ws t i = sgn (y i) * F i := by
      intro i
      have h := extremalVec_spec (cSuf i) (hrho i) (sgn_abs (y i))
      rwa [hsum_suf_eq i] at h
    have hle := hbound ws (fun t i => (hws_sp i).1 t)
    refine le_trans ?_ hle
    unfold vPr weightedL1Cost
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hα i)
    rw [multiStageTerminal_expand]
    have hrew :
        X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
            (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i) =
          y i + sgn (y i) * F i := by
      rw [(hwp_sp i).2, (hws_sp i).2]; dsimp [y]; ring
    change _ ≤ |X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
      (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i)|
    rw [hrew, abs_add_sgn_mul (hF0 i)]
    have hUp : |∑ t, cPre i t * up t i| ≤ P i := by
      dsimp only [P, R]; rw [← hsum_pre_eq i]; exact weighted_sum_abs_le (cPre i) (fun t => up t i) (fun t => hup t i)
    have hUs : |∑ t, cSuf i t * us t i| ≤ S i := by
      dsimp only [S, F]; rw [← hsum_suf_eq i]; exact weighted_sum_abs_le (cSuf i) (fun t => us t i) (fun t => hus t i)
    have hUS : |(∑ t, cPre i t * up t i) + (∑ t, cSuf i t * us t i)| ≤ P i + S i :=
      le_trans (abs_add_le _ _) (add_le_add hUp hUs)
    have hy_ge : max 0 (|X i| + R i - P i - S i) ≤ |y i| := by
      have : y i = (X i + sgn (X i) * R i) +
          ((∑ t, cPre i t * up t i) + (∑ t, cSuf i t * us t i)) := by
        dsimp [y]; ring
      rw [this]
      have h := abs_add_ge_max_sub (x := X i + sgn (X i) * R i) hUS
      rw [abs_add_sgn_mul (hR0 i)] at h
      have heq : |X i| + R i - P i - S i = |X i| + R i - (P i + S i) := by ring
      rwa [heq]
    linarith
  have hsInf_Pr : sInf (prefixMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) = vPr :=
    le_antisymm (csInf_le ⟨vPr, hvPr_lb⟩ hvPr_mem) (le_csInf ⟨_, hvPr_mem⟩ hvPr_lb)

  -- =========================================================================
  -- 4. Full-clairvoyant maximin value V_mm^full
  -- =========================================================================
  let vFu := ∑ i : Fin n, α i * max 0 (|X i| + R i + F i - P i - S i)
  have hvFu_mem : vFu ∈ fullMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho := by
    intro wp ws hwp hws
    let b : Vec n := fun i => X i + (∑ t, cPre i t * wp t i) + (∑ t, cSuf i t * ws t i)
    let tPre : Vec n := fun i => clamp (P i) (-b i)
    let tSuf : Vec n := fun i => clamp (S i) (-(b i + tPre i))
    let up : Block r n := fun t i => realizeVec (cPre i) (uPre i) (tPre i) t
    let us : Block q n := fun t i => realizeVec (cSuf i) (uSuf i) (tSuf i) t
    have hup_sp : ∀ i, (∀ t, |up t i| ≤ uPre i) ∧ ∑ t, cPre i t * up t i = tPre i := by
      intro i; refine realizeVec_spec (cPre i) (huPre i) ?_
      rw [hsum_pre_eq i]; exact clamp_abs_le (hP0 i) _
    have hus_sp : ∀ i, (∀ t, |us t i| ≤ uSuf i) ∧ ∑ t, cSuf i t * us t i = tSuf i := by
      intro i; refine realizeVec_spec (cSuf i) (huSuf i) ?_
      rw [hsum_suf_eq i]; exact clamp_abs_le (hS0 i) _
    refine ⟨up, us, fun t i => (hup_sp i).1 t, fun t i => (hus_sp i).1 t, ?_⟩
    unfold weightedL1Cost
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hα i)
    rw [multiStageTerminal_expand]
    have hW : |∑ t, cPre i t * wp t i| ≤ R i := by
      dsimp only [P, R]; rw [← hsum_pre_eq i]; exact weighted_sum_abs_le (cPre i) (fun t => wp t i) (fun t => hwp t i)
    have hZ : |∑ t, cSuf i t * ws t i| ≤ F i := by
      dsimp only [S, F]; rw [← hsum_suf_eq i]; exact weighted_sum_abs_le (cSuf i) (fun t => ws t i) (fun t => hws t i)
    have hb_bd : |b i| ≤ |X i| + R i + F i := by
      dsimp [b]
      have ht1 := abs_add_le (X i + ∑ t, cPre i t * wp t i) (∑ t, cSuf i t * ws t i)
      have ht2 := abs_add_le (X i) (∑ t, cPre i t * wp t i)
      linarith
    have hbase : |b i + tPre i + tSuf i| = max 0 (|b i| - P i - S i) := by
      have h1 : |b i + tPre i| = max 0 (|b i| - P i) := abs_add_clamp_neg (hP0 i) (b i)
      have h2 : |(b i + tPre i) + tSuf i| = max 0 (|b i + tPre i| - S i) :=
        abs_add_clamp_neg (hS0 i) (b i + tPre i)
      rw [h2, h1, max_zero_sub_sub (hS0 i)]
    have hrew :
        X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
            (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i) =
          b i + tPre i + tSuf i := by
      rw [(hup_sp i).2, (hus_sp i).2]; dsimp [b]; ring
    change |X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
      (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i)| ≤ _
    rw [hrew, hbase]
    exact max_le_max_left 0 (by linarith)
  have hvFu_lb : ∀ eta ∈ fullMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho, vFu ≤ eta := by
    intro eta hfull
    let wp : Block r n := fun t i => extremalVec (cPre i) (rho i) (sgn (X i)) t
    let ws : Block q n := fun t i => extremalVec (cSuf i) (rho i) (sgn (X i)) t
    have hwp_sp : ∀ i, (∀ t, |wp t i| ≤ rho i) ∧ ∑ t, cPre i t * wp t i = sgn (X i) * R i := by
      intro i
      have h := extremalVec_spec (cPre i) (hrho i) (sgn_abs (X i))
      rwa [hsum_pre_eq i] at h
    have hws_sp : ∀ i, (∀ t, |ws t i| ≤ rho i) ∧ ∑ t, cSuf i t * ws t i = sgn (X i) * F i := by
      intro i
      have h := extremalVec_spec (cSuf i) (hrho i) (sgn_abs (X i))
      rwa [hsum_suf_eq i] at h
    obtain ⟨up, us, hup, hus, hle⟩ :=
      hfull wp ws (fun t i => (hwp_sp i).1 t) (fun t i => (hws_sp i).1 t)
    refine le_trans ?_ hle
    unfold vFu weightedL1Cost
    apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_left _ (hα i)
    rw [multiStageTerminal_expand]
    have hUp : |∑ t, cPre i t * up t i| ≤ P i := by
      dsimp only [P, R]; rw [← hsum_pre_eq i]; exact weighted_sum_abs_le (cPre i) (fun t => up t i) (fun t => hup t i)
    have hUs : |∑ t, cSuf i t * us t i| ≤ S i := by
      dsimp only [S, F]; rw [← hsum_suf_eq i]; exact weighted_sum_abs_le (cSuf i) (fun t => us t i) (fun t => hus t i)
    have hUS : |(∑ t, cPre i t * up t i) + (∑ t, cSuf i t * us t i)| ≤ P i + S i :=
      le_trans (abs_add_le _ _) (add_le_add hUp hUs)
    have hrew :
        X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
            (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i) =
          (X i + sgn (X i) * (R i + F i)) +
            ((∑ t, cPre i t * up t i) + (∑ t, cSuf i t * us t i)) := by
      rw [(hwp_sp i).2, (hws_sp i).2]; ring
    change _ ≤ |X i + (∑ t, cPre i t * up t i) + (∑ t, cPre i t * wp t i) +
      (∑ t, cSuf i t * us t i) + (∑ t, cSuf i t * ws t i)|
    rw [hrew]
    have h := abs_add_ge_max_sub (x := X i + sgn (X i) * (R i + F i)) hUS
    rw [abs_add_sgn_mul (add_nonneg (hR0 i) (hF0 i))] at h
    have heq : |X i| + R i + F i - P i - S i = |X i| + (R i + F i) - (P i + S i) := by ring
    rwa [heq]
  have hsInf_Fu : sInf (fullMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) = vFu :=
    le_antisymm (csInf_le ⟨vFu, hvFu_lb⟩ hvFu_mem) (le_csInf ⟨_, hvFu_mem⟩ hvFu_lb)

  -- =========================================================================
  -- 5. Exact Prefix Quantifier-Gap Identity & Vanishing Dichotomy
  -- =========================================================================
  have hscalar_gap : ∀ i : Fin n,
      (max 0 (max 0 (|X i| - P i) + R i - S i) + F i) -
        (max 0 (|X i| + R i - P i - S i) + F i) =
      min (max 0 (R i - S i)) (max 0 (P i - |X i|)) := by
    intro i
    rcases le_or_gt (P i) |X i| with hXP | hXP
    · rw [max_eq_right (by linarith : 0 ≤ |X i| - P i),
          max_eq_left (by linarith : P i - |X i| ≤ 0)]
      have hmin : min (max (0 : ℝ) (R i - S i)) 0 = 0 := min_eq_right (le_max_left _ _)
      rw [hmin]
      have heq : |X i| - P i + R i - S i = |X i| + R i - P i - S i := by ring
      rw [heq]; ring
    · rw [max_eq_left (by linarith : |X i| - P i ≤ 0), zero_add,
          max_eq_right (by linarith : 0 ≤ P i - |X i|)]
      rcases le_or_gt (R i) (S i) with hRS | hRS
      · rw [max_eq_left (by linarith : R i - S i ≤ 0),
            max_eq_left (by linarith : |X i| + R i - P i - S i ≤ 0)]
        have hmin : min (0 : ℝ) (P i - |X i|) = 0 := min_eq_left (by linarith)
        rw [hmin]; ring
      · rw [max_eq_right (by linarith : 0 ≤ R i - S i)]
        rcases le_or_gt (R i - S i) (P i - |X i|) with hcmp | hcmp
        · rw [max_eq_left (by linarith : |X i| + R i - P i - S i ≤ 0), min_eq_left hcmp]; ring
        · rw [max_eq_right (by linarith : 0 ≤ |X i| + R i - P i - S i), min_eq_right (le_of_lt hcmp)]
          ring
  have hgap_eq :
      sInf (causalMinimaxLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) -
          sInf (prefixMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
        ∑ i : Fin n, α i * min (max 0 (R i - S i)) (max 0 (P i - |X i|)) := by
    rw [hsInf_Ca, hsInf_Pr]
    dsimp [vCa, vPr]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_sub, hscalar_gap i]
  have hvanish :
      sInf (causalMinimaxLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) =
          sInf (prefixMaximinLevelsND (r := r) (q := q) lam x0 α uPre uSuf rho) ↔
        ∀ i : Fin n, 0 < α i → R i ≤ S i ∨ P i ≤ |X i| := by
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ α i * min (max 0 (R i - S i)) (max 0 (P i - |X i|)) := by
      intro i _
      exact mul_nonneg (hα i) (le_min (le_max_left _ _) (le_max_left _ _))
    rw [← sub_eq_zero, hgap_eq, Finset.sum_eq_zero_iff_of_nonneg hnn]
    constructor
    · intro h i hαi
      have hi := h i (Finset.mem_univ i)
      rw [mul_eq_zero] at hi
      rcases hi with h0 | hmin0
      · linarith
      · rcases min_eq_iff.mp hmin0 with ⟨h1, _⟩ | ⟨h2, _⟩
        · left; have := le_max_right (0 : ℝ) (R i - S i); linarith
        · right; have := le_max_right (0 : ℝ) (P i - |X i|); linarith
    · intro h i _
      rcases eq_or_lt_of_le (hα i) with h0 | hpos
      · rw [← h0, zero_mul]
      · rcases h i hpos with hRS | hPX
        · rw [max_eq_left (by linarith : R i - S i ≤ 0), min_eq_left (le_max_left _ _), mul_zero]
        · rw [max_eq_left (by linarith : P i - |X i| ≤ 0), min_eq_right (le_max_left _ _), mul_zero]
  exact ⟨hsInf_OL, hsInf_Ca, hsInf_Pr, hsInf_Fu, hgap_eq, hvanish⟩

end Solution.MultistageQuantifierGap
