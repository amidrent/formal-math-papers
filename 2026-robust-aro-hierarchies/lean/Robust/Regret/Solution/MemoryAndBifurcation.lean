import Robust.Regret.Challenge
import Robust.Regret.Solution.ClairvoyantAndLower

/-!
# Parts III & IV Proof: Non-Markovian Memory Phase Transition & Switched-Gain Bifurcation

Proves Parts III and IV of `Challenge.sos_sdp_switched_linear_dynamic_regret`:
1. Exact terminal-vs-interior bottleneck bifurcation for the unit-gain integrator `a ≡ 1`:
   `γ*(T, 1, q) = q² * T / (1 + q * T) ↔ (T - 2) ≤ q * T`,
2. Exact non-Markovian memory phase transition in the terminal-bottleneck regime:
   a memoryless Markov state-feedback controller `u_t = -f_t * x_t` attains `γ*(T, 1, q)`
   iff `(T - 1)² ≤ 1 + q * T`,
3. Exact `T = 2` switched-gain bifurcation at `(a 1)² = 1 + q` and strict worst-case dynamic
   regret separation from certainty-equivalent `H₂`/LQR control whenever `a 1 ≠ 0`.
-/

noncomputable section

open scoped BigOperators
open Challenge Solution.ClairvoyantAndLower

namespace Solution.MemoryAndBifurcation

/-! ## Section 1: Part III — Unit-Gain Integrator Phase Diagram & Markov Memory Barrier -/

lemma unit_modeGain {T : ℕ} (t : Fin T) :
    modeGain (fun _ : Fin T => (1 : ℝ)) t = 1 := by
  simp [modeGain]

lemma unit_totalEnergy {T : ℕ} :
    totalEnergy (fun _ : Fin T => (1 : ℝ)) = (T : ℝ) := by
  simp [totalEnergy, unit_modeGain]

lemma unit_prefixEnergy {T : ℕ} (t : Fin T) :
    prefixEnergy (fun _ : Fin T => (1 : ℝ)) t = (t.val : ℝ) + 1 := by
  unfold prefixEnergy
  simp_rw [unit_modeGain, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter (fun i : Fin T => i.val ≤ t.val)).card = t.val + 1 := by
    have hbij :
        (Finset.univ.filter (fun i : Fin T => i.val ≤ t.val)).image Fin.val =
          Finset.range (t.val + 1) := by
      ext k
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; omega
      · intro hk; exact ⟨⟨k, by have := t.isLt; omega⟩, Nat.le_of_lt_succ hk, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
  rw [hcard]; push_cast; ring

lemma unit_suffixEnergy {T : ℕ} {k : ℕ} (hk : k ≤ T) :
    suffixEnergy (fun _ : Fin T => (1 : ℝ)) k = (T : ℝ) - (k : ℝ) := by
  unfold suffixEnergy
  simp_rw [unit_modeGain, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : (Finset.univ.filter (fun i : Fin T => k ≤ i.val)).card = T - k := by
    have hbij :
        (Finset.univ.filter (fun i : Fin T => k ≤ i.val)).image Fin.val =
          Finset.Ico k T := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨hi, i.isLt⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨m, h2⟩, h1, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Nat.card_Ico]
  rw [hcard, Nat.cast_sub hk]

lemma unit_bottleneckRegret {T : ℕ} (q : ℝ) (t : Fin T) :
    bottleneckRegret (fun _ : Fin T => (1 : ℝ)) q t =
      q ^ 2 * ((t.val : ℝ) + 1) * ((T : ℝ) - (t.val : ℝ)) /
        ((1 + q * (T : ℝ)) * (1 + q * ((T : ℝ) - 1 - (t.val : ℝ)))) := by
  unfold bottleneckRegret
  rw [unit_prefixEnergy, unit_totalEnergy, unit_suffixEnergy (Nat.le_of_lt t.isLt),
    unit_suffixEnergy t.isLt]
  push_cast
  congr 2; ring

lemma unit_bottleneck_last {T : ℕ} (hT : 0 < T) (q : ℝ) :
    bottleneckRegret (fun _ : Fin T => (1 : ℝ)) q ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩ =
      q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) := by
  rw [unit_bottleneckRegret]
  have h1 : 1 ≤ T := hT
  have hcast : ((T - 1 : ℕ) : ℝ) = (T : ℝ) - 1 := by rw [Nat.cast_sub h1]; simp
  rw [hcast]
  ring_nf

lemma unit_terminal_bottleneck_iff {T : ℕ} (hT : 0 < T) {q : ℝ} (hq : 0 < q) :
    minimaxDynamicRegret hT (fun _ => 1) q = q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) ↔
      (T : ℝ) - 2 ≤ q * (T : ℝ) := by
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
  have hlast : bottleneckRegret (fun _ : Fin T => (1 : ℝ)) q last =
      q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) := unit_bottleneck_last hT q
  have hdenT : 0 < 1 + q * (T : ℝ) := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    nlinarith
  constructor
  · intro hEq
    by_cases hT2 : 2 ≤ T
    · let tPrev : Fin T := ⟨T - 2, by omega⟩
      have hle : bottleneckRegret (fun _ : Fin T => (1 : ℝ)) q tPrev ≤
          q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) := by
        rw [← hEq]
        exact Finset.le_sup' (bottleneckRegret (fun _ : Fin T => (1 : ℝ)) q) (Finset.mem_univ tPrev)
      rw [unit_bottleneckRegret] at hle
      have hcast : ((T - 2 : ℕ) : ℝ) = (T : ℝ) - 2 := by rw [Nat.cast_sub hT2]; simp
      dsimp only [tPrev] at hle
      rw [hcast] at hle
      have hden1 : 0 < (1 + q * (T : ℝ)) * (1 + q * ((T : ℝ) - 1 - ((T : ℝ) - 2))) := by
        have : (T : ℝ) - 1 - ((T : ℝ) - 2) = 1 := by ring
        rw [this]; nlinarith
      rw [div_le_div_iff₀ hden1 hdenT] at hle
      have hdiff :
          q ^ 2 * ((T : ℝ) - 2 + 1) * ((T : ℝ) - ((T : ℝ) - 2)) * (1 + q * (T : ℝ)) -
            q ^ 2 * (T : ℝ) * ((1 + q * (T : ℝ)) * (1 + q * ((T : ℝ) - 1 - ((T : ℝ) - 2)))) =
          q ^ 2 * (1 + q * (T : ℝ)) * (((T : ℝ) - 2) - q * (T : ℝ)) := by ring
      have hpos : 0 < q ^ 2 * (1 + q * (T : ℝ)) := by positivity
      nlinarith
    · have hT1 : T = 1 := by omega
      subst hT1; norm_num; linarith
  · intro hcond
    apply le_antisymm
    · unfold minimaxDynamicRegret
      apply Finset.sup'_le
      intro t _
      rw [unit_bottleneckRegret]
      have ht_le : (t.val : ℝ) ≤ (T : ℝ) - 1 := by
        have : t.val + 1 ≤ T := t.isLt
        have hcast : ((t.val + 1 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast this
        push_cast at hcast; linarith
      have hrem : 0 ≤ (T : ℝ) - 1 - (t.val : ℝ) := by linarith
      have hden1 : 0 < (1 + q * (T : ℝ)) * (1 + q * ((T : ℝ) - 1 - (t.val : ℝ))) := by
        have h2 : 0 < 1 + q * ((T : ℝ) - 1 - (t.val : ℝ)) := by nlinarith
        exact mul_pos hdenT h2
      rw [div_le_div_iff₀ hden1 hdenT]
      have hdiff :
          q ^ 2 * (T : ℝ) * ((1 + q * (T : ℝ)) * (1 + q * ((T : ℝ) - 1 - (t.val : ℝ)))) -
            q ^ 2 * ((t.val : ℝ) + 1) * ((T : ℝ) - (t.val : ℝ)) * (1 + q * (T : ℝ)) =
          q ^ 2 * (1 + q * (T : ℝ)) * ((T : ℝ) - 1 - (t.val : ℝ)) * (q * (T : ℝ) - (t.val : ℝ)) := by
        ring
      by_cases hlast_t : t.val + 1 = T
      · have heq : (T : ℝ) - 1 - (t.val : ℝ) = 0 := by
          have hcast : ((t.val + 1 : ℕ) : ℝ) = (T : ℝ) := by exact_mod_cast hlast_t
          push_cast at hcast; linarith
        rw [heq] at hdiff ⊢
        simp only [mul_zero, zero_mul] at hdiff ⊢
        linarith
      · have ht2 : t.val + 2 ≤ T := by have := t.isLt; omega
        have ht2_r : (t.val : ℝ) ≤ (T : ℝ) - 2 := by
          have hcast : ((t.val + 2 : ℕ) : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht2
          push_cast at hcast; linarith
        have hpos : 0 ≤ q ^ 2 * (1 + q * (T : ℝ)) * ((T : ℝ) - 1 - (t.val : ℝ)) *
            (q * (T : ℝ) - (t.val : ℝ)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg q) (le_of_lt hdenT)) hrem) (by linarith)
        linarith
    · rw [← hlast]
      exact Finset.le_sup' (bottleneckRegret (fun _ : Fin T => (1 : ℝ)) q) (Finset.mem_univ last)

lemma markovState_zero {T : ℕ} (a f w : Fin T → ℝ) : markovState a f w 0 = 0 := rfl

lemma markovState_succ {T : ℕ} (a f w : Fin T → ℝ) (t : ℕ) :
    markovState a f w (t + 1) =
      if h : t < T then (a ⟨t, h⟩ - f ⟨t, h⟩) * markovState a f w t + w ⟨t, h⟩
      else markovState a f w t := rfl

lemma switchedState_eq_markovState {T : ℕ} (a f w : Fin T → ℝ) :
    ∀ k : ℕ, switchedState a (markovPolicy a f w) w k = markovState a f w k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [switchedState_succ, markovState_succ]
    split_ifs with hk
    · rw [ih]; unfold markovPolicy; ring
    · exact ih

/-- If a real quadratic `A * λ² + B * λ ≥ 0` for all `λ ∈ ℝ`, then `B = 0`. -/
lemma linear_coeff_zero_of_quad_nonneg {A B : ℝ}
    (h : ∀ lam : ℝ, 0 ≤ A * lam ^ 2 + B * lam) : B = 0 := by
  by_contra hB
  let c : ℝ := |A| + 1
  have hc_pos : 0 < c := by dsimp [c]; linarith [abs_nonneg A]
  let lam : ℝ := -B / (2 * c)
  have hval := h lam
  have hAc : A ≤ c := by dsimp [c]; linarith [le_abs_self A]
  have hle : A * lam ^ 2 + B * lam ≤ c * lam ^ 2 + B * lam := by
    have hm := mul_le_mul_of_nonneg_right hAc (sq_nonneg lam)
    linarith
  have hcalc : c * lam ^ 2 + B * lam = -B ^ 2 / (4 * c) := by
    dsimp [lam]; field_simp [ne_of_gt hc_pos]; ring
  have hneg : -B ^ 2 / (4 * c) < 0 := by
    have hB2 : 0 < B ^ 2 := sq_pos_of_ne_zero hB
    have h4c : 0 < 4 * c := by linarith
    exact div_neg_of_neg_of_pos (by linarith) h4c
  linarith

/-- Closed-form impulse response of `markovState (fun _ => 1) f` to a single impulse at `j`:
for `k > j`, `x_k(e_j) = ∏_{j < m < k} (1 - f m)`. -/
lemma markovState_unit_impulse {T : ℕ} (f : Fin T → ℝ) (j : Fin T) :
    ∀ k : ℕ, k ≤ T →
      markovState (fun _ : Fin T => (1 : ℝ)) f (Pi.single j (1 : ℝ)) k =
        if j.val < k then
          ∏ m ∈ Finset.univ.filter (fun m : Fin T => j.val < m.val ∧ m.val < k), (1 - f m)
        else 0 := by
  intro k
  induction k with
  | zero => intro _; simp [markovState_zero]
  | succ k ih =>
    intro hk1
    have hk : k < T := Nat.lt_of_succ_le hk1
    rw [markovState_succ]
    simp only [hk, ↓reduceDIte]
    rw [ih (Nat.le_of_lt hk)]
    by_cases hjk : j.val < k
    · have hjk1 : j.val < k + 1 := Nat.lt_succ_of_lt hjk
      have hne : (⟨k, hk⟩ : Fin T) ≠ j := by
        intro heq; have hv : k = j.val := congrArg Fin.val heq; omega
      simp only [hjk, hjk1, ↓reduceIte, Pi.single_eq_of_ne hne, add_zero]
      have hins :
          Finset.univ.filter (fun m : Fin T => j.val < m.val ∧ m.val < k + 1) =
            insert ⟨k, hk⟩ (Finset.univ.filter (fun m : Fin T => j.val < m.val ∧ m.val < k)) := by
        ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨k, hk⟩ : Fin T) ∉
          Finset.univ.filter (fun m : Fin T => j.val < m.val ∧ m.val < k) := by simp
      rw [hins, Finset.prod_insert hnot]
    · by_cases hjeq : j.val = k
      · have hjk1 : j.val < k + 1 := by omega
        have heq : (⟨k, hk⟩ : Fin T) = j := Fin.ext hjeq.symm
        simp only [hjk, hjk1, ↓reduceIte, heq, Pi.single_eq_same, mul_zero, zero_add]
        have hempty : Finset.univ.filter (fun m : Fin T => j.val < m.val ∧ m.val < k + 1) = ∅ := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]; omega
        rw [hempty, Finset.prod_empty]
      · have hnot1 : ¬ j.val < k + 1 := by omega
        have hne : (⟨k, hk⟩ : Fin T) ≠ j := by
          intro heq; have hv : k = j.val := congrArg Fin.val heq; omega
        simp only [hjk, hnot1, ↓reduceIte, Pi.single_eq_of_ne hne, mul_zero, add_zero]

/-- Linearity of `markovState` in the disturbance sequence `w`. -/
lemma markovState_add {T : ℕ} (a f w₁ w₂ : Fin T → ℝ) :
    ∀ k : ℕ, markovState a f (fun t => w₁ t + w₂ t) k =
      markovState a f w₁ k + markovState a f w₂ k := by
  intro k
  induction k with
  | zero => simp [markovState_zero]
  | succ k ih =>
    simp only [markovState_succ]
    split_ifs with hk
    · rw [ih]; ring
    · exact ih

lemma markovState_smul {T : ℕ} (a f w : Fin T → ℝ) (c : ℝ) :
    ∀ k : ℕ, markovState a f (fun t => c * w t) k = c * markovState a f w k := by
  intro k
  induction k with
  | zero => simp [markovState_zero]
  | succ k ih =>
    simp only [markovState_succ]
    split_ifs with hk
    · rw [ih]; ring
    · exact ih

lemma markovState_unit_zero_prefix {T : ℕ} (f w : Fin T → ℝ)
    (hf0 : ∀ t : Fin T, t.val + 1 < T → f t = 0) :
    ∀ k : ℕ, k ≤ T - 1 →
      markovState (fun _ : Fin T => (1 : ℝ)) f w k =
        ∑ i ∈ Finset.univ.filter (fun i : Fin T => i.val < k), w i := by
  intro k
  induction k with
  | zero => intro _; simp [markovState_zero]
  | succ k ih =>
    intro hk1
    have hkT : k < T := by omega
    have hk_lt : k + 1 < T := by omega
    rw [markovState_succ]
    simp only [hkT, ↓reduceDIte]
    rw [ih (by omega)]
    have hfk : f ⟨k, hkT⟩ = 0 := hf0 ⟨k, hkT⟩ hk_lt
    rw [hfk, sub_zero, one_mul]
    have hins :
        Finset.univ.filter (fun i : Fin T => i.val < k + 1) =
          insert ⟨k, hkT⟩ (Finset.univ.filter (fun i : Fin T => i.val < k)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨k, hkT⟩ : Fin T) ∉ Finset.univ.filter (fun i : Fin T => i.val < k) := by simp
    rw [hins, Finset.sum_insert hnot]
    ring

lemma markov_memory_phase_transition {T : ℕ} (hT : 0 < T) {q : ℝ} (hq : 0 < q)
    (hterm : (T : ℝ) - 2 ≤ q * (T : ℝ)) :
    (∃ f : Fin T → ℝ, ∀ w : Fin T → ℝ,
        switchedCost (fun _ => 1) q (markovPolicy (fun _ => 1) f w) w -
            clairvoyantOptCost (fun _ => 1) q w ≤
          minimaxDynamicRegret hT (fun _ => 1) q * ∑ t : Fin T, (w t) ^ 2) ↔
      ((T : ℝ) - 1) ^ 2 ≤ 1 + q * (T : ℝ) := by
  have hg_eq : minimaxDynamicRegret hT (fun _ => 1) q = q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) :=
    (unit_terminal_bottleneck_iff hT hq).mpr hterm
  rw [hg_eq]
  have hden_pos : 0 < 1 + q * (T : ℝ) := by
    have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    nlinarith
  have hden_ne : 1 + q * (T : ℝ) ≠ 0 := ne_of_gt hden_pos
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
  constructor
  · -- Forward direction: any optimal Markov f is uniquely forced to be terminal-only
    rintro ⟨f, hf⟩
    by_cases hT2 : 2 ≤ T
    · -- Step 1: For every j < T - 1, test w(λ) = λ e_j + e_last to force x_T(e_j) = 1/(1+q*T)
      have hxT_forced : ∀ j : Fin T, j.val < T - 1 →
          markovState (fun _ : Fin T => (1 : ℝ)) f (Pi.single j (1 : ℝ)) T =
            1 / (1 + q * (T : ℝ)) := by
        intro j hj
        let ej : Fin T → ℝ := Pi.single j (1 : ℝ)
        let eL : Fin T → ℝ := Pi.single last (1 : ℝ)
        have hj_ne_L : j ≠ last := by intro h; have := congrArg Fin.val h; dsimp [last] at this; omega
        have heL_pre : ∀ k : ℕ, k ≤ T - 1 → markovState (fun _ : Fin T => (1 : ℝ)) f eL k = 0 := by
          intro k hk
          rw [markovState_unit_impulse f last k (by omega), if_neg (by dsimp [last]; omega)]
        have heL_T : markovState (fun _ : Fin T => (1 : ℝ)) f eL T = 1 := by
          rw [markovState_unit_impulse f last T le_rfl, if_pos (by dsimp [last]; omega)]
          have hempty : Finset.univ.filter (fun m : Fin T => last.val < m.val ∧ m.val < T) = ∅ := by
            ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false, last]; have := m.isLt; omega
          rw [hempty, Finset.prod_empty]
        let xT := markovState (fun _ : Fin T => (1 : ℝ)) f ej T
        let Uj := ∑ t : Fin T, (markovPolicy (fun _ : Fin T => (1 : ℝ)) f ej t) ^ 2
        have hquad : ∀ lam : ℝ,
            0 ≤ (q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) - Uj - q * xT ^ 2 +
                  q / (1 + q * (T : ℝ))) * lam ^ 2 +
                (2 * q * (1 / (1 + q * (T : ℝ)) - xT)) * lam := by
          intro lam
          let w : Fin T → ℝ := fun t => lam * ej t + eL t
          have hreg := hf w
          rw [(clairvoyantOptCost_eq (fun _ => 1) hq w).1, unit_totalEnergy] at hreg
          have hsum_w : ∑ t : Fin T, modeGain (fun _ : Fin T => (1 : ℝ)) t * w t = lam + 1 := by
            simp_rw [unit_modeGain, one_mul]
            dsimp [w]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            have hs1 : ∑ t : Fin T, ej t = 1 := by simp [ej]
            have hs2 : ∑ t : Fin T, eL t = 1 := by simp [eL]
            rw [hs1, hs2]; ring
          have hsum_w2 : ∑ t : Fin T, (w t) ^ 2 = lam ^ 2 + 1 := by
            have hterm : ∀ t : Fin T, (w t) ^ 2 = lam ^ 2 * (ej t) ^ 2 + (eL t) ^ 2 := by
              intro t
              dsimp [w, ej, eL]
              by_cases h1 : t = j
              · subst h1; simp [hj_ne_L]
              · by_cases h2 : t = last
                · subst h2; simp [Ne.symm hj_ne_L]
                · simp [h1, h2]
            simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
            have hs1 : ∑ t : Fin T, (ej t) ^ 2 = 1 := by
              rw [Finset.sum_eq_single j]
              · simp [ej]
              · intro t _ htj; simp [ej, htj]
              · intro h; exact absurd (Finset.mem_univ j) h
            have hs2 : ∑ t : Fin T, (eL t) ^ 2 = 1 := by
              rw [Finset.sum_eq_single last]
              · simp [eL]
              · intro t _ htL; simp [eL, htL]
              · intro h; exact absurd (Finset.mem_univ last) h
            rw [hs1, hs2]; ring
          have hxT_w : switchedState (fun _ => 1) (markovPolicy (fun _ => 1) f w) w T =
              lam * xT + 1 := by
            rw [switchedState_eq_markovState]
            dsimp [w]
            rw [markovState_add, markovState_smul, heL_T]
          have hu2_w : ∑ t : Fin T, (markovPolicy (fun _ => 1) f w t) ^ 2 = lam ^ 2 * Uj := by
            dsimp [Uj]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro t _
            unfold markovPolicy
            dsimp [w]
            rw [markovState_add, markovState_smul, heL_pre t.val (by have := t.isLt; omega), add_zero]
            ring
          unfold switchedCost at hreg
          rw [hxT_w, hu2_w, hsum_w, hsum_w2] at hreg
          have hconst : q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) - q + q / (1 + q * (T : ℝ)) = 0 := by
            field_simp [hden_ne]; ring
          have hrew :
              q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) * (lam ^ 2 + 1) -
                  (lam ^ 2 * Uj + q * (lam * xT + 1) ^ 2 - q / (1 + q * (T : ℝ)) * (lam + 1) ^ 2) =
                (q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) - Uj - q * xT ^ 2 +
                  q / (1 + q * (T : ℝ))) * lam ^ 2 +
                (2 * q * (1 / (1 + q * (T : ℝ)) - xT)) * lam +
                (q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) - q + q / (1 + q * (T : ℝ))) := by
            ring
          linarith
        have hlin0 := linear_coeff_zero_of_quad_nonneg hquad
        have hq0 : 2 * q ≠ 0 := by linarith
        have hsub : 1 / (1 + q * (T : ℝ)) - xT = 0 := by
          rcases mul_eq_zero.mp hlin0 with h | h
          · exact absurd h hq0
          · exact h
        linarith
      -- Step 2: Deduce f last = q*T/(1+q*T) and f m = 0 for all 0 < m < T - 1
      have hprod_eq : ∀ j : Fin T, j.val < T - 1 →
          ∏ m ∈ Finset.univ.filter (fun m : Fin T => j.val < m.val), (1 - f m) =
            1 / (1 + q * (T : ℝ)) := by
        intro j hj
        have h := hxT_forced j hj
        rw [markovState_unit_impulse f j T le_rfl, if_pos j.isLt] at h
        have hfilt :
            Finset.univ.filter (fun m : Fin T => j.val < m.val ∧ m.val < T) =
              Finset.univ.filter (fun m : Fin T => j.val < m.val) := by
          ext m; simp
        rwa [hfilt] at h
      have hflast : f last = q * (T : ℝ) / (1 + q * (T : ℝ)) := by
        let prev : Fin T := ⟨T - 2, by omega⟩
        have h := hprod_eq prev (by dsimp [prev]; omega)
        have hsing : Finset.univ.filter (fun m : Fin T => prev.val < m.val) = {last} := by
          ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, prev, last]
          have := m.isLt; omega
        rw [hsing, Finset.prod_singleton] at h
        have h1 : 1 - 1 / (1 + q * (T : ℝ)) = q * (T : ℝ) / (1 + q * (T : ℝ)) := by
          field_simp [hden_ne]; ring
        linarith
      have hf_mid_zero : ∀ m : Fin T, 0 < m.val → m.val + 1 < T → f m = 0 := by
        intro m hm0 hm1
        let jm : Fin T := ⟨m.val - 1, by omega⟩
        have h1 := hprod_eq jm (by dsimp [jm]; omega)
        have h2 := hprod_eq m (by omega)
        have hins :
            Finset.univ.filter (fun r : Fin T => jm.val < r.val) =
              insert m (Finset.univ.filter (fun r : Fin T => m.val < r.val)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, jm]; omega
        have hnot : m ∉ Finset.univ.filter (fun r : Fin T => m.val < r.val) := by simp
        rw [hins, Finset.prod_insert hnot, h2] at h1
        have hinv_ne : (1 / (1 + q * (T : ℝ))) ≠ 0 := by positivity
        have h1m : 1 - f m = 1 := by
          have := mul_right_cancel₀ hinv_ne (by linarith : (1 - f m) * (1 / (1 + q * (T : ℝ))) = 1 * (1 / (1 + q * (T : ℝ))))
          exact this
        linarith
      -- Step 3: Evaluate on w_test = (1, ..., 1, 0) (first T - 1 entries = 1, last = 0)!
      let wTest : Fin T → ℝ := fun t => if t.val + 1 < T then 1 else 0
      -- Note: f 0 never affects markovState because markovState ... 0 = 0!
      let fClean : Fin T → ℝ := fun t => if t.val = 0 then 0 else f t
      have hclean_state : ∀ k : ℕ,
          markovState (fun _ : Fin T => (1 : ℝ)) f wTest k =
            markovState (fun _ : Fin T => (1 : ℝ)) fClean wTest k := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih =>
          simp only [markovState_succ]
          split_ifs with hk
          · rw [ih]
            by_cases hk0 : k = 0
            · subst hk0; simp [markovState_zero]
            · simp [fClean, hk0]
          · exact ih
      have hclean_pol : ∀ t : Fin T,
          markovPolicy (fun _ : Fin T => (1 : ℝ)) f wTest t =
            markovPolicy (fun _ : Fin T => (1 : ℝ)) fClean wTest t := by
        intro t
        unfold markovPolicy
        rw [hclean_state t.val]
        by_cases ht0 : t.val = 0
        · rw [ht0]; simp [markovState_zero]
        · simp [fClean, ht0]
      have hfClean0 : ∀ t : Fin T, t.val + 1 < T → fClean t = 0 := by
        intro t ht
        dsimp [fClean]
        split_ifs with ht0
        · rfl
        · exact hf_mid_zero t (Nat.pos_of_ne_zero ht0) ht
      have hcard_pre :
          (Finset.univ.filter (fun i : Fin T => i.val < T - 1)).card = T - 1 := by
        have hbij :
            (Finset.univ.filter (fun i : Fin T => i.val < T - 1)).image Fin.val =
              Finset.range (T - 1) := by
          ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
      have hstate_last :
          markovState (fun _ : Fin T => (1 : ℝ)) fClean wTest (T - 1) = (T : ℝ) - 1 := by
        rw [markovState_unit_zero_prefix fClean wTest hfClean0 (T - 1) le_rfl]
        have h1 : ∀ i ∈ Finset.univ.filter (fun i : Fin T => i.val < T - 1), wTest i = 1 := by
          intro i hi
          have : i.val < T - 1 := (Finset.mem_filter.mp hi).2
          simp [wTest, show i.val + 1 < T by omega]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard_pre, nsmul_eq_mul, mul_one,
          Nat.cast_sub (by omega : 1 ≤ T)]
        simp
      have hstate_T :
          switchedState (fun _ => 1) (markovPolicy (fun _ => 1) f wTest) wTest T =
            ((T : ℝ) - 1) / (1 + q * (T : ℝ)) := by
        rw [switchedState_eq_markovState, hclean_state T]
        have hTsucc : markovState (fun _ : Fin T => (1 : ℝ)) fClean wTest T =
            markovState (fun _ : Fin T => (1 : ℝ)) fClean wTest ((T - 1) + 1) :=
          congrArg (markovState (fun _ : Fin T => (1 : ℝ)) fClean wTest) (by omega)
        rw [hTsucc, markovState_succ]
        simp only [show T - 1 < T by omega, ↓reduceDIte]
        have hfl_clean : fClean ⟨T - 1, by omega⟩ = q * (T : ℝ) / (1 + q * (T : ℝ)) := by
          dsimp [fClean]
          rw [if_neg (by omega : T - 1 ≠ 0)]
          exact hflast
        have hw_last : wTest ⟨T - 1, by omega⟩ = 0 := by simp [wTest]; omega
        rw [hfl_clean, hstate_last, hw_last, add_zero]
        field_simp [hden_ne]; ring
      have hu2_test :
          ∑ t : Fin T, (markovPolicy (fun _ => 1) f wTest t) ^ 2 =
            (q * (T : ℝ) / (1 + q * (T : ℝ)) * ((T : ℝ) - 1)) ^ 2 := by
        simp_rw [hclean_pol]
        rw [Finset.sum_eq_single last]
        · unfold markovPolicy
          have hfl_clean : fClean last = q * (T : ℝ) / (1 + q * (T : ℝ)) := by
            dsimp [fClean, last]
            rw [if_neg (by omega : T - 1 ≠ 0)]
            exact hflast
          rw [hfl_clean]
          dsimp [last]
          rw [hstate_last]; ring
        · intro t _ htl
          unfold markovPolicy
          have htlt : t.val + 1 < T := by
            have := t.isLt; have hne : t.val ≠ T - 1 := fun h => htl (Fin.ext h); omega
          rw [hfClean0 t htlt]; ring
        · intro h; exact absurd (Finset.mem_univ last) h
      have hw_sum : ∑ t : Fin T, modeGain (fun _ : Fin T => (1 : ℝ)) t * wTest t = (T : ℝ) - 1 := by
        simp_rw [unit_modeGain, one_mul]
        have hfilt : ∑ t : Fin T, wTest t =
            ∑ t ∈ Finset.univ.filter (fun i : Fin T => i.val < T - 1), (1 : ℝ) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro t _; dsimp [wTest]
          by_cases h : t.val + 1 < T
          · rw [if_pos h, if_pos (by omega)]
          · rw [if_neg h, if_neg (by omega)]
        rw [hfilt, Finset.sum_const, hcard_pre, nsmul_eq_mul, mul_one,
          Nat.cast_sub (by omega : 1 ≤ T)]
        simp
      have hw_sq : ∑ t : Fin T, (wTest t) ^ 2 = (T : ℝ) - 1 := by
        have : ∀ t : Fin T, (wTest t) ^ 2 = wTest t := by
          intro t; dsimp [wTest]; split_ifs <;> norm_num
        simp_rw [this]
        simpa [unit_modeGain] using hw_sum
      have hreg := hf wTest
      rw [(clairvoyantOptCost_eq (fun _ => 1) hq wTest).1, unit_totalEnergy, hw_sum, hw_sq] at hreg
      unfold switchedCost at hreg
      rw [hstate_T, hu2_test] at hreg
      have hdiff :
          q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) * ((T : ℝ) - 1) -
            ((q * (T : ℝ) / (1 + q * (T : ℝ)) * ((T : ℝ) - 1)) ^ 2 +
              q * (((T : ℝ) - 1) / (1 + q * (T : ℝ))) ^ 2 -
              q / (1 + q * (T : ℝ)) * ((T : ℝ) - 1) ^ 2) =
          q ^ 2 * (T : ℝ) * ((T : ℝ) - 1) / (1 + q * (T : ℝ)) ^ 2 *
            (1 + q * (T : ℝ) - ((T : ℝ) - 1) ^ 2) := by
        field_simp [hden_ne]; ring
      have hfac_pos : 0 < q ^ 2 * (T : ℝ) * ((T : ℝ) - 1) / (1 + q * (T : ℝ)) ^ 2 := by
        have hT2r : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
        have hTm1 : 0 < (T : ℝ) - 1 := by linarith
        positivity
      have hnn : 0 ≤ q ^ 2 * (T : ℝ) * ((T : ℝ) - 1) / (1 + q * (T : ℝ)) ^ 2 *
          (1 + q * (T : ℝ) - ((T : ℝ) - 1) ^ 2) := by linarith
      nlinarith
    · have hT1 : T = 1 := by omega
      subst hT1; norm_num; linarith
  · -- Backward direction: explicit 1-step terminal Markov controller attains γ*
    intro hphase
    let fStar : Fin T → ℝ := fun t =>
      if t.val + 1 = T then q * (T : ℝ) / (1 + q * (T : ℝ)) else 0
    refine ⟨fStar, fun w => ?_⟩
    have hf0 : ∀ t : Fin T, t.val + 1 < T → fStar t = 0 := by
      intro t ht; dsimp [fStar]; rw [if_neg (by omega)]
    let preSet := Finset.univ.filter (fun i : Fin T => i.val < T - 1)
    let S := ∑ i ∈ preSet, w i
    let wL := w last
    have hstate_pre : markovState (fun _ : Fin T => (1 : ℝ)) fStar w (T - 1) = S :=
      markovState_unit_zero_prefix fStar w hf0 (T - 1) le_rfl
    have hstate_T :
        switchedState (fun _ => 1) (markovPolicy (fun _ => 1) fStar w) w T =
          S / (1 + q * (T : ℝ)) + wL := by
      rw [switchedState_eq_markovState]
      have hTsucc : markovState (fun _ : Fin T => (1 : ℝ)) fStar w T =
          markovState (fun _ : Fin T => (1 : ℝ)) fStar w ((T - 1) + 1) :=
        congrArg (markovState (fun _ : Fin T => (1 : ℝ)) fStar w) (by omega)
      rw [hTsucc, markovState_succ]
      simp only [show T - 1 < T by omega, ↓reduceDIte]
      have hfl : fStar ⟨T - 1, by omega⟩ = q * (T : ℝ) / (1 + q * (T : ℝ)) := by
        dsimp [fStar]; rw [if_pos (by omega)]
      rw [hfl, hstate_pre]
      change (1 - q * (T : ℝ) / (1 + q * (T : ℝ))) * S + wL = S / (1 + q * (T : ℝ)) + wL
      field_simp [hden_ne]; ring
    have hu2 :
        ∑ t : Fin T, (markovPolicy (fun _ => 1) fStar w t) ^ 2 =
          (q * (T : ℝ) / (1 + q * (T : ℝ)) * S) ^ 2 := by
      rw [Finset.sum_eq_single last]
      · unfold markovPolicy
        have hfl : fStar last = q * (T : ℝ) / (1 + q * (T : ℝ)) := by
          dsimp [fStar, last]; rw [if_pos (by omega)]
        rw [hfl]
        dsimp [last]
        rw [hstate_pre]; ring
      · intro t _ htl
        unfold markovPolicy
        have htlt : t.val + 1 < T := by
          have := t.isLt; have hne : t.val ≠ T - 1 := fun h => htl (Fin.ext h); omega
        rw [hf0 t htlt]; ring
      · intro h; exact absurd (Finset.mem_univ last) h
    have hsplit_univ : Finset.univ = insert last preSet := by
      ext t; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, preSet, last, true_iff]
      have := t.isLt; omega
    have hlast_not : last ∉ preSet := by simp [preSet, last]
    have hsum_w : ∑ t : Fin T, modeGain (fun _ : Fin T => (1 : ℝ)) t * w t = S + wL := by
      simp_rw [unit_modeGain, one_mul]
      rw [hsplit_univ, Finset.sum_insert hlast_not]; ring
    have hsum_w2 : ∑ t : Fin T, (w t) ^ 2 = (∑ i ∈ preSet, (w i) ^ 2) + wL ^ 2 := by
      rw [hsplit_univ, Finset.sum_insert hlast_not]; ring
    have hcard_pre : (preSet.card : ℝ) = (T : ℝ) - 1 := by
      have hbij : preSet.image Fin.val = Finset.range (T - 1) := by
        ext k; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range, preSet]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hk; exact ⟨⟨k, by omega⟩, hk, rfl⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range,
        Nat.cast_sub hT]
      simp
    have hCS : S ^ 2 ≤ ((T : ℝ) - 1) * ∑ i ∈ preSet, (w i) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq preSet (fun _ => (1 : ℝ)) w
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      rwa [hcard_pre] at h
    rw [(clairvoyantOptCost_eq (fun _ => 1) hq w).1, unit_totalEnergy, hsum_w, hsum_w2]
    unfold switchedCost
    rw [hstate_T, hu2]
    have hreg_eq :
        (q * (T : ℝ) / (1 + q * (T : ℝ)) * S) ^ 2 +
            q * (S / (1 + q * (T : ℝ)) + wL) ^ 2 -
            q / (1 + q * (T : ℝ)) * (S + wL) ^ 2 =
          q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) * wL ^ 2 +
            q ^ 2 * (T : ℝ) * ((T : ℝ) - 1) / (1 + q * (T : ℝ)) ^ 2 * S ^ 2 := by
      field_simp [hden_ne]; ring
    rw [hreg_eq]
    have hcoeff_nn : 0 ≤ q ^ 2 * (T : ℝ) * ((T : ℝ) - 1) / (1 + q * (T : ℝ)) ^ 2 := by
      have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
      have : 0 ≤ (T : ℝ) - 1 := by linarith
      positivity
    have hstep1 :
        q ^ 2 * (T : ℝ) * ((T : ℝ) - 1) / (1 + q * (T : ℝ)) ^ 2 * S ^ 2 ≤
          q ^ 2 * (T : ℝ) * ((T : ℝ) - 1) ^ 2 / (1 + q * (T : ℝ)) ^ 2 *
            ∑ i ∈ preSet, (w i) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hCS hcoeff_nn
      calc q ^ 2 * (T : ℝ) * ((T : ℝ) - 1) / (1 + q * (T : ℝ)) ^ 2 * S ^ 2
          ≤ q ^ 2 * (T : ℝ) * ((T : ℝ) - 1) / (1 + q * (T : ℝ)) ^ 2 *
              (((T : ℝ) - 1) * ∑ i ∈ preSet, (w i) ^ 2) := hm
        _ = q ^ 2 * (T : ℝ) * ((T : ℝ) - 1) ^ 2 / (1 + q * (T : ℝ)) ^ 2 *
              ∑ i ∈ preSet, (w i) ^ 2 := by ring
    have hstep2 :
        q ^ 2 * (T : ℝ) * ((T : ℝ) - 1) ^ 2 / (1 + q * (T : ℝ)) ^ 2 ≤
          q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hden_pos) hden_pos]
      have hpos : 0 ≤ q ^ 2 * (T : ℝ) * (1 + q * (T : ℝ)) := by positivity
      nlinarith
    have hsum_nn : 0 ≤ ∑ i ∈ preSet, (w i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hstep3 := mul_le_mul_of_nonneg_right hstep2 hsum_nn
    linarith

/-! ## Section 2: Part IV — `T = 2` Switched-Gain Bifurcation & Strict LQR Separation -/

lemma modeGain2_0 (a : Fin 2 → ℝ) : modeGain a 0 = a 1 := by
  unfold modeGain
  have hsing : Finset.univ.filter (fun s : Fin 2 => (0 : Fin 2).val < s.val) = {1} := by
    ext s; fin_cases s <;> simp
  rw [hsing, Finset.prod_singleton]

lemma modeGain2_1 (a : Fin 2 → ℝ) : modeGain a 1 = 1 := by
  unfold modeGain
  have hempty : Finset.univ.filter (fun s : Fin 2 => (1 : Fin 2).val < s.val) = ∅ := by
    ext s; fin_cases s <;> simp
  rw [hempty, Finset.prod_empty]

lemma totalEnergy2 (a : Fin 2 → ℝ) : totalEnergy a = (a 1) ^ 2 + 1 := by
  unfold totalEnergy
  rw [Fin.sum_univ_two, modeGain2_0, modeGain2_1]
  ring

lemma minimaxDynamicRegret2 (a : Fin 2 → ℝ) {q : ℝ} (hq : 0 < q) :
    minimaxDynamicRegret (by omega : 0 < 2) a q =
      q ^ 2 * ((a 1) ^ 2 + 1) / (1 + q * ((a 1) ^ 2 + 1)) * max 1 ((a 1) ^ 2 / (1 + q)) := by
  unfold minimaxDynamicRegret
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i; fin_cases i <;> simp
  have hsup : Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ (bottleneckRegret a q) =
      max (bottleneckRegret a q 0) (bottleneckRegret a q 1) := by
    apply le_antisymm
    · apply Finset.sup'_le; intro t _; fin_cases t
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (Finset.le_sup' _ (Finset.mem_univ 0)) (Finset.le_sup' _ (Finset.mem_univ 1))
  rw [hsup]
  have hb0 : bottleneckRegret a q 0 =
      q ^ 2 * ((a 1) ^ 2 + 1) / (1 + q * ((a 1) ^ 2 + 1)) * ((a 1) ^ 2 / (1 + q)) := by
    unfold bottleneckRegret prefixEnergy suffixEnergy
    rw [totalEnergy2]
    have hf0 : Finset.univ.filter (fun i : Fin 2 => i.val ≤ (0 : Fin 2).val) = {0} := by
      ext i; fin_cases i <;> simp
    have hs0 : Finset.univ.filter (fun i : Fin 2 => (0 : Fin 2).val ≤ i.val) = Finset.univ := by
      ext i; fin_cases i <;> simp
    have hs1 : Finset.univ.filter (fun i : Fin 2 => (0 : Fin 2).val + 1 ≤ i.val) = {1} := by
      ext i; fin_cases i <;> simp
    rw [hf0, hs0, hs1, Finset.sum_singleton, Finset.sum_singleton, Fin.sum_univ_two,
      modeGain2_0, modeGain2_1]
    have h1 : 1 + q ≠ 0 := by linarith
    have h2 : 1 + q * ((a 1) ^ 2 + 1) ≠ 0 := by nlinarith [sq_nonneg (a 1)]
    field_simp [h1, h2]
  have hb1 : bottleneckRegret a q 1 =
      q ^ 2 * ((a 1) ^ 2 + 1) / (1 + q * ((a 1) ^ 2 + 1)) * 1 := by
    unfold bottleneckRegret prefixEnergy suffixEnergy
    rw [totalEnergy2]
    have hf1 : Finset.univ.filter (fun i : Fin 2 => i.val ≤ (1 : Fin 2).val) = Finset.univ := by
      ext i; fin_cases i <;> simp
    have hs1 : Finset.univ.filter (fun i : Fin 2 => (1 : Fin 2).val ≤ i.val) = {1} := by
      ext i; fin_cases i <;> simp
    have hs2 : Finset.univ.filter (fun i : Fin 2 => (1 : Fin 2).val + 1 ≤ i.val) = ∅ := by
      ext i; fin_cases i <;> simp
    rw [hf1, hs1, hs2, Finset.sum_singleton, Finset.sum_empty, Fin.sum_univ_two,
      modeGain2_0, modeGain2_1]
    have h2 : 1 + q * ((a 1) ^ 2 + 1) ≠ 0 := by nlinarith [sq_nonneg (a 1)]
    field_simp [h2]
    ring
  rw [hb0, hb1, max_comm]
  have hfac_nn : 0 ≤ q ^ 2 * ((a 1) ^ 2 + 1) / (1 + q * ((a 1) ^ 2 + 1)) := by
    have h2 : 0 < 1 + q * ((a 1) ^ 2 + 1) := by nlinarith [sq_nonneg (a 1)]
    positivity
  rw [← mul_max_of_nonneg _ _ hfac_nn]

lemma lqr2_strict_separation (a : Fin 2 → ℝ) {q : ℝ} (hq : 0 < q) (ha1 : a 1 ≠ 0) :
    ∃ w : Fin 2 → ℝ,
      minimaxDynamicRegret (by omega : 0 < 2) a q * (∑ t : Fin 2, (w t) ^ 2) <
        switchedCost a q (lqrPolicy2 a q w) w - clairvoyantOptCost a q w := by
  set α := a 1
  have h1q : 0 < 1 + q := by linarith
  have hden : 0 < 1 + q * (α ^ 2 + 1) := by nlinarith [sq_nonneg α]
  have h1q_ne : 1 + q ≠ 0 := ne_of_gt h1q
  have hden_ne : 1 + q * (α ^ 2 + 1) ≠ 0 := ne_of_gt hden
  -- Exact quadratic form for LQR regret at T = 2
  have hlqr_reg : ∀ w : Fin 2 → ℝ,
      switchedCost a q (lqrPolicy2 a q w) w - clairvoyantOptCost a q w =
        (q * α ^ 2 / (1 + q) - q * α ^ 2 / (1 + q * (α ^ 2 + 1))) * (w 0) ^ 2 +
        2 * (q ^ 2 * α ^ 3 / ((1 + q) * (1 + q * (α ^ 2 + 1)))) * w 0 * w 1 +
        (q ^ 2 * (α ^ 2 + 1) / (1 + q * (α ^ 2 + 1))) * (w 1) ^ 2 := by
    intro w
    rw [(clairvoyantOptCost_eq a hq w).1, totalEnergy2]
    unfold switchedCost
    rw [switchedState_terminal, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
      modeGain2_0, modeGain2_1]
    simp only [lqrPolicy2, Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    dsimp only [α]
    field_simp [h1q_ne, hden_ne]
    ring
  rw [minimaxDynamicRegret2 a hq]
  let g1 := q ^ 2 * (α ^ 2 + 1) / (1 + q * (α ^ 2 + 1))
  let g2 := g1 * (α ^ 2 / (1 + q))
  let R00 := q * α ^ 2 / (1 + q) - q * α ^ 2 / (1 + q * (α ^ 2 + 1))
  let R01 := q ^ 2 * α ^ 3 / ((1 + q) * (1 + q * (α ^ 2 + 1)))
  have hR01_ne : R01 ≠ 0 := by
    dsimp [R01]; positivity
  rcases le_or_gt (α ^ 2) (1 + q) with hle | hgt
  · -- Regime 1: α² ≤ 1 + q ⇒ γ* = g1 = R11, pick w = ![R01, (g1 - R00 + 1) / 2]
    have hmax : max 1 (α ^ 2 / (1 + q)) = 1 := max_eq_left ((div_le_one h1q).mpr hle)
    rw [hmax, mul_one]
    let w : Fin 2 → ℝ := ![R01, (g1 - R00 + 1) / 2]
    refine ⟨w, ?_⟩
    rw [hlqr_reg w, Fin.sum_univ_two]
    have hw0 : w 0 = R01 := rfl
    have hw1 : w 1 = (g1 - R00 + 1) / 2 := rfl
    rw [hw0, hw1]
    have hdiff :
        (R00 * R01 ^ 2 + 2 * R01 * R01 * ((g1 - R00 + 1) / 2) + g1 * ((g1 - R00 + 1) / 2) ^ 2) -
          g1 * (R01 ^ 2 + ((g1 - R00 + 1) / 2) ^ 2) = R01 ^ 2 := by ring
    have hpos : 0 < R01 ^ 2 := sq_pos_of_ne_zero hR01_ne
    dsimp only [g1, R00, R01] at hdiff hpos ⊢
    linarith
  · -- Regime 2: α² > 1 + q ⇒ γ* = g2 > g1, Schur-complement witness w = ![g2 - g1, R01]
    have hmax : max 1 (α ^ 2 / (1 + q)) = α ^ 2 / (1 + q) :=
      max_eq_right (le_of_lt ((one_lt_div h1q).mpr hgt))
    rw [hmax]
    let s : ℝ := g2 - g1
    have hs_pos : 0 < s := by
      dsimp [s, g2, g1]
      have hgt1 : 1 < α ^ 2 / (1 + q) := (one_lt_div h1q).mpr hgt
      have hg1_pos : 0 < q ^ 2 * (α ^ 2 + 1) / (1 + q * (α ^ 2 + 1)) := by positivity
      nlinarith
    let w : Fin 2 → ℝ := ![s, R01]
    refine ⟨w, ?_⟩
    rw [hlqr_reg w, Fin.sum_univ_two]
    have hw0 : w 0 = s := rfl
    have hw1 : w 1 = R01 := rfl
    rw [hw0, hw1]
    have hdet :
        (g2 - R00) * s - R01 ^ 2 =
          -(α ^ 2 * q ^ 4 / ((1 + q) ^ 2 * (1 + q * (α ^ 2 + 1)))) := by
      dsimp [s, g2, g1, R00, R01]
      field_simp [h1q_ne, hden_ne]
      ring
    have hdet_neg : (g2 - R00) * s - R01 ^ 2 < 0 := by
      rw [hdet]
      have hα2 : 0 < α ^ 2 := sq_pos_of_ne_zero ha1
      have hpos : 0 < α ^ 2 * q ^ 4 / ((1 + q) ^ 2 * (1 + q * (α ^ 2 + 1))) := by positivity
      linarith
    have hquad :
        (R00 * s ^ 2 + 2 * R01 * s * R01 + g1 * R01 ^ 2) - g2 * (s ^ 2 + R01 ^ 2) =
          -s * ((g2 - R00) * s - R01 ^ 2) := by
      dsimp [s]; ring
    dsimp only [g2, g1, R00, R01] at hquad hdet_neg hs_pos ⊢
    nlinarith

/-! ## Section 3: Assembly of Parts III and IV -/

theorem part3_non_markovian_phase_transition :
    ∀ (T : ℕ) (hT : 0 < T) (q : ℝ), 0 < q →
      (minimaxDynamicRegret hT (fun _ => 1) q = q ^ 2 * (T : ℝ) / (1 + q * (T : ℝ)) ↔
        (T : ℝ) - 2 ≤ q * (T : ℝ)) ∧
      ((T : ℝ) - 2 ≤ q * (T : ℝ) →
        ((∃ f : Fin T → ℝ, ∀ w : Fin T → ℝ,
            switchedCost (fun _ => 1) q (markovPolicy (fun _ => 1) f w) w -
                clairvoyantOptCost (fun _ => 1) q w ≤
              minimaxDynamicRegret hT (fun _ => 1) q * ∑ t : Fin T, (w t) ^ 2) ↔
          ((T : ℝ) - 1) ^ 2 ≤ 1 + q * (T : ℝ))) :=
  fun _ hT _ hq =>
    ⟨unit_terminal_bottleneck_iff hT hq, fun ht => markov_memory_phase_transition hT hq ht⟩

theorem part4_switched_bifurcation_and_lqr_gap :
    ∀ (a : Fin 2 → ℝ) (q : ℝ), 0 < q →
      minimaxDynamicRegret (by omega : 0 < 2) a q =
        q ^ 2 * ((a 1) ^ 2 + 1) / (1 + q * ((a 1) ^ 2 + 1)) * max 1 ((a 1) ^ 2 / (1 + q)) ∧
      (a 1 ≠ 0 →
        ∃ w : Fin 2 → ℝ,
          minimaxDynamicRegret (by omega : 0 < 2) a q * (∑ t : Fin 2, (w t) ^ 2) <
            switchedCost a q (lqrPolicy2 a q w) w - clairvoyantOptCost a q w) :=
  fun a _ hq => ⟨minimaxDynamicRegret2 a hq, fun ha1 => lqr2_strict_separation a hq ha1⟩

end Solution.MemoryAndBifurcation
