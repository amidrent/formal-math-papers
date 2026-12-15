import Robust.Regret.Challenge

/-!
# Part I Proof: Exact Clairvoyant Benchmark & Universal Nonlinear Causal Lower Bound

Proves Part I of `Challenge.sos_sdp_switched_linear_dynamic_regret`:
1. Exact terminal state expansion `switchedState a u w T = ∑ t, modeGain a t * (u t + w t)`,
2. Exact rank-1 quadratic completion around the clairvoyant optimum `u*(w)`, proving
   `clairvoyantOptCost a q w = (q / (1 + q * A_T)) * (∑ t, modeGain a t * w t)²` and attainment,
3. Exact quadratic regret representation `switchedCost a q u w - clairvoyantOptCost a q w = Q(u - u*(w))`,
4. Universal nonlinear strictly causal lower bound `minimaxDynamicRegret hT a q ≤ γ` via the
   2-point symmetric suffix disturbance pair `±w^{(t)}`, midpoint quadratic convexity, and
   exact Cauchy–Schwarz prefix/suffix cancellation.
-/

noncomputable section

open scoped BigOperators
open Challenge

namespace Solution.ClairvoyantAndLower

/-! ## Section 1: Exact Switched-Mode Terminal Expansion & Energy Identities -/

/-- Partial switched mode product `∏_{t < s < k} a_s` from step `t` to step `k`. -/
def partialGain {T : ℕ} (a : Fin T → ℝ) (t : Fin T) (k : ℕ) : ℝ :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin T => t.val < s.val ∧ s.val < k), a s

lemma partialGain_eq_modeGain {T : ℕ} (a : Fin T → ℝ) (t : Fin T) :
    partialGain a t T = modeGain a t := by
  unfold partialGain modeGain
  congr 1
  ext s
  simp

lemma partialGain_self {T : ℕ} (a : Fin T → ℝ) (t : Fin T) :
    partialGain a t (t.val + 1) = 1 := by
  unfold partialGain
  have hempty : Finset.univ.filter (fun s : Fin T => t.val < s.val ∧ s.val < t.val + 1) = ∅ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    omega
  rw [hempty, Finset.prod_empty]

lemma partialGain_succ {T : ℕ} (a : Fin T → ℝ) (t : Fin T) {k : ℕ} (hk : k < T) (htk : t.val < k) :
    partialGain a t (k + 1) = a ⟨k, hk⟩ * partialGain a t k := by
  unfold partialGain
  have hins :
      Finset.univ.filter (fun s : Fin T => t.val < s.val ∧ s.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun s : Fin T => t.val < s.val ∧ s.val < k)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotmem :
      (⟨k, hk⟩ : Fin T) ∉ Finset.univ.filter (fun s : Fin T => t.val < s.val ∧ s.val < k) := by
    simp
  rw [hins, Finset.prod_insert hnotmem]

lemma switchedState_zero {T : ℕ} (a u w : Fin T → ℝ) : switchedState a u w 0 = 0 := rfl

lemma switchedState_succ {T : ℕ} (a u w : Fin T → ℝ) (t : ℕ) :
    switchedState a u w (t + 1) =
      if h : t < T then a ⟨t, h⟩ * switchedState a u w t + u ⟨t, h⟩ + w ⟨t, h⟩
      else switchedState a u w t := rfl

lemma switchedState_partial {T : ℕ} (a u w : Fin T → ℝ) :
    ∀ k : ℕ, k ≤ T →
      switchedState a u w k =
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k),
          partialGain a t k * (u t + w t) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [switchedState_zero]
  | succ k ih =>
    intro hk1
    have hk : k < T := Nat.lt_of_succ_le hk1
    rw [switchedState_succ]
    simp only [hk, ↓reduceDIte]
    rw [ih (Nat.le_of_lt hk), Finset.mul_sum]
    have hsplit :
        Finset.univ.filter (fun t : Fin T => t.val < k + 1) =
          insert ⟨k, hk⟩ (Finset.univ.filter (fun t : Fin T => t.val < k)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨k, hk⟩ : Fin T) ∉ Finset.univ.filter (fun t : Fin T => t.val < k) := by simp
    rw [hsplit, Finset.sum_insert hnot, partialGain_self a ⟨k, hk⟩, one_mul]
    have hcongr :
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k),
          a ⟨k, hk⟩ * (partialGain a t k * (u t + w t)) =
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k),
          partialGain a t (k + 1) * (u t + w t) := by
      apply Finset.sum_congr rfl
      intro t ht
      have htk : t.val < k := (Finset.mem_filter.mp ht).2
      rw [partialGain_succ a t hk htk, mul_assoc]
    rw [hcongr]
    ring

/-- Exact terminal state expansion for arbitrary switched dynamics `x_{t+1} = a_t x_t + u_t + w_t`. -/
lemma switchedState_terminal {T : ℕ} (a u w : Fin T → ℝ) :
    switchedState a u w T = ∑ t : Fin T, modeGain a t * (u t + w t) := by
  rw [switchedState_partial a u w T le_rfl]
  have hall : Finset.univ.filter (fun t : Fin T => t.val < T) = Finset.univ := by
    ext t; simp
  rw [hall]
  apply Finset.sum_congr rfl
  intro t _
  rw [partialGain_eq_modeGain]

lemma modeGain_last {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) :
    modeGain a ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩ = 1 := by
  unfold modeGain
  have hempty : Finset.univ.filter (fun s : Fin T => T - 1 < s.val) = ∅ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := s.isLt; omega
  rw [hempty, Finset.prod_empty]

lemma suffixEnergy_zero {T : ℕ} (a : Fin T → ℝ) :
    suffixEnergy a 0 = totalEnergy a := by
  unfold suffixEnergy totalEnergy
  congr 1; ext i; simp

lemma suffixEnergy_end {T : ℕ} (a : Fin T → ℝ) :
    suffixEnergy a T = 0 := by
  unfold suffixEnergy
  have hempty : Finset.univ.filter (fun i : Fin T => T ≤ i.val) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    have := i.isLt; omega
  rw [hempty, Finset.sum_empty]

lemma suffixEnergy_step {T : ℕ} (a : Fin T → ℝ) (t : Fin T) :
    suffixEnergy a t.val = (modeGain a t) ^ 2 + suffixEnergy a (t.val + 1) := by
  unfold suffixEnergy
  have hsplit :
      Finset.univ.filter (fun i : Fin T => t.val ≤ i.val) =
        insert t (Finset.univ.filter (fun i : Fin T => t.val + 1 ≤ i.val)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : t ∉ Finset.univ.filter (fun i : Fin T => t.val + 1 ≤ i.val) := by simp
  rw [hsplit, Finset.sum_insert hnot]

lemma prefix_add_suffix_next {T : ℕ} (a : Fin T → ℝ) (t : Fin T) :
    prefixEnergy a t + suffixEnergy a (t.val + 1) = totalEnergy a := by
  unfold prefixEnergy suffixEnergy totalEnergy
  have hdisj :
      Disjoint
        (Finset.univ.filter (fun i : Fin T => i.val ≤ t.val))
        (Finset.univ.filter (fun i : Fin T => t.val + 1 ≤ i.val)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion :
      Finset.univ.filter (fun i : Fin T => i.val ≤ t.val) ∪
        Finset.univ.filter (fun i : Fin T => t.val + 1 ≤ i.val) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [← Finset.sum_union hdisj, hunion]

lemma suffixEnergy_ge_one {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (t : Fin T) :
    1 ≤ suffixEnergy a t.val := by
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
  have hmem : last ∈ Finset.univ.filter (fun i : Fin T => t.val ≤ i.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, last]
    have := t.isLt; omega
  have hle : (modeGain a last) ^ 2 ≤ suffixEnergy a t.val :=
    Finset.single_le_sum (fun i _ => sq_nonneg (modeGain a i)) hmem
  rw [modeGain_last hT a, one_pow] at hle
  exact hle

lemma totalEnergy_ge_one {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) :
    1 ≤ totalEnergy a := by
  rw [← suffixEnergy_zero]
  exact suffixEnergy_ge_one hT a ⟨0, hT⟩

lemma suffixEnergy_nonneg {T : ℕ} (a : Fin T → ℝ) (k : ℕ) :
    0 ≤ suffixEnergy a k :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma prefixEnergy_nonneg {T : ℕ} (a : Fin T → ℝ) (t : Fin T) :
    0 ≤ prefixEnergy a t :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-! ## Section 2: Exact Rank-1 Clairvoyant Benchmark & Quadratic Regret Completion -/

/-- Exact clairvoyant optimal control `u*_t(w) = -(q / (1 + q * A_T)) * α_t * (∑ s, α_s * w_s)`. -/
def clairvoyantOptControl {T : ℕ} (a : Fin T → ℝ) (q : ℝ) (w : Fin T → ℝ) (t : Fin T) : ℝ :=
  -(q / (1 + q * totalEnergy a)) * modeGain a t * (∑ s : Fin T, modeGain a s * w s)

/-- Exact rank-1 quadratic completion:
`J(u, w) - (q/(1+q*A_T)) * (∑ α_s w_s)² = ∑ (u_t - u*_t)² + q * (∑ α_t (u_t - u*_t))²`. -/
lemma switchedCost_sub_clairvoyant_eq {T : ℕ} (a : Fin T → ℝ) {q : ℝ} (hq : 0 < q)
    (u w : Fin T → ℝ) :
    let uStar := clairvoyantOptControl a q w
    switchedCost a q u w -
        q / (1 + q * totalEnergy a) * (∑ t : Fin T, modeGain a t * w t) ^ 2 =
      (∑ t : Fin T, (u t - uStar t) ^ 2) +
        q * (∑ t : Fin T, modeGain a t * (u t - uStar t)) ^ 2 := by
  intro uStar
  have hAt0 : 0 ≤ totalEnergy a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hden : 1 + q * totalEnergy a ≠ 0 := by nlinarith
  set S_w := ∑ t : Fin T, modeGain a t * w t
  set S_u := ∑ t : Fin T, modeGain a t * u t
  set A := totalEnergy a
  set lam := q / (1 + q * A)
  have huStar_eq : ∀ t : Fin T, uStar t = -lam * modeGain a t * S_w := fun _ => rfl
  have hsum_uStar_sq : ∑ t : Fin T, (uStar t) ^ 2 = lam ^ 2 * S_w ^ 2 * A := by
    have hterm : ∀ t : Fin T, (uStar t) ^ 2 = (lam ^ 2 * S_w ^ 2) * (modeGain a t) ^ 2 := by
      intro t; rw [huStar_eq t]; ring
    simp_rw [hterm, ← Finset.mul_sum]; rfl
  have hsum_cross : ∑ t : Fin T, u t * uStar t = -lam * S_w * S_u := by
    have hterm : ∀ t : Fin T, u t * uStar t = (-lam * S_w) * (modeGain a t * u t) := by
      intro t; rw [huStar_eq t]; ring
    simp_rw [hterm, ← Finset.mul_sum]; rfl
  have hsum_a_uStar : ∑ t : Fin T, modeGain a t * uStar t = -lam * S_w * A := by
    have hterm : ∀ t : Fin T, modeGain a t * uStar t = (-lam * S_w) * (modeGain a t) ^ 2 := by
      intro t; rw [huStar_eq t]; ring
    simp_rw [hterm, ← Finset.mul_sum]; rfl
  have hsum_diff_sq :
      ∑ t : Fin T, (u t - uStar t) ^ 2 =
        (∑ t : Fin T, (u t) ^ 2) - 2 * (∑ t : Fin T, u t * uStar t) +
          ∑ t : Fin T, (uStar t) ^ 2 := by
    have hterm : ∀ t : Fin T, (u t - uStar t) ^ 2 = (u t) ^ 2 - 2 * (u t * uStar t) + (uStar t) ^ 2 :=
      fun t => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_a_diff :
      ∑ t : Fin T, modeGain a t * (u t - uStar t) = S_u + lam * S_w * A := by
    have hterm : ∀ t : Fin T, modeGain a t * (u t - uStar t) =
        modeGain a t * u t - modeGain a t * uStar t := fun t => by ring
    simp_rw [hterm, Finset.sum_sub_distrib, hsum_a_uStar]
    ring
  have hterm_state : switchedState a u w T = S_u + S_w := by
    rw [switchedState_terminal]
    have hterm : ∀ t : Fin T, modeGain a t * (u t + w t) =
        modeGain a t * u t + modeGain a t * w t := fun t => by ring
    simp_rw [hterm, Finset.sum_add_distrib]; rfl
  unfold switchedCost
  rw [hterm_state, hsum_diff_sq, hsum_cross, hsum_uStar_sq, hsum_a_diff]
  dsimp only [lam]
  field_simp [hden]
  ring

lemma clairvoyantOptCost_eq {T : ℕ} (a : Fin T → ℝ) {q : ℝ} (hq : 0 < q) (w : Fin T → ℝ) :
    clairvoyantOptCost a q w =
      q / (1 + q * totalEnergy a) * (∑ t : Fin T, modeGain a t * w t) ^ 2 ∧
    ∃ u : Fin T → ℝ, switchedCost a q u w = clairvoyantOptCost a q w := by
  let opt := q / (1 + q * totalEnergy a) * (∑ t : Fin T, modeGain a t * w t) ^ 2
  have hge : ∀ c ∈ { c : ℝ | ∃ u : Fin T → ℝ, c = switchedCost a q u w }, opt ≤ c := by
    rintro c ⟨u, rfl⟩
    have hcomp := switchedCost_sub_clairvoyant_eq a hq u w
    have hnn1 : 0 ≤ ∑ t : Fin T, (u t - clairvoyantOptControl a q w t) ^ 2 :=
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hnn2 : 0 ≤ q * (∑ t : Fin T, modeGain a t * (u t - clairvoyantOptControl a q w t)) ^ 2 :=
      mul_nonneg (le_of_lt hq) (sq_nonneg _)
    dsimp [opt]
    linarith
  have hatt : switchedCost a q (clairvoyantOptControl a q w) w = opt := by
    have hcomp := switchedCost_sub_clairvoyant_eq a hq (clairvoyantOptControl a q w) w
    simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero,
      add_zero] at hcomp
    dsimp [opt]
    linarith
  have hmem : opt ∈ { c : ℝ | ∃ u : Fin T → ℝ, c = switchedCost a q u w } :=
    ⟨clairvoyantOptControl a q w, hatt.symm⟩
  have hsInf : clairvoyantOptCost a q w = opt :=
    le_antisymm (csInf_le ⟨opt, hge⟩ hmem) (le_csInf ⟨opt, hmem⟩ hge)
  exact ⟨hsInf, clairvoyantOptControl a q w, by rw [hatt, hsInf]⟩

/-! ## Section 3: Universal Nonlinear Strictly Causal Lower Bound -/

/-- Exact scalar Cauchy–Schwarz suffix lower bound:
if `C² ≤ S * E` and `0 < q, 0 ≤ S, 0 ≤ E`, then `q * B² / (1 + q * S) ≤ E + q * (B + C)²`. -/
lemma suffix_quadratic_lower {q S E B C : ℝ} (hq : 0 < q) (hS : 0 ≤ S) (hE : 0 ≤ E)
    (hCS : C ^ 2 ≤ S * E) :
    q * B ^ 2 / (1 + q * S) ≤ E + q * (B + C) ^ 2 := by
  have hden : 0 < 1 + q * S := by nlinarith
  rw [div_le_iff₀ hden]
  rcases eq_or_lt_of_le hS with hS0 | hSpos
  · rw [← hS0] at hCS ⊢
    have hC0 : C = 0 := by nlinarith [sq_nonneg C]
    rw [hC0]; nlinarith
  · -- Multiply by S > 0: S * ((E + q*(B+C)^2)*(1 + q*S) - q*B^2)
    --   = (1 + q*S)*(S*E - C^2) + ((1 + q*S)*C + q*S*B)^2 ≥ 0!
    have hmul :
        S * ((E + q * (B + C) ^ 2) * (1 + q * S) - q * B ^ 2) =
          (1 + q * S) * (S * E - C ^ 2) + ((1 + q * S) * C + q * S * B) ^ 2 := by
      ring
    have hnn : 0 ≤ S * ((E + q * (B + C) ^ 2) * (1 + q * S) - q * B ^ 2) := by
      rw [hmul]
      exact add_nonneg (mul_nonneg (le_of_lt hden) (by linarith)) (sq_nonneg _)
    nlinarith

/-- For every stage `t : Fin T`, every strictly causal (possibly nonlinear) controller `π`
satisfies `bottleneckRegret a q t ≤ γ`. -/
lemma bottleneck_lower_of_strictlyCausal {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) {q : ℝ} (hq : 0 < q)
    (π : (Fin T → ℝ) → (Fin T → ℝ)) (γ : ℝ)
    (hcausal : StrictlyCausal π)
    (hreg : ∀ w : Fin T → ℝ,
      switchedCost a q (π w) w - clairvoyantOptCost a q w ≤ γ * ∑ i : Fin T, (w i) ^ 2)
    (t : Fin T) :
    bottleneckRegret a q t ≤ γ := by
  -- 2-point symmetric suffix disturbance pair `±wP` supported on `{i ≥ t}`
  let wP : Fin T → ℝ := fun i => if t.val ≤ i.val then modeGain a i else 0
  let wM : Fin T → ℝ := fun i => -wP i
  have hwP_norm : ∑ i : Fin T, (wP i) ^ 2 = suffixEnergy a t.val := by
    unfold suffixEnergy
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _; dsimp [wP]; split_ifs <;> ring
  have hwM_norm : ∑ i : Fin T, (wM i) ^ 2 = suffixEnergy a t.val := by
    have : ∀ i : Fin T, (wM i) ^ 2 = (wP i) ^ 2 := fun i => by dsimp [wM]; ring
    simp_rw [this]; exact hwP_norm
  have hwP_proj : ∑ i : Fin T, modeGain a i * wP i = suffixEnergy a t.val := by
    unfold suffixEnergy
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _; dsimp [wP]; split_ifs <;> ring
  have hwM_proj : ∑ i : Fin T, modeGain a i * wM i = -suffixEnergy a t.val := by
    have : ∀ i : Fin T, modeGain a i * wM i = -(modeGain a i * wP i) := fun i => by dsimp [wM]; ring
    simp_rw [this, Finset.sum_neg_distrib, hwP_proj]
  -- By strict causality, π(wP) and π(wM) coincide on all i ≤ t
  have hagree : ∀ i : Fin T, i.val ≤ t.val → π wP i = π wM i := by
    intro i hi
    apply hcausal i wP wM
    intro s hs
    have hnot : ¬ t.val ≤ s.val := by omega
    simp only [wM, wP, hnot, ↓reduceIte, neg_zero]
  let uP := π wP
  let uM := π wM
  let uStarP := clairvoyantOptControl a q wP
  let uStarM := clairvoyantOptControl a q wM
  have huStarM_neg : ∀ i : Fin T, uStarM i = -uStarP i := by
    intro i
    dsimp [uStarM, uStarP, clairvoyantOptControl]
    rw [hwM_proj, hwP_proj]; ring
  let z : Fin T → ℝ := fun i => (uP i - uM i) / 2 - uStarP i
  let v : Fin T → ℝ := fun i => (uP i + uM i) / 2
  have hregP := hreg wP
  have hregM := hreg wM
  rw [(clairvoyantOptCost_eq a hq wP).1, switchedCost_sub_clairvoyant_eq a hq uP wP, hwP_norm] at hregP
  rw [(clairvoyantOptCost_eq a hq wM).1, switchedCost_sub_clairvoyant_eq a hq uM wM, hwM_norm] at hregM
  -- Parallelogram identity: (Q(uP - uStarP) + Q(uM - uStarM)) / 2 = Q(v) + Q(z) ≥ Q(z)
  have hpara_sq :
      ((∑ i : Fin T, (uP i - uStarP i) ^ 2) + (∑ i : Fin T, (uM i - uStarM i) ^ 2)) / 2 =
        (∑ i : Fin T, (v i) ^ 2) + (∑ i : Fin T, (z i) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [huStarM_neg i]
    dsimp [v, z]; ring
  have hpara_lin :
      ((∑ i : Fin T, modeGain a i * (uP i - uStarP i)) ^ 2 +
        (∑ i : Fin T, modeGain a i * (uM i - uStarM i)) ^ 2) / 2 =
      (∑ i : Fin T, modeGain a i * v i) ^ 2 + (∑ i : Fin T, modeGain a i * z i) ^ 2 := by
    have hsum1 :
        ∑ i : Fin T, modeGain a i * (uP i - uStarP i) =
          (∑ i : Fin T, modeGain a i * v i) + (∑ i : Fin T, modeGain a i * z i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; dsimp [v, z]; ring
    have hsum2 :
        ∑ i : Fin T, modeGain a i * (uM i - uStarM i) =
          (∑ i : Fin T, modeGain a i * v i) - (∑ i : Fin T, modeGain a i * z i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; rw [huStarM_neg i]; dsimp [v, z]; ring
    rw [hsum1, hsum2]; ring
  have hQz_le :
      (∑ i : Fin T, (z i) ^ 2) + q * (∑ i : Fin T, modeGain a i * z i) ^ 2 ≤
        γ * suffixEnergy a t.val := by
    have hv1 : 0 ≤ ∑ i : Fin T, (v i) ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hv2 : 0 ≤ q * (∑ i : Fin T, modeGain a i * v i) ^ 2 := mul_nonneg (le_of_lt hq) (sq_nonneg _)
    have havg :
        ((∑ i : Fin T, (uP i - uStarP i) ^ 2) + (∑ i : Fin T, (uM i - uStarM i) ^ 2)) / 2 +
          q * (((∑ i : Fin T, modeGain a i * (uP i - uStarP i)) ^ 2 +
                (∑ i : Fin T, modeGain a i * (uM i - uStarM i)) ^ 2) / 2) ≤
          γ * suffixEnergy a t.val := by
      dsimp only [uStarP, uStarM]
      linarith
    rw [hpara_sq, hpara_lin] at havg
    linarith
  -- Split sums into prefix `{i ≤ t}` (where z i = -uStarP i is pinned!) and suffix `{i > t}`
  let pref := Finset.univ.filter (fun i : Fin T => i.val ≤ t.val)
  let suff := Finset.univ.filter (fun i : Fin T => t.val + 1 ≤ i.val)
  have hdisj : Disjoint pref suff := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [pref, suff, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion : pref ∪ suff = Finset.univ := by
    ext i; simp only [pref, suff, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  set A := totalEnergy a
  set St := suffixEnergy a t.val
  set Sn := suffixEnergy a (t.val + 1)
  set Pt := prefixEnergy a t
  have hz_pref : ∀ i ∈ pref, z i = q * St / (1 + q * A) * modeGain a i := by
    intro i hi
    have hle : i.val ≤ t.val := (Finset.mem_filter.mp hi).2
    have ha := hagree i hle
    dsimp [z, uP, uM, uStarP, clairvoyantOptControl]
    rw [ha, hwP_proj]
    ring
  have hsum_z_sq :
      ∑ i : Fin T, (z i) ^ 2 = (q * St / (1 + q * A)) ^ 2 * Pt + ∑ i ∈ suff, (z i) ^ 2 := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    have hterm : ∀ i ∈ pref, (z i) ^ 2 = (q * St / (1 + q * A)) ^ 2 * (modeGain a i) ^ 2 := by
      intro i hi; rw [hz_pref i hi]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; rfl
  have hsum_az :
      ∑ i : Fin T, modeGain a i * z i =
        (q * St / (1 + q * A)) * Pt + ∑ i ∈ suff, modeGain a i * z i := by
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    have hterm : ∀ i ∈ pref, modeGain a i * z i = (q * St / (1 + q * A)) * (modeGain a i) ^ 2 := by
      intro i hi; rw [hz_pref i hi]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; rfl
  set E := ∑ i ∈ suff, (z i) ^ 2
  set C := ∑ i ∈ suff, modeGain a i * z i
  set B := (q * St / (1 + q * A)) * Pt
  have hCS : C ^ 2 ≤ Sn * E := Finset.sum_mul_sq_le_sq_mul_sq suff (modeGain a) z
  have hsuf_lb := suffix_quadratic_lower (B := B) hq (suffixEnergy_nonneg a (t.val + 1))
    (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hCS
  have hAt_pos : 0 < 1 + q * A := by
    have := totalEnergy_ge_one hT a; nlinarith
  have hSn_pos : 0 < 1 + q * Sn := by
    have := suffixEnergy_nonneg a (t.val + 1); nlinarith
  have hPS : Pt + Sn = A := prefix_add_suffix_next a t
  have halg :
      (q * St / (1 + q * A)) ^ 2 * Pt + q * B ^ 2 / (1 + q * Sn) =
        bottleneckRegret a q t * St := by
    change (q * St / (1 + q * A)) ^ 2 * Pt + q * ((q * St / (1 + q * A)) * Pt) ^ 2 / (1 + q * Sn) =
      (q ^ 2 * Pt * St / ((1 + q * A) * (1 + q * Sn))) * St
    have h1 : 1 + q * A ≠ 0 := ne_of_gt hAt_pos
    have h2 : 1 + q * Sn ≠ 0 := ne_of_gt hSn_pos
    field_simp [h1, h2]
    rw [← hPS]; ring
  have hbot_mul : bottleneckRegret a q t * St ≤ γ * St := by
    rw [hsum_z_sq, hsum_az] at hQz_le
    linarith
  have hSt_pos : 0 < St := lt_of_lt_of_le zero_lt_one (suffixEnergy_ge_one hT a t)
  exact le_of_mul_le_mul_right hbot_mul hSt_pos

/-- Assembly of Part I of `Challenge.sos_sdp_switched_linear_dynamic_regret`. -/
theorem part1_clairvoyant_and_lower :
    ∀ (T : ℕ) (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ), 0 < q →
      (∀ w : Fin T → ℝ,
        clairvoyantOptCost a q w =
          q / (1 + q * totalEnergy a) * (∑ t : Fin T, modeGain a t * w t) ^ 2 ∧
        ∃ u : Fin T → ℝ, switchedCost a q u w = clairvoyantOptCost a q w) ∧
      (∀ (π : (Fin T → ℝ) → (Fin T → ℝ)) (γ : ℝ),
        StrictlyCausal π →
        (∀ w : Fin T → ℝ,
          switchedCost a q (π w) w - clairvoyantOptCost a q w ≤ γ * ∑ t : Fin T, (w t) ^ 2) →
        minimaxDynamicRegret hT a q ≤ γ) := by
  intro T hT a q hq
  refine ⟨fun w => clairvoyantOptCost_eq a hq w, fun π γ hc hreg => ?_⟩
  unfold minimaxDynamicRegret
  exact Finset.sup'_le _ _ (fun t _ => bottleneck_lower_of_strictlyCausal hT a hq π γ hc hreg t)

end Solution.ClairvoyantAndLower
