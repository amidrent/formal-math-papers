import Robust.Regret.Challenge
import Robust.Regret.Solution.ClairvoyantAndLower

/-!
# Part II Proof: Constructive 2-State Causal Linear Controller & Exact Rational SOS Certificate

Proves Part II of `Challenge.sos_sdp_switched_linear_dynamic_regret`:
1. Strict positivity of the exact closed-form Riccati denominator
   `Δ(S_k) = g * (1 + q * A_T) * (1 + q * S_k) - q² * S_k * (A_T - S_k) > 0`
   at EVERY stage `k ≤ T` even at the exact minimax boundary `g = γ*(T, a, q)`,
2. Constructive 2-state strictly causal linear controller `π*` tracking closed-loop
   terminal-equivalent state `x_t` and open-loop disturbance integral `y_t`,
3. Exact one-step polynomial Sum-of-Squares telescoping identity yielding:
   `γ*(T, a, q) * ∑_t w_t² - (J(π* w, w) - J*(w)) = ∑_t c_t * (L_t w)² ≥ 0`
   with `c_t ≥ 0` everywhere and `c_{t*} = 0` at every bottleneck stage `t*`.
-/

noncomputable section

open scoped BigOperators
open Challenge Solution.ClairvoyantAndLower

namespace Solution.RiccatiSOS

/-! ## Section 1: Closed-Form Riccati Denominator, Potential & Strict Positivity -/

/-- Exact closed-form Riccati denominator `Δ(S) = g*(1+q*A)*(1+q*S) - q²*S*(A - S)`. -/
def riccatiDelta (A q g S : ℝ) : ℝ :=
  g * (1 + q * A) * (1 + q * S) - q ^ 2 * S * (A - S)

/-- Exact closed-form 2-state quadratic Riccati value function `V(S, x, y)`. -/
def riccatiPotential (A q g S x y : ℝ) : ℝ :=
  (q * (g + g * q * A + q * S) * x ^ 2 - 2 * q ^ 2 * S * x * y -
    q * (g + g * q * S - q * S) * y ^ 2) / riccatiDelta A q g S

lemma minimaxDynamicRegret_pos {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) {q : ℝ} (hq : 0 < q) :
    0 < minimaxDynamicRegret hT a q := by
  let last : Fin T := ⟨T - 1, Nat.sub_lt hT Nat.zero_lt_one⟩
  have hle : bottleneckRegret a q last ≤ minimaxDynamicRegret hT a q :=
    Finset.le_sup' (bottleneckRegret a q) (Finset.mem_univ last)
  have hAt : 1 ≤ totalEnergy a := totalEnergy_ge_one hT a
  have hPt : prefixEnergy a last = totalEnergy a := by
    have h1 := prefix_add_suffix_next a last
    have hnext : last.val + 1 = T := by dsimp [last]; omega
    rw [hnext, suffixEnergy_end, add_zero] at h1
    exact h1
  have hSt : 1 ≤ suffixEnergy a last.val := suffixEnergy_ge_one hT a last
  have hSn : suffixEnergy a (last.val + 1) = 0 := by
    have hnext : last.val + 1 = T := by dsimp [last]; omega
    rw [hnext, suffixEnergy_end]
  have hbot_pos : 0 < bottleneckRegret a q last := by
    unfold bottleneckRegret
    rw [hPt, hSn]
    have hAt_pos : 0 < totalEnergy a := by linarith
    have hSt_pos : 0 < suffixEnergy a last.val := by linarith
    have hnum : 0 < q ^ 2 * totalEnergy a * suffixEnergy a last.val := by positivity
    have hden : 0 < (1 + q * totalEnergy a) * (1 + q * 0) := by nlinarith
    exact div_pos hnum hden
  exact lt_of_lt_of_le hbot_pos hle

lemma riccatiDelta_pos {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) {q : ℝ} (hq : 0 < q)
    (k : ℕ) (_hk : k ≤ T) :
    0 < riccatiDelta (totalEnergy a) q (minimaxDynamicRegret hT a q) (suffixEnergy a k) := by
  classical
  set A := totalEnergy a
  set g := minimaxDynamicRegret hT a q
  set Sk := suffixEnergy a k
  have hg_pos : 0 < g := minimaxDynamicRegret_pos hT a hq
  have hA1 : 1 ≤ A := totalEnergy_ge_one hT a
  have hSk0 : 0 ≤ Sk := suffixEnergy_nonneg a k
  let beforeSet := Finset.univ.filter (fun i : Fin T => i.val < k)
  let afterSet := Finset.univ.filter (fun i : Fin T => k ≤ i.val)
  let Pbefore := ∑ i ∈ beforeSet, (modeGain a i) ^ 2
  have hsplit : Pbefore + Sk = A := by
    dsimp [Pbefore, Sk, suffixEnergy, A, totalEnergy, beforeSet]
    have hdisj : Disjoint beforeSet afterSet := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [beforeSet, afterSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    have hunion : beforeSet ∪ afterSet = Finset.univ := by
      ext i; simp only [beforeSet, afterSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]; omega
    rw [← Finset.sum_union hdisj, hunion]
  have hP0 : 0 ≤ Pbefore := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hASk : A - Sk = Pbefore := by linarith
  unfold riccatiDelta
  rw [hASk]
  rcases eq_or_lt_of_le hP0 with hPz | hPpos
  · rw [← hPz, mul_zero, sub_zero]
    have h1 : 0 < 1 + q * A := by nlinarith
    have h2 : 0 < 1 + q * Sk := by nlinarith
    positivity
  · -- Extract the largest index `iStar < k` with `modeGain a iStar ≠ 0`
    let active := Finset.univ.filter (fun i : Fin T => i.val < k ∧ modeGain a i ≠ 0)
    have hact_ne : active.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : Pbefore = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        have hik : i.val < k := (Finset.mem_filter.mp hi).2
        by_contra hnz
        have hgnz : modeGain a i ≠ 0 := fun h => hnz (by rw [h]; norm_num)
        have hmem : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik, hgnz⟩
        rw [hempty] at hmem
        exact Finset.notMem_empty i hmem
      linarith
    let iStar := active.max' hact_ne
    have hiStar_mem : iStar ∈ active := Finset.max'_mem active hact_ne
    have hiStar_lt : iStar.val < k := (Finset.mem_filter.mp hiStar_mem).2.1
    have hiStar_nz : modeGain a iStar ≠ 0 := (Finset.mem_filter.mp hiStar_mem).2.2
    have hgap_zero : ∀ j : Fin T, iStar.val < j.val → j.val < k → modeGain a j = 0 := by
      intro j h1 h2
      by_contra hnz
      have hj_mem : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2, hnz⟩
      have hj_le : j ≤ iStar := Finset.le_max' active j hj_mem
      have : j.val ≤ iStar.val := hj_le
      omega
    have hP_eq : prefixEnergy a iStar = Pbefore := by
      unfold prefixEnergy
      dsimp only [Pbefore, beforeSet]
      have hsub : Finset.univ.filter (fun i : Fin T => i.val ≤ iStar.val) ⊆
          Finset.univ.filter (fun i : Fin T => i.val < k) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      apply Finset.sum_subset hsub
      intro j hj hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hnot
      have hgt : iStar.val < j.val := by omega
      rw [hgap_zero j hgt hj]; norm_num
    have hSn_eq : suffixEnergy a (iStar.val + 1) = Sk := by
      unfold suffixEnergy
      dsimp only [Sk, suffixEnergy]
      have hsub : Finset.univ.filter (fun i : Fin T => k ≤ i.val) ⊆
          Finset.univ.filter (fun i : Fin T => iStar.val + 1 ≤ i.val) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        omega
      symm
      apply Finset.sum_subset hsub
      intro j hj hnot
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hnot
      have hgt : iStar.val < j.val := by omega
      have hlt : j.val < k := by omega
      rw [hgap_zero j hgt hlt]; norm_num
    have hSi_eq : suffixEnergy a iStar.val = (modeGain a iStar) ^ 2 + Sk := by
      rw [suffixEnergy_step a iStar, hSn_eq]
    have hbot_le : bottleneckRegret a q iStar ≤ g :=
      Finset.le_sup' (bottleneckRegret a q) (Finset.mem_univ iStar)
    unfold bottleneckRegret at hbot_le
    rw [hP_eq, hSi_eq, hSn_eq] at hbot_le
    have hden_pos : 0 < (1 + q * A) * (1 + q * Sk) := by
      have h1 : 0 < 1 + q * A := by nlinarith
      have h2 : 0 < 1 + q * Sk := by nlinarith
      positivity
    have hmul : q ^ 2 * Pbefore * ((modeGain a iStar) ^ 2 + Sk) ≤
        g * ((1 + q * A) * (1 + q * Sk)) := (div_le_iff₀ hden_pos).mp hbot_le
    have hsq_pos : 0 < (modeGain a iStar) ^ 2 := sq_pos_of_ne_zero hiStar_nz
    have hstrict : 0 < q ^ 2 * Pbefore * (modeGain a iStar) ^ 2 := by positivity
    nlinarith

/-! ## Section 2: Constructive 2-State Linear Map Recursion & Strict Causality -/

/-- Exact 2-state feedback linear map `(x_k, y_k)` as a linear map of `w : Fin T → ℝ`. -/
def riccatiPair {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (k : ℕ) :
    (Fin T → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  Nat.rec (motive := fun _ => (Fin T → ℝ) →ₗ[ℝ] (ℝ × ℝ)) 0
    (fun step prev =>
      if h : step < T then
        let xMap : (Fin T → ℝ) →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp prev
        let yMap : (Fin T → ℝ) →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp prev
        let t : Fin T := ⟨step, h⟩
        let A := totalEnergy a
        let g := minimaxDynamicRegret hT a q
        let Sc := suffixEnergy a step
        let Dc := riccatiDelta A q g Sc
        let α := modeGain a t
        let uMap : (Fin T → ℝ) →ₗ[ℝ] ℝ :=
          (-(α * q / Dc)) • ((g + g * q * A + q * Sc) • xMap - (q * Sc) • yMap)
        let xNext : (Fin T → ℝ) →ₗ[ℝ] ℝ := xMap + α • (uMap + LinearMap.proj t)
        let yNext : (Fin T → ℝ) →ₗ[ℝ] ℝ := yMap + α • LinearMap.proj t
        xNext.prod yNext
      else
        prev)
    k

/-- Stage-`t` closed-loop state linear functional `x_t(w)`. -/
def stateX {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (k : ℕ) : (Fin T → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.fst ℝ ℝ ℝ).comp (riccatiPair hT a q k)

/-- Stage-`t` open-loop disturbance-integral linear functional `y_t(w)`. -/
def stateY {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (k : ℕ) : (Fin T → ℝ) →ₗ[ℝ] ℝ :=
  (LinearMap.snd ℝ ℝ ℝ).comp (riccatiPair hT a q k)

/-- Explicit 2-state regret-optimal causal linear feedback gain at step `t`. -/
def optControlCoord {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (t : Fin T) :
    (Fin T → ℝ) →ₗ[ℝ] ℝ :=
  let A := totalEnergy a
  let g := minimaxDynamicRegret hT a q
  let Sc := suffixEnergy a t.val
  let Dc := riccatiDelta A q g Sc
  let α := modeGain a t
  (-(α * q / Dc)) •
    ((g + g * q * A + q * Sc) • stateX hT a q t.val - (q * Sc) • stateY hT a q t.val)

/-- Constructive 2-state strictly causal linear controller `π* : (Fin T → ℝ) →ₗ[ℝ] (Fin T → ℝ)`. -/
def optCausalController {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) :
    (Fin T → ℝ) →ₗ[ℝ] (Fin T → ℝ) :=
  LinearMap.pi (optControlCoord hT a q)

lemma riccatiPair_zero {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) :
    riccatiPair hT a q 0 = 0 := rfl

lemma riccatiPair_succ {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (k : ℕ) :
    riccatiPair hT a q (k + 1) =
      if h : k < T then
        let prev := riccatiPair hT a q k
        let xMap : (Fin T → ℝ) →ₗ[ℝ] ℝ := (LinearMap.fst ℝ ℝ ℝ).comp prev
        let yMap : (Fin T → ℝ) →ₗ[ℝ] ℝ := (LinearMap.snd ℝ ℝ ℝ).comp prev
        let t : Fin T := ⟨k, h⟩
        let A := totalEnergy a
        let g := minimaxDynamicRegret hT a q
        let Sc := suffixEnergy a k
        let Dc := riccatiDelta A q g Sc
        let α := modeGain a t
        let uMap : (Fin T → ℝ) →ₗ[ℝ] ℝ :=
          (-(α * q / Dc)) • ((g + g * q * A + q * Sc) • xMap - (q * Sc) • yMap)
        let xNext : (Fin T → ℝ) →ₗ[ℝ] ℝ := xMap + α • (uMap + LinearMap.proj t)
        let yNext : (Fin T → ℝ) →ₗ[ℝ] ℝ := yMap + α • LinearMap.proj t
        xNext.prod yNext
      else
        riccatiPair hT a q k := rfl

lemma stateX_zero {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (w : Fin T → ℝ) :
    stateX hT a q 0 w = 0 := rfl

lemma stateY_zero {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (w : Fin T → ℝ) :
    stateY hT a q 0 w = 0 := rfl

lemma stateX_succ {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (t : Fin T) (w : Fin T → ℝ) :
    stateX hT a q (t.val + 1) w =
      stateX hT a q t.val w + modeGain a t * (optCausalController hT a q w t + w t) := by
  simp only [stateX, stateY, riccatiPair_succ, t.isLt, ↓reduceDIte, optCausalController,
    optControlCoord, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
    LinearMap.prod_apply, Function.prod_apply, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, LinearMap.pi_apply, LinearMap.proj_apply, smul_eq_mul]

lemma stateY_succ {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (t : Fin T) (w : Fin T → ℝ) :
    stateY hT a q (t.val + 1) w =
      stateY hT a q t.val w + modeGain a t * w t := by
  simp only [stateY, riccatiPair_succ, t.isLt, ↓reduceDIte, LinearMap.comp_apply, LinearMap.snd_apply,
    LinearMap.prod_apply, Function.prod_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]

lemma riccatiPair_causal {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) :
    ∀ (k : ℕ) (w₁ w₂ : Fin T → ℝ),
      (∀ s : Fin T, s.val < k → w₁ s = w₂ s) →
      riccatiPair hT a q k w₁ = riccatiPair hT a q k w₂ := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro w₁ w₂ hEq
    have hprev := ih w₁ w₂ (fun s hs => hEq s (Nat.lt_succ_of_lt hs))
    rw [riccatiPair_succ]
    split_ifs with hk
    · have hwk : w₁ ⟨k, hk⟩ = w₂ ⟨k, hk⟩ := hEq ⟨k, hk⟩ (Nat.lt_succ_self k)
      have hx : (riccatiPair hT a q k w₁).1 = (riccatiPair hT a q k w₂).1 := congrArg Prod.fst hprev
      have hy : (riccatiPair hT a q k w₁).2 = (riccatiPair hT a q k w₂).2 := congrArg Prod.snd hprev
      apply Prod.ext
      · simp only [LinearMap.prod_apply, Function.prod_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, LinearMap.proj_apply, smul_eq_mul]
        rw [hx, hy, hwk]
      · simp only [LinearMap.prod_apply, Function.prod_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.snd_apply, LinearMap.proj_apply,
          smul_eq_mul]
        rw [hy, hwk]
    · exact hprev

lemma optCausalController_strictlyCausal {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) :
    StrictlyCausal (optCausalController hT a q) := by
  intro t w₁ w₂ hEq
  have hp := riccatiPair_causal hT a q t.val w₁ w₂ hEq
  have hx : stateX hT a q t.val w₁ = stateX hT a q t.val w₂ := congrArg Prod.fst hp
  have hy : stateY hT a q t.val w₁ = stateY hT a q t.val w₂ := congrArg Prod.snd hp
  simp only [optCausalController, LinearMap.pi_apply, optControlCoord, LinearMap.smul_apply,
    LinearMap.sub_apply, smul_eq_mul]
  rw [hx, hy]

lemma stateX_eq_partial_sum {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (w : Fin T → ℝ) :
    ∀ k : ℕ, k ≤ T →
      stateX hT a q k w =
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k),
          modeGain a t * (optCausalController hT a q w t + w t) := by
  intro k
  induction k with
  | zero => intro _; simp [stateX_zero]
  | succ k ih =>
    intro hk1
    have hk : k < T := Nat.lt_of_succ_le hk1
    let t0 : Fin T := ⟨k, hk⟩
    have hstep := stateX_succ hT a q t0 w
    rw [hstep, ih (Nat.le_of_lt hk)]
    have hins :
        Finset.univ.filter (fun t : Fin T => t.val < k + 1) =
          insert t0 (Finset.univ.filter (fun t : Fin T => t.val < k)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, t0]; omega
    have hnot : t0 ∉ Finset.univ.filter (fun t : Fin T => t.val < k) := by simp [t0]
    rw [hins, Finset.sum_insert hnot]
    ring

lemma stateY_eq_partial_sum {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (w : Fin T → ℝ) :
    ∀ k : ℕ, k ≤ T →
      stateY hT a q k w =
        ∑ t ∈ Finset.univ.filter (fun t : Fin T => t.val < k),
          modeGain a t * w t := by
  intro k
  induction k with
  | zero => intro _; simp [stateY_zero]
  | succ k ih =>
    intro hk1
    have hk : k < T := Nat.lt_of_succ_le hk1
    let t0 : Fin T := ⟨k, hk⟩
    have hstep := stateY_succ hT a q t0 w
    rw [hstep, ih (Nat.le_of_lt hk)]
    have hins :
        Finset.univ.filter (fun t : Fin T => t.val < k + 1) =
          insert t0 (Finset.univ.filter (fun t : Fin T => t.val < k)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, t0]; omega
    have hnot : t0 ∉ Finset.univ.filter (fun t : Fin T => t.val < k) := by simp [t0]
    rw [hins, Finset.sum_insert hnot]
    ring

lemma stateX_terminal {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (w : Fin T → ℝ) :
    stateX hT a q T w = switchedState a (optCausalController hT a q w) w T := by
  rw [stateX_eq_partial_sum hT a q w T le_rfl, switchedState_terminal]
  congr 1; ext t; simp

lemma stateY_terminal {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (w : Fin T → ℝ) :
    stateY hT a q T w = ∑ t : Fin T, modeGain a t * w t := by
  rw [stateY_eq_partial_sum hT a q w T le_rfl]
  congr 1; ext t; simp

/-! ## Section 3: Exact One-Step Polynomial SOS Identity & Telescoping Certificate -/

/-- Pure polynomial one-step Sum-of-Squares identity verified symbolically. -/
lemma one_step_sos_algebraic (A Sn α q g x y w : ℝ)
    (hDc : riccatiDelta A q g (Sn + α ^ 2) ≠ 0)
    (hDn : riccatiDelta A q g Sn ≠ 0) :
    let Sc := Sn + α ^ 2
    let Pc := A - Sn
    let Dc := riccatiDelta A q g Sc
    let Dn := riccatiDelta A q g Sn
    let u := -(α * q / Dc) * ((g + g * q * A + q * Sc) * x - q * Sc * y)
    let Dt := g * (1 + q * A) * (1 + q * Sn) - q ^ 2 * Pc * Sc
    let L := -Dc * w + α * q * (1 + q * A) * x - α * q * (1 + q * Sc) * y
    g * w ^ 2 - u ^ 2 -
        (riccatiPotential A q g Sn (x + α * (u + w)) (y + α * w) -
         riccatiPotential A q g Sc x y) =
      (g * Dt / (Dn * Dc ^ 2)) * L ^ 2 := by
  intro Sc Pc Dc Dn u Dt L
  dsimp only [riccatiPotential, u, Dt, L, Dc, Dn, Sc, Pc, riccatiDelta] at hDc hDn ⊢
  field_simp [hDc, hDn]
  ring

/-- Nonnegative rational SOS weight `c_t` at step `t`. -/
def sosWeight {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (t : Fin T) : ℝ :=
  let A := totalEnergy a
  let g := minimaxDynamicRegret hT a q
  let Sc := suffixEnergy a t.val
  let Sn := suffixEnergy a (t.val + 1)
  let Pc := prefixEnergy a t
  let Dc := riccatiDelta A q g Sc
  let Dn := riccatiDelta A q g Sn
  let Dt := g * (1 + q * A) * (1 + q * Sn) - q ^ 2 * Pc * Sc
  g * Dt / (Dn * Dc ^ 2)

/-- Linear SOS form `L_t : (Fin T → ℝ) →ₗ[ℝ] ℝ` at step `t`. -/
def sosLinearForm {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ) (t : Fin T) :
    (Fin T → ℝ) →ₗ[ℝ] ℝ :=
  let A := totalEnergy a
  let g := minimaxDynamicRegret hT a q
  let Sc := suffixEnergy a t.val
  let Dc := riccatiDelta A q g Sc
  let α := modeGain a t
  (-Dc) • LinearMap.proj t +
    (α * q * (1 + q * A)) • stateX hT a q t.val -
    (α * q * (1 + q * Sc)) • stateY hT a q t.val

lemma sosWeight_nonneg {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) {q : ℝ} (hq : 0 < q) (t : Fin T) :
    0 ≤ sosWeight hT a q t := by
  unfold sosWeight
  set A := totalEnergy a
  set g := minimaxDynamicRegret hT a q
  set Sc := suffixEnergy a t.val
  set Sn := suffixEnergy a (t.val + 1)
  set Pc := prefixEnergy a t
  have hg : 0 < g := minimaxDynamicRegret_pos hT a hq
  have hDc : 0 < riccatiDelta A q g Sc := riccatiDelta_pos hT a hq t.val (Nat.le_of_lt t.isLt)
  have hDn : 0 < riccatiDelta A q g Sn := riccatiDelta_pos hT a hq (t.val + 1) t.isLt
  have hbot : bottleneckRegret a q t ≤ g :=
    Finset.le_sup' (bottleneckRegret a q) (Finset.mem_univ t)
  unfold bottleneckRegret at hbot
  change q ^ 2 * Pc * Sc / ((1 + q * A) * (1 + q * Sn)) ≤ g at hbot
  have hden_pos : 0 < (1 + q * A) * (1 + q * Sn) := by
    have hA1 : 1 ≤ A := totalEnergy_ge_one hT a
    have hSn0 : 0 ≤ Sn := suffixEnergy_nonneg a (t.val + 1)
    have h1 : 0 < 1 + q * A := by nlinarith
    have h2 : 0 < 1 + q * Sn := by nlinarith
    exact mul_pos h1 h2
  have hDt : 0 ≤ g * (1 + q * A) * (1 + q * Sn) - q ^ 2 * Pc * Sc := by
    have hmul := (div_le_iff₀ hden_pos).mp hbot
    nlinarith
  exact div_nonneg (mul_nonneg (le_of_lt hg) hDt) (mul_nonneg (le_of_lt hDn) (sq_nonneg _))

lemma exists_sosWeight_zero {T : ℕ} (hT : 0 < T) (a : Fin T → ℝ) {q : ℝ} (hq : 0 < q) :
    ∃ tStar : Fin T, sosWeight hT a q tStar = 0 := by
  obtain ⟨tStar, _, htStar⟩ :=
    Finset.exists_mem_eq_sup' ⟨⟨0, hT⟩, Finset.mem_univ _⟩ (bottleneckRegret a q)
  refine ⟨tStar, ?_⟩
  unfold sosWeight
  dsimp only
  have hEq : minimaxDynamicRegret hT a q = bottleneckRegret a q tStar := htStar
  set A := totalEnergy a
  set Sn := suffixEnergy a (tStar.val + 1)
  have hden_ne : (1 + q * A) * (1 + q * Sn) ≠ 0 := by
    have hA1 : 1 ≤ A := totalEnergy_ge_one hT a
    have hSn0 : 0 ≤ Sn := suffixEnergy_nonneg a (tStar.val + 1)
    have h1 : 0 < 1 + q * A := by nlinarith
    have h2 : 0 < 1 + q * Sn := by nlinarith
    exact ne_of_gt (mul_pos h1 h2)
  have hDt0 :
      minimaxDynamicRegret hT a q * (1 + q * A) * (1 + q * Sn) -
          q ^ 2 * prefixEnergy a tStar * suffixEnergy a tStar.val = 0 := by
    rw [hEq]
    unfold bottleneckRegret
    change (q ^ 2 * prefixEnergy a tStar * suffixEnergy a tStar.val /
        ((1 + q * A) * (1 + q * Sn))) * (1 + q * A) * (1 + q * Sn) -
      q ^ 2 * prefixEnergy a tStar * suffixEnergy a tStar.val = 0
    have hmul :
        (q ^ 2 * prefixEnergy a tStar * suffixEnergy a tStar.val /
            ((1 + q * A) * (1 + q * Sn))) * ((1 + q * A) * (1 + q * Sn)) =
          q ^ 2 * prefixEnergy a tStar * suffixEnergy a tStar.val :=
      div_mul_cancel₀ _ hden_ne
    linarith
  rw [hDt0, mul_zero, zero_div]

/-- Assembly of Part II of `Challenge.sos_sdp_switched_linear_dynamic_regret`. -/
theorem part2_constructive_sos_certificate :
    ∀ (T : ℕ) (hT : 0 < T) (a : Fin T → ℝ) (q : ℝ), 0 < q →
      ∃ (π : (Fin T → ℝ) →ₗ[ℝ] (Fin T → ℝ))
        (c : Fin T → ℝ)
        (L : Fin T → ((Fin T → ℝ) →ₗ[ℝ] ℝ)),
        StrictlyCausal π ∧
        (∀ t : Fin T, 0 ≤ c t) ∧
        (∃ tStar : Fin T, c tStar = 0) ∧
        (∀ w : Fin T → ℝ,
          minimaxDynamicRegret hT a q * (∑ t : Fin T, (w t) ^ 2) -
              (switchedCost a q (π w) w - clairvoyantOptCost a q w) =
            ∑ t : Fin T, c t * (L t w) ^ 2) ∧
        (∀ w : Fin T → ℝ,
          switchedCost a q (π w) w - clairvoyantOptCost a q w ≤
            minimaxDynamicRegret hT a q * ∑ t : Fin T, (w t) ^ 2) := by
  intro T hT a q hq
  have hsos_id : ∀ w : Fin T → ℝ,
      minimaxDynamicRegret hT a q * (∑ t : Fin T, (w t) ^ 2) -
          (switchedCost a q (optCausalController hT a q w) w - clairvoyantOptCost a q w) =
        ∑ t : Fin T, sosWeight hT a q t * (sosLinearForm hT a q t w) ^ 2 := by
    intro w
    set A := totalEnergy a
    set g := minimaxDynamicRegret hT a q
    let V : ℕ → ℝ := fun k =>
      riccatiPotential A q g (suffixEnergy a k) (stateX hT a q k w) (stateY hT a q k w)
    have hstep : ∀ t : Fin T,
        g * (w t) ^ 2 - (optCausalController hT a q w t) ^ 2 -
            (V (t.val + 1) - V t.val) =
          sosWeight hT a q t * (sosLinearForm hT a q t w) ^ 2 := by
      intro t
      have hSc : suffixEnergy a t.val = suffixEnergy a (t.val + 1) + (modeGain a t) ^ 2 := by
        rw [suffixEnergy_step a t]; ring
      have hPc : prefixEnergy a t = A - suffixEnergy a (t.val + 1) := by
        have := prefix_add_suffix_next a t; linarith
      have hDc : riccatiDelta A q g (suffixEnergy a (t.val + 1) + (modeGain a t) ^ 2) ≠ 0 := by
        rw [← hSc]; exact ne_of_gt (riccatiDelta_pos hT a hq t.val (Nat.le_of_lt t.isLt))
      have hDn : riccatiDelta A q g (suffixEnergy a (t.val + 1)) ≠ 0 :=
        ne_of_gt (riccatiDelta_pos hT a hq (t.val + 1) t.isLt)
      have hid := one_step_sos_algebraic A (suffixEnergy a (t.val + 1)) (modeGain a t) q g
        (stateX hT a q t.val w) (stateY hT a q t.val w) (w t) hDc hDn
      have hu_eq :
          optCausalController hT a q w t =
            -(modeGain a t * q / riccatiDelta A q g (suffixEnergy a (t.val + 1) + (modeGain a t) ^ 2)) *
              ((g + g * q * A + q * (suffixEnergy a (t.val + 1) + (modeGain a t) ^ 2)) *
                stateX hT a q t.val w -
               q * (suffixEnergy a (t.val + 1) + (modeGain a t) ^ 2) * stateY hT a q t.val w) := by
        simp only [optCausalController, LinearMap.pi_apply, optControlCoord, LinearMap.smul_apply,
          LinearMap.sub_apply, smul_eq_mul]
        rw [hSc]
      have hL_eq :
          sosLinearForm hT a q t w =
            -riccatiDelta A q g (suffixEnergy a (t.val + 1) + (modeGain a t) ^ 2) * w t +
              modeGain a t * q * (1 + q * A) * stateX hT a q t.val w -
              modeGain a t * q * (1 + q * (suffixEnergy a (t.val + 1) + (modeGain a t) ^ 2)) *
                stateY hT a q t.val w := by
        simp only [sosLinearForm, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.proj_apply, smul_eq_mul]
        rw [hSc]
      have hc_eq :
          sosWeight hT a q t =
            g * (g * (1 + q * A) * (1 + q * suffixEnergy a (t.val + 1)) -
                q ^ 2 * (A - suffixEnergy a (t.val + 1)) *
                  (suffixEnergy a (t.val + 1) + (modeGain a t) ^ 2)) /
              (riccatiDelta A q g (suffixEnergy a (t.val + 1)) *
                riccatiDelta A q g (suffixEnergy a (t.val + 1) + (modeGain a t) ^ 2) ^ 2) := by
        unfold sosWeight; rw [hSc, hPc]
      dsimp only [V]
      rw [stateX_succ hT a q t w, stateY_succ hT a q t w, hu_eq, hL_eq, hc_eq, hSc]
      exact hid
    have hsum := Finset.sum_congr rfl (fun t (_ : t ∈ Finset.univ) => hstep t)
    have htel : ∑ t : Fin T, (V (t.val + 1) - V t.val) = V T - V 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun k => V (k + 1) - V k) T]
      exact Finset.sum_range_sub V T
    have hV0 : V 0 = 0 := by
      dsimp [V, riccatiPotential]
      rw [stateX_zero, stateY_zero]
      ring
    have hVT :
        V T = q * (switchedState a (optCausalController hT a q w) w T) ^ 2 -
          clairvoyantOptCost a q w := by
      dsimp [V, riccatiPotential, riccatiDelta]
      rw [suffixEnergy_end, stateX_terminal, stateY_terminal, (clairvoyantOptCost_eq a hq w).1]
      have hg_ne : g ≠ 0 := ne_of_gt (minimaxDynamicRegret_pos hT a hq)
      have hA_ne : 1 + q * totalEnergy a ≠ 0 := by
        have := totalEnergy_ge_one hT a; nlinarith
      dsimp only [A]
      field_simp [hg_ne, hA_ne]
      ring
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, htel, hV0, sub_zero,
      hVT] at hsum
    unfold switchedCost
    linarith
  refine ⟨optCausalController hT a q, sosWeight hT a q, sosLinearForm hT a q,
    optCausalController_strictlyCausal hT a q,
    fun t => sosWeight_nonneg hT a hq t,
    exists_sosWeight_zero hT a hq,
    hsos_id, fun w => ?_⟩
  have hsos_nn :
      0 ≤ ∑ t : Fin T, sosWeight hT a q t * (sosLinearForm hT a q t w) ^ 2 :=
    Finset.sum_nonneg (fun t _ => mul_nonneg (sosWeight_nonneg hT a hq t) (sq_nonneg _))
  linarith [hsos_id w]

end Solution.RiccatiSOS
