import Robust.Hierarchy.Challenge

/-!
# Shared Boolean Multilinear Polynomial Algebra & Conic Duality

Provides clean, reusable algebraic identities for the Boolean multilinear polynomial ring
`ℝ[x] / (x_i² - x_i)` modeled as `Finset (Fin n) → ℝ`, including:
- Bilinearity, commutativity, and `elemSym`/`budgetSlack` multiplication laws for `mulPoly`,
- Dual pairing `dotPoly`, weak duality for `InSACone` and `InLasCone`,
- Point-mass moment functionals `deltaMoment ξ` for vertices `ξ ∈ budgetedVertices n 2`,
- Universal lower bound `1 ≤ η` on both `saLevelsN2` and `lasLevelsN2`.
-/

noncomputable section

open scoped BigOperators
open Challenge Finset

namespace Solution.PolyAlgebra

/-! ## Section 1: Monomials and `mulPoly` algebraic laws -/

/-- Indicator monomial `x_S = ∏_{i ∈ S} x_i`. -/
def monom {n : ℕ} (S : Finset (Fin n)) : Finset (Fin n) → ℝ :=
  fun T => if T = S then 1 else 0

lemma monom_empty (n : ℕ) : monom (∅ : Finset (Fin n)) = elemSym n 0 := by
  funext S
  simp [monom, elemSym, Finset.card_eq_zero]

lemma monom_singleton {n : ℕ} (i : Fin n) : monom ({i} : Finset (Fin n)) = singleVar n i := by
  rfl

lemma hasDegLe_monom {n d : ℕ} {S : Finset (Fin n)} (hS : S.card ≤ d) :
    hasDegLe d (monom S) := by
  intro T hT
  simp only [monom]
  split_ifs with h
  · subst h; omega
  · rfl

lemma hasDegLe_elemSym {n d r : ℕ} (hr : r ≤ d) : hasDegLe d (elemSym n r) := by
  intro T hT
  simp only [elemSym]
  split_ifs with h
  · omega
  · rfl

lemma hasDegLe_singleVar {n d : ℕ} (hd : 1 ≤ d) (i : Fin n) : hasDegLe d (singleVar n i) := by
  rw [← monom_singleton]
  exact hasDegLe_monom (by simpa using hd)

lemma hasDegLe_zero {n d : ℕ} : hasDegLe d (0 : Finset (Fin n) → ℝ) :=
  fun _ _ => rfl

lemma hasDegLe_add {n d : ℕ} {p q : Finset (Fin n) → ℝ}
    (hp : hasDegLe d p) (hq : hasDegLe d q) : hasDegLe d (p + q) := by
  intro S hS; simp [hp S hS, hq S hS]

lemma hasDegLe_sub {n d : ℕ} {p q : Finset (Fin n) → ℝ}
    (hp : hasDegLe d p) (hq : hasDegLe d q) : hasDegLe d (p - q) := by
  intro S hS; simp [hp S hS, hq S hS]

lemma hasDegLe_smul {n d : ℕ} {c : ℝ} {p : Finset (Fin n) → ℝ}
    (hp : hasDegLe d p) : hasDegLe d (c • p) := by
  intro S hS; simp [hp S hS]

lemma hasDegLe_mono {n d₁ d₂ : ℕ} {p : Finset (Fin n) → ℝ}
    (h : d₁ ≤ d₂) (hp : hasDegLe d₁ p) : hasDegLe d₂ p :=
  fun S hS => hp S (lt_of_le_of_lt h hS)

lemma mulPoly_comm {n : ℕ} (p q : Finset (Fin n) → ℝ) : mulPoly p q = mulPoly q p := by
  funext U
  unfold mulPoly
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro B _
  apply Finset.sum_congr rfl; intro A _
  rw [Finset.union_comm, mul_comm]

lemma mulPoly_zero_left {n : ℕ} (q : Finset (Fin n) → ℝ) : mulPoly 0 q = 0 := by
  funext U; simp [mulPoly]

lemma mulPoly_zero_right {n : ℕ} (p : Finset (Fin n) → ℝ) : mulPoly p 0 = 0 := by
  rw [mulPoly_comm]; exact mulPoly_zero_left p

lemma mulPoly_add_left {n : ℕ} (p₁ p₂ q : Finset (Fin n) → ℝ) :
    mulPoly (p₁ + p₂) q = mulPoly p₁ q + mulPoly p₂ q := by
  funext U
  simp only [mulPoly, Pi.add_apply, add_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro A _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro B _
  split_ifs <;> simp

lemma mulPoly_add_right {n : ℕ} (p q₁ q₂ : Finset (Fin n) → ℝ) :
    mulPoly p (q₁ + q₂) = mulPoly p q₁ + mulPoly p q₂ := by
  rw [mulPoly_comm, mulPoly_add_left, mulPoly_comm q₁ p, mulPoly_comm q₂ p]

lemma mulPoly_sub_left {n : ℕ} (p₁ p₂ q : Finset (Fin n) → ℝ) :
    mulPoly (p₁ - p₂) q = mulPoly p₁ q - mulPoly p₂ q := by
  funext U
  simp only [mulPoly, Pi.sub_apply, sub_mul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro A _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro B _
  split_ifs <;> simp

lemma mulPoly_sub_right {n : ℕ} (p q₁ q₂ : Finset (Fin n) → ℝ) :
    mulPoly p (q₁ - q₂) = mulPoly p q₁ - mulPoly p q₂ := by
  rw [mulPoly_comm, mulPoly_sub_left, mulPoly_comm q₁ p, mulPoly_comm q₂ p]

lemma mulPoly_smul_left {n : ℕ} (c : ℝ) (p q : Finset (Fin n) → ℝ) :
    mulPoly (c • p) q = c • mulPoly p q := by
  funext U
  simp only [mulPoly, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro A _
  apply Finset.sum_congr rfl; intro B _
  split_ifs <;> ring

lemma mulPoly_smul_right {n : ℕ} (c : ℝ) (p q : Finset (Fin n) → ℝ) :
    mulPoly p (c • q) = c • mulPoly p q := by
  rw [mulPoly_comm, mulPoly_smul_left, mulPoly_comm]

lemma mulPoly_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Fin n) → ℝ) (q : Finset (Fin n) → ℝ) :
    mulPoly (∑ i ∈ s, f i) q = ∑ i ∈ s, mulPoly (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mulPoly_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, mulPoly_add_left, ih, Finset.sum_insert ha]

lemma mulPoly_sum_right {n : ℕ} {ι : Type*} (s : Finset ι)
    (p : Finset (Fin n) → ℝ) (g : ι → Finset (Fin n) → ℝ) :
    mulPoly p (∑ i ∈ s, g i) = ∑ i ∈ s, mulPoly p (g i) := by
  rw [mulPoly_comm, mulPoly_sum_left]
  apply Finset.sum_congr rfl; intro i _; rw [mulPoly_comm]

lemma mulPoly_monom {n : ℕ} (A B : Finset (Fin n)) :
    mulPoly (monom A) (monom B) = monom (A ∪ B) := by
  funext U
  unfold mulPoly monom
  rw [Finset.sum_eq_single A]
  · rw [Finset.sum_eq_single B]
    · simp only [↓reduceIte, mul_one, eq_comm]
    · intro B' _ hB'; simp [hB']
    · intro h; exact absurd (Finset.mem_univ B) h
  · intro A' _ hA'
    apply Finset.sum_eq_zero; intro B' _; simp [hA']
  · intro h; exact absurd (Finset.mem_univ A) h

lemma mulPoly_monom_self {n : ℕ} (S : Finset (Fin n)) :
    mulPoly (monom S) (monom S) = monom S := by
  rw [mulPoly_monom, Finset.union_idempotent]

lemma mulPoly_elemSym_zero_left {n : ℕ} (q : Finset (Fin n) → ℝ) :
    mulPoly (elemSym n 0) q = q := by
  funext U
  rw [← monom_empty]
  unfold mulPoly monom
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp only [↓reduceIte, one_mul, Finset.empty_union]
    rw [Finset.sum_eq_single U]
    · simp
    · intro B _ hB; simp [hB]
    · intro h; exact absurd (Finset.mem_univ U) h
  · intro A _ hA
    apply Finset.sum_eq_zero; intro B _; simp [hA]
  · intro h; exact absurd (Finset.mem_univ ∅) h

lemma mulPoly_elemSym_zero_right {n : ℕ} (p : Finset (Fin n) → ℝ) :
    mulPoly p (elemSym n 0) = p := by
  rw [mulPoly_comm, mulPoly_elemSym_zero_left]

lemma elemSym_eq_sum_monom (n r : ℕ) :
    elemSym n r = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r), monom S := by
  funext U
  simp only [elemSym, Finset.sum_apply, monom]
  by_cases hU : U.card = r
  · rw [if_pos hU, Finset.sum_eq_single U]
    · simp
    · intro S _ hS; simp [Ne.symm hS]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU⟩) h
  · rw [if_neg hU]
    symm
    apply Finset.sum_eq_zero
    intro S hS
    have hScard : S.card = r := (Finset.mem_filter.mp hS).2
    have hne : U ≠ S := fun h => hU (h ▸ hScard)
    simp [hne]

lemma elemSym_one_eq_sum_singleVar (n : ℕ) :
    elemSym n 1 = ∑ i : Fin n, singleVar n i := by
  funext U
  simp only [elemSym, Finset.sum_apply, singleVar]
  by_cases hU : U.card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hU
    rw [if_pos hU, Finset.sum_eq_single a]
    · simp [ha]
    · intro i _ hi
      rw [if_neg]
      intro h
      rw [ha] at h
      exact hi (Finset.singleton_injective h.symm)
    · intro h; exact absurd (Finset.mem_univ a) h
  · rw [if_neg hU]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h
    exact hU (h ▸ Finset.card_singleton i)

/-- Key multilinear identity modulo `x_i² = x_i`:
`e_r(x) * e_1(x) = r * e_r(x) + (r + 1) * e_{r+1}(x)`. -/
lemma mulPoly_elemSym_one (n r : ℕ) :
    mulPoly (elemSym n r) (elemSym n 1) =
      (r : ℝ) • elemSym n r + ((r + 1 : ℕ) : ℝ) • elemSym n (r + 1) := by
  conv_lhs => rw [elemSym_eq_sum_monom n r, elemSym_one_eq_sum_singleVar n]
  rw [mulPoly_sum_left]
  simp_rw [mulPoly_sum_right, ← monom_singleton, mulPoly_monom]
  funext U
  simp only [Finset.sum_apply, monom, Pi.add_apply, Pi.smul_apply, smul_eq_mul, elemSym]
  -- Count pairs (S, i) with S.card = r and S ∪ {i} = U
  have hcount :
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
        ∑ i : Fin n, (if U = S ∪ {i} then (1 : ℝ) else 0) =
      (if U.card = r then (r : ℝ) else 0) +
        (if U.card = r + 1 then ((r + 1 : ℕ) : ℝ) else 0) := by
    by_cases hU0 : U.card = r
    · have hU1 : U.card ≠ r + 1 := by omega
      rw [if_pos hU0, if_neg hU1, add_zero]
      rw [Finset.sum_eq_single U]
      · have hfilt : ∑ i : Fin n, (if U = U ∪ {i} then (1 : ℝ) else 0) = (U.card : ℝ) := by
          have : ∀ i : Fin n, (U = U ∪ {i}) ↔ i ∈ U := by
            intro i
            constructor
            · intro h; rw [h]; exact Finset.mem_union_right U (Finset.mem_singleton_self i)
            · intro hi; symm; exact Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hi)
          simp_rw [this]
          simp [Finset.sum_boole]
        rw [hfilt, hU0]
      · intro S hS hne
        have hScard : S.card = r := (Finset.mem_filter.mp hS).2
        apply Finset.sum_eq_zero; intro i _
        rw [if_neg]
        intro hEq
        have hsub : S ⊆ U := by rw [hEq]; exact Finset.subset_union_left
        exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ U, hU0⟩) h
    · by_cases hU1 : U.card = r + 1
      · rw [if_neg hU0, if_pos hU1, zero_add]
        rw [Finset.sum_comm]
        have hinner : ∀ i : Fin n,
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = r),
              (if U = S ∪ {i} then (1 : ℝ) else 0) = if i ∈ U then 1 else 0 := by
          intro i
          by_cases hi : i ∈ U
          · rw [if_pos hi]
            have herase_card : (U.erase i).card = r := by
              rw [Finset.card_erase_of_mem hi, hU1]; omega
            rw [Finset.sum_eq_single (U.erase i)]
            · rw [if_pos]
              ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
              by_cases hx : x = i
              · subst hx; simp [hi]
              · simp [hx]
            · intro S hS hne
              have hScard : S.card = r := (Finset.mem_filter.mp hS).2
              rw [if_neg]
              intro hEq
              have hi_not : i ∉ S := by
                intro hiS
                have : S ∪ {i} = S := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hiS)
                rw [this] at hEq
                have := congrArg Finset.card hEq
                omega
              apply hne
              ext x
              simp only [Finset.mem_erase]
              constructor
              · intro hx
                refine ⟨fun hxi => hi_not (hxi ▸ hx), ?_⟩
                rw [hEq]; exact Finset.mem_union_left _ hx
              · rintro ⟨hxi, hxU⟩
                rw [hEq, Finset.mem_union, Finset.mem_singleton] at hxU
                exact hxU.resolve_right hxi
            · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (U.erase i), herase_card⟩) h
          · rw [if_neg hi]
            apply Finset.sum_eq_zero; intro S _
            rw [if_neg]
            intro hEq
            exact hi (by rw [hEq]; exact Finset.mem_union_right _ (Finset.mem_singleton_self i))
        simp_rw [hinner]
        simp [Finset.sum_boole, hU1]
      · rw [if_neg hU0, if_neg hU1, add_zero]
        apply Finset.sum_eq_zero; intro S hS
        have hScard : S.card = r := (Finset.mem_filter.mp hS).2
        apply Finset.sum_eq_zero; intro i _
        rw [if_neg]
        intro hEq
        have hle : (S ∪ {i}).card ≤ r + 1 := by
          calc (S ∪ {i}).card ≤ S.card + ({i} : Finset (Fin n)).card := Finset.card_union_le S {i}
            _ = r + 1 := by simp [hScard]
        have hge : r ≤ (S ∪ {i}).card := by
          rw [← hScard]; exact Finset.card_le_card Finset.subset_union_left
        rw [← hEq] at hle hge
        omega
  rw [hcount]
  split_ifs <;> ring

lemma mulPoly_elemSym_budgetSlack (n r : ℕ) :
    mulPoly (elemSym n r) (budgetSlack n) =
      ((2 : ℝ) - (r : ℝ)) • elemSym n r - ((r + 1 : ℕ) : ℝ) • elemSym n (r + 1) := by
  unfold budgetSlack
  rw [mulPoly_sub_right, mulPoly_smul_right, mulPoly_elemSym_zero_right, mulPoly_elemSym_one]
  funext U
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Section 2: Cone closure helpers -/

lemma InSACone.sum {n k : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Fin n) → ℝ) (hf : ∀ i ∈ s, InSACone n k (f i)) :
    InSACone n k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InSACone.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact InSACone.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma InSACone.mono {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {f : Finset (Fin n) → ℝ}
    (hf : InSACone n k₁ f) : InSACone n k₂ f := by
  induction hf with
  | atom I J hd hc => exact InSACone.atom I J hd (by omega)
  | budget I J hd hc => exact InSACone.budget I J hd (by omega)
  | zero => exact InSACone.zero
  | add _ _ ih1 ih2 => exact InSACone.add ih1 ih2
  | smul hc _ ih => exact InSACone.smul hc ih

lemma InLasCone.sum {n d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Finset (Fin n) → ℝ) (hf : ∀ i ∈ s, InLasCone n d (f i)) :
    InLasCone n d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using InLasCone.zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact InLasCone.add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma InLasCone.mono {n d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : Finset (Fin n) → ℝ}
    (hf : InLasCone n d₁ f) : InLasCone n d₂ f := by
  induction hf with
  | sq p hp => exact InLasCone.sq p (hasDegLe_mono hd hp)
  | budgetSq q hq => exact InLasCone.budgetSq q (hasDegLe_mono (by omega) hq)
  | zero => exact InLasCone.zero
  | add _ _ ih1 ih2 => exact InLasCone.add ih1 ih2
  | smul hc _ ih => exact InLasCone.smul hc ih

/-! ## Section 3: Dual Moment Functionals & Weak Duality -/

/-- Dual pairing `⟨μ, f⟩ = ∑_S μ(S) * f(S)` between pseudo-moment `μ` and polynomial `f`. -/
def dotPoly {n : ℕ} (μ f : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), μ S * f S

lemma dotPoly_zero_right {n : ℕ} (μ : Finset (Fin n) → ℝ) : dotPoly μ 0 = 0 := by
  simp [dotPoly]

lemma dotPoly_add_right {n : ℕ} (μ f g : Finset (Fin n) → ℝ) :
    dotPoly μ (f + g) = dotPoly μ f + dotPoly μ g := by
  simp [dotPoly, mul_add, Finset.sum_add_distrib]

lemma dotPoly_sub_right {n : ℕ} (μ f g : Finset (Fin n) → ℝ) :
    dotPoly μ (f - g) = dotPoly μ f - dotPoly μ g := by
  simp [dotPoly, mul_sub, Finset.sum_sub_distrib]

lemma dotPoly_smul_right {n : ℕ} (μ : Finset (Fin n) → ℝ) (c : ℝ) (f : Finset (Fin n) → ℝ) :
    dotPoly μ (c • f) = c * dotPoly μ f := by
  simp only [dotPoly, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S _; ring

lemma dotPoly_add_left {n : ℕ} (μ₁ μ₂ f : Finset (Fin n) → ℝ) :
    dotPoly (μ₁ + μ₂) f = dotPoly μ₁ f + dotPoly μ₂ f := by
  simp [dotPoly, add_mul, Finset.sum_add_distrib]

lemma dotPoly_smul_left {n : ℕ} (c : ℝ) (μ f : Finset (Fin n) → ℝ) :
    dotPoly (c • μ) f = c * dotPoly μ f := by
  simp only [dotPoly, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro S _; ring

lemma dotPoly_sum_left {n : ℕ} {ι : Type*} (s : Finset ι)
    (μ : ι → Finset (Fin n) → ℝ) (f : Finset (Fin n) → ℝ) :
    dotPoly (∑ i ∈ s, μ i) f = ∑ i ∈ s, dotPoly (μ i) f := by
  simp only [dotPoly, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma dotPoly_elemSym_zero {n : ℕ} (μ : Finset (Fin n) → ℝ) :
    dotPoly μ (elemSym n 0) = μ ∅ := by
  unfold dotPoly elemSym
  rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
  · simp
  · intro S _ hS; simp [Finset.card_eq_zero, hS]
  · intro h; exact absurd (Finset.mem_univ ∅) h

lemma dotPoly_singleVar {n : ℕ} (μ : Finset (Fin n) → ℝ) (i : Fin n) :
    dotPoly μ (singleVar n i) = μ {i} := by
  unfold dotPoly singleVar
  rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
  · simp
  · intro S _ hS; simp [hS]
  · intro h; exact absurd (Finset.mem_univ {i}) h

lemma dotPoly_elemSym_one {n : ℕ} (μ : Finset (Fin n) → ℝ) :
    dotPoly μ (elemSym n 1) = ∑ i : Fin n, μ {i} := by
  rw [elemSym_one_eq_sum_singleVar]
  unfold dotPoly
  simp_rw [Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  exact dotPoly_singleVar μ i

lemma dotPoly_mulPoly {n : ℕ} (μ p q : Finset (Fin n) → ℝ) :
    dotPoly μ (mulPoly p q) =
      ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), p A * q B * μ (A ∪ B) := by
  unfold dotPoly mulPoly
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro A _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro B _
  rw [Finset.sum_eq_single (A ∪ B)]
  · simp [mul_comm]
  · intro U _ hU; simp [Ne.symm hU]
  · intro h; exact absurd (Finset.mem_univ (A ∪ B)) h

lemma dotPoly_eq_of_deg {n d : ℕ} {μ₁ μ₂ f : Finset (Fin n) → ℝ}
    (hf : hasDegLe d f) (hμ : ∀ S : Finset (Fin n), S.card ≤ d → μ₁ S = μ₂ S) :
    dotPoly μ₁ f = dotPoly μ₂ f := by
  unfold dotPoly
  apply Finset.sum_congr rfl; intro S _
  by_cases hS : S.card ≤ d
  · rw [hμ S hS]
  · rw [hf S (by omega), mul_zero, mul_zero]

/-- Dual level-`k` Sherali–Adams pseudo-moment cone (unnormalized conic form). -/
def ValidSAMoment (n k : ℕ) (μ : Finset (Fin n) → ℝ) : Prop :=
  (∀ I J : Finset (Fin n), Disjoint I J → I.card + J.card ≤ k + 1 →
    0 ≤ dotPoly μ (saAtom I J)) ∧
  (∀ I J : Finset (Fin n), Disjoint I J → I.card + J.card ≤ k →
    0 ≤ dotPoly μ (mulPoly (saAtom I J) (budgetSlack n)))

lemma sa_weak_duality {n k : ℕ} {μ f : Finset (Fin n) → ℝ}
    (hμ : ValidSAMoment n k μ) (hf : InSACone n k f) : 0 ≤ dotPoly μ f := by
  induction hf with
  | atom I J hd hc => exact hμ.1 I J hd hc
  | budget I J hd hc => exact hμ.2 I J hd hc
  | zero => rw [dotPoly_zero_right]
  | add _ _ ih1 ih2 => rw [dotPoly_add_right]; linarith
  | smul hc _ ih => rw [dotPoly_smul_right]; exact mul_nonneg hc ih

lemma validSA_add {n k : ℕ} {μ₁ μ₂ : Finset (Fin n) → ℝ}
    (h1 : ValidSAMoment n k μ₁) (h2 : ValidSAMoment n k μ₂) :
    ValidSAMoment n k (μ₁ + μ₂) := by
  refine ⟨fun I J hd hc => ?_, fun I J hd hc => ?_⟩
  · rw [dotPoly_add_left]; exact add_nonneg (h1.1 I J hd hc) (h2.1 I J hd hc)
  · rw [dotPoly_add_left]; exact add_nonneg (h1.2 I J hd hc) (h2.2 I J hd hc)

lemma validSA_smul {n k : ℕ} {c : ℝ} {μ : Finset (Fin n) → ℝ}
    (hc : 0 ≤ c) (hμ : ValidSAMoment n k μ) :
    ValidSAMoment n k (c • μ) := by
  refine ⟨fun I J hd hcard => ?_, fun I J hd hcard => ?_⟩
  · rw [dotPoly_smul_left]; exact mul_nonneg hc (hμ.1 I J hd hcard)
  · rw [dotPoly_smul_left]; exact mul_nonneg hc (hμ.2 I J hd hcard)

/-- Dual level-`d` Lasserre moment cone (PSD moment & localizing forms). -/
def ValidLasMoment (n d : ℕ) (μ : Finset (Fin n) → ℝ) : Prop :=
  (∀ p : Finset (Fin n) → ℝ, hasDegLe d p → 0 ≤ dotPoly μ (mulPoly p p)) ∧
  (∀ q : Finset (Fin n) → ℝ, hasDegLe (d - 1) q →
    0 ≤ dotPoly μ (mulPoly (budgetSlack n) (mulPoly q q)))

lemma las_weak_duality {n d : ℕ} {μ f : Finset (Fin n) → ℝ}
    (hμ : ValidLasMoment n d μ) (hf : InLasCone n d f) : 0 ≤ dotPoly μ f := by
  induction hf with
  | sq p hp => exact hμ.1 p hp
  | budgetSq q hq => exact hμ.2 q hq
  | zero => rw [dotPoly_zero_right]
  | add _ _ ih1 ih2 => rw [dotPoly_add_right]; linarith
  | smul hc _ ih => rw [dotPoly_smul_right]; exact mul_nonneg hc ih

lemma validLas_add {n d : ℕ} {μ₁ μ₂ : Finset (Fin n) → ℝ}
    (h1 : ValidLasMoment n d μ₁) (h2 : ValidLasMoment n d μ₂) :
    ValidLasMoment n d (μ₁ + μ₂) := by
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · rw [dotPoly_add_left]; exact add_nonneg (h1.1 p hp) (h2.1 p hp)
  · rw [dotPoly_add_left]; exact add_nonneg (h1.2 q hq) (h2.2 q hq)

lemma validLas_smul {n d : ℕ} {c : ℝ} {μ : Finset (Fin n) → ℝ}
    (hc : 0 ≤ c) (hμ : ValidLasMoment n d μ) :
    ValidLasMoment n d (c • μ) := by
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · rw [dotPoly_smul_left]; exact mul_nonneg hc (hμ.1 p hp)
  · rw [dotPoly_smul_left]; exact mul_nonneg hc (hμ.2 q hq)

lemma validLas_sum {n d : ℕ} {ι : Type*} (s : Finset ι)
    (μ : ι → Finset (Fin n) → ℝ) (hμ : ∀ i ∈ s, ValidLasMoment n d (μ i)) :
    ValidLasMoment n d (∑ i ∈ s, μ i) := by
  refine ⟨fun p hp => ?_, fun q hq => ?_⟩
  · rw [dotPoly_sum_left]; exact Finset.sum_nonneg fun i hi => (hμ i hi).1 p hp
  · rw [dotPoly_sum_left]; exact Finset.sum_nonneg fun i hi => (hμ i hi).2 q hq

/-! ## Section 4: Point-Mass Moments on Boolean Vertices -/

/-- Exact point-mass moment vector `δ_ξ(S) = ∏_{i ∈ S} ξ_i`. -/
def deltaMoment {n : ℕ} (ξ : Fin n → ℝ) : Finset (Fin n) → ℝ :=
  fun S => ∏ i ∈ S, ξ i

lemma dotPoly_deltaMoment {n : ℕ} (ξ : Fin n → ℝ) (f : Finset (Fin n) → ℝ) :
    dotPoly (deltaMoment ξ) f = evalPoly f ξ := by
  unfold dotPoly deltaMoment evalPoly
  apply Finset.sum_congr rfl; intro S _; ring

lemma prod_union_of_bool {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ∀ i : Fin n, ξ i = 0 ∨ ξ i = 1) (A B : Finset (Fin n)) :
    (∏ i ∈ A, ξ i) * (∏ i ∈ B, ξ i) = ∏ i ∈ A ∪ B, ξ i := by
  rw [← Finset.prod_union_inter]
  have hsq : ∀ C : Finset (Fin n), (∏ i ∈ C, ξ i) = 0 ∨ (∏ i ∈ C, ξ i) = 1 := by
    intro C
    classical
    induction C using Finset.induction_on with
    | empty => right; simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      rcases hξ a with h | h <;> rcases ih with ih | ih <;> simp [h, ih]
  have hsub : ∏ i ∈ A ∪ B, ξ i = (∏ i ∈ (A ∪ B) \ (A ∩ B), ξ i) * (∏ i ∈ A ∩ B, ξ i) := by
    rw [← Finset.prod_sdiff (Finset.inter_subset_left.trans Finset.subset_union_left)]
  rcases hsq (A ∩ B) with h0 | h1
  · rw [h0, mul_zero] at hsub ⊢
    rw [hsub]
  · rw [h1, mul_one]

lemma evalPoly_mulPoly_of_bool {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ∀ i : Fin n, ξ i = 0 ∨ ξ i = 1) (p q : Finset (Fin n) → ℝ) :
    evalPoly (mulPoly p q) ξ = evalPoly p ξ * evalPoly q ξ := by
  rw [← dotPoly_deltaMoment, dotPoly_mulPoly]
  simp only [deltaMoment]
  simp_rw [← prod_union_of_bool hξ]
  unfold evalPoly
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro A _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro B _
  ring

lemma evalPoly_elemSym_zero {n : ℕ} (ξ : Fin n → ℝ) :
    evalPoly (elemSym n 0) ξ = 1 := by
  rw [← dotPoly_deltaMoment, dotPoly_elemSym_zero]
  simp [deltaMoment]

lemma evalPoly_elemSym_one {n : ℕ} (ξ : Fin n → ℝ) :
    evalPoly (elemSym n 1) ξ = ∑ i : Fin n, ξ i := by
  rw [← dotPoly_deltaMoment, dotPoly_elemSym_one]
  simp [deltaMoment]

lemma evalPoly_budgetSlack {n : ℕ} (ξ : Fin n → ℝ) :
    evalPoly (budgetSlack n) ξ = 2 - ∑ i : Fin n, ξ i := by
  rw [← dotPoly_deltaMoment]
  unfold budgetSlack
  rw [dotPoly_sub_right, dotPoly_smul_right, dotPoly_deltaMoment, dotPoly_deltaMoment,
      evalPoly_elemSym_zero, evalPoly_elemSym_one]
  ring

lemma evalPoly_saAtom {n : ℕ} {ξ : Fin n → ℝ} (hξ : ∀ i, ξ i = 0 ∨ ξ i = 1)
    {I J : Finset (Fin n)} (hd : Disjoint I J) :
    evalPoly (saAtom I J) ξ = (∏ u ∈ I, ξ u) * (∏ v ∈ J, (1 - ξ v)) := by
  classical
  have hprodJ : ∏ v ∈ J, (1 - ξ v) = ∑ T ∈ J.powerset, (-1 : ℝ) ^ T.card * ∏ v ∈ T, ξ v := by
    have h1 : ∏ v ∈ J, (1 - ξ v) = ∏ v ∈ J, (-ξ v + 1) := by
      apply Finset.prod_congr rfl; intro v _; ring
    rw [h1, Finset.prod_add (fun v => -ξ v) (fun _ : Fin n => (1 : ℝ)) J]
    apply Finset.sum_congr rfl; intro T _
    simp only [Finset.prod_const_one, mul_one, Finset.prod_neg]
  rw [hprodJ, Finset.mul_sum]
  unfold evalPoly saAtom
  simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun T _ => I ∪ T) ?_ ?_ ?_ ?_
  · intro T hT
    have hTJ : T ⊆ J := Finset.mem_powerset.mp hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
      Finset.union_subset_union_right hTJ⟩
  · intro T₁ hT₁ T₂ hT₂ hEq
    have h1 : Disjoint I T₁ := Disjoint.mono_right (Finset.mem_powerset.mp hT₁) hd
    have h2 : Disjoint I T₂ := Disjoint.mono_right (Finset.mem_powerset.mp hT₂) hd
    have := congrArg (fun S => S \ I) hEq
    simpa [Finset.union_sdiff_cancel_left h1, Finset.union_sdiff_cancel_left h2] using this
  · intro S hS
    rcases (Finset.mem_filter.mp hS).2 with ⟨hIS, hSIJ⟩
    refine ⟨S \ I, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hIS⟩
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxI⟩
    exact (Finset.mem_union.mp (hSIJ hxS)).resolve_left hxI
  · intro T hT
    have hdisj : Disjoint I T := Disjoint.mono_right (Finset.mem_powerset.mp hT) hd
    rw [Finset.union_sdiff_cancel_left hdisj]
    rw [← prod_union_of_bool hξ I T]
    ring

lemma deltaMoment_validSA {n k : ℕ} {ξ : Fin n → ℝ} (hξ : ξ ∈ budgetedVertices n 2) :
    ValidSAMoment n k (deltaMoment ξ) := by
  rcases hξ with ⟨hbool, hsum⟩
  norm_num at hsum
  have h01 : ∀ i, 0 ≤ ξ i ∧ 0 ≤ 1 - ξ i := by
    intro i; rcases hbool i with h | h <;> simp [h]
  have hatom : ∀ I J : Finset (Fin n), Disjoint I J → 0 ≤ evalPoly (saAtom I J) ξ := by
    intro I J hd
    rw [evalPoly_saAtom hbool hd]
    exact mul_nonneg (Finset.prod_nonneg fun u _ => (h01 u).1)
      (Finset.prod_nonneg fun v _ => (h01 v).2)
  refine ⟨fun I J hd _ => ?_, fun I J hd _ => ?_⟩
  · rw [dotPoly_deltaMoment]; exact hatom I J hd
  · rw [dotPoly_deltaMoment, evalPoly_mulPoly_of_bool hbool, evalPoly_budgetSlack]
    exact mul_nonneg (hatom I J hd) (by linarith)

lemma deltaMoment_validLas {n d : ℕ} {ξ : Fin n → ℝ} (hξ : ξ ∈ budgetedVertices n 2) :
    ValidLasMoment n d (deltaMoment ξ) := by
  rcases hξ with ⟨hbool, hsum⟩
  norm_num at hsum
  refine ⟨fun p _ => ?_, fun q _ => ?_⟩
  · rw [dotPoly_deltaMoment, evalPoly_mulPoly_of_bool hbool]
    exact mul_self_nonneg _
  · rw [dotPoly_deltaMoment, evalPoly_mulPoly_of_bool hbool, evalPoly_mulPoly_of_bool hbool,
        evalPoly_budgetSlack]
    exact mul_nonneg (by linarith) (mul_self_nonneg _)

lemma zero_mem_budgetedVertices (n G : ℕ) : (0 : Fin n → ℝ) ∈ budgetedVertices n G := by
  refine ⟨fun _ => Or.inl rfl, ?_⟩
  simp

lemma unit_mem_budgetedVertices {n G : ℕ} (hG : 1 ≤ G) (i : Fin n) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ budgetedVertices n G := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; right; simp
    · left; simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_apply]
    exact_mod_cast hG

lemma pair_mem_budgetedVertices {n G : ℕ} (hG : 2 ≤ G) {i j : Fin n} (hij : i ≠ j) :
    (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin n → ℝ) ∈ budgetedVertices n G := by
  refine ⟨fun l => ?_, ?_⟩
  · by_cases hli : l = i
    · subst hli; right; simp [Pi.single_eq_of_ne hij]
    · by_cases hlj : l = j
      · subst hlj; right; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · left; simp [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    have h2 : (2 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    linarith

lemma deltaMoment_zero {n : ℕ} (S : Finset (Fin n)) :
    deltaMoment (0 : Fin n → ℝ) S = if S = ∅ then 1 else 0 := by
  unfold deltaMoment
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [if_neg hS]
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hS
    exact Finset.prod_eq_zero ha rfl

lemma deltaMoment_unit {n : ℕ} (i : Fin n) (S : Finset (Fin n)) :
    deltaMoment (Pi.single i (1 : ℝ) : Fin n → ℝ) S = if S ⊆ {i} then 1 else 0 := by
  unfold deltaMoment
  by_cases hS : S ⊆ {i}
  · rw [if_pos hS]
    apply Finset.prod_eq_one; intro x hx
    have hxi : x = i := Finset.mem_singleton.mp (hS hx)
    subst hxi; simp
  · rw [if_neg hS]
    obtain ⟨x, hxS, hxnot⟩ := Finset.not_subset.mp hS
    have hxi : x ≠ i := fun h => hxnot (Finset.mem_singleton.mpr h)
    exact Finset.prod_eq_zero hxS (by simp [Pi.single_eq_of_ne hxi])

lemma deltaMoment_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) (S : Finset (Fin n)) :
    deltaMoment (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin n → ℝ) S =
      if S ⊆ {i, j} then 1 else 0 := by
  unfold deltaMoment
  by_cases hS : S ⊆ {i, j}
  · rw [if_pos hS]
    apply Finset.prod_eq_one; intro x hx
    rcases Finset.mem_insert.mp (hS hx) with rfl | hxj
    · simp [Pi.single_eq_of_ne hij]
    · have := Finset.mem_singleton.mp hxj; subst this; simp [Pi.single_eq_of_ne (Ne.symm hij)]
  · rw [if_neg hS]
    obtain ⟨x, hxS, hxnot⟩ := Finset.not_subset.mp hS
    have hxi : x ≠ i := fun h => hxnot (by simp [h])
    have hxj : x ≠ j := fun h => hxnot (by simp [h])
    exact Finset.prod_eq_zero hxS (by simp [Pi.single_eq_of_ne hxi, Pi.single_eq_of_ne hxj])

/-- Universal lower bound `1 ≤ η` for every `η ∈ saLevelsN2 n k` (`n ≥ 1`). -/
lemma saLevels_ge_one {n k : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η ∈ saLevelsN2 n k) :
    1 ≤ η := by
  rcases hη with ⟨y, _, _, hR2, hR4⟩
  have hμ : ValidSAMoment n k (deltaMoment (0 : Fin n → ℝ)) :=
    deltaMoment_validSA (zero_mem_budgetedVertices n 2)
  have h2 := sa_weak_duality hμ hR2
  have h4 := sa_weak_duality hμ (hR4 ⟨0, hn⟩)
  simp only [dotPoly_sub_right, dotPoly_smul_right, dotPoly_deltaMoment,
    evalPoly_elemSym_zero, evalPoly_elemSym_one, dotPoly_singleVar, deltaMoment_zero,
    Pi.zero_apply, Finset.sum_const_zero, sub_zero, mul_one, Finset.singleton_ne_empty,
    ↓reduceIte] at h2 h4
  linarith

/-- Universal lower bound `1 ≤ η` for every `η ∈ lasLevelsN2 n d degY` (`n ≥ 1`). -/
lemma lasLevels_ge_one {n d degY : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : η ∈ lasLevelsN2 n d degY) :
    1 ≤ η := by
  rcases hη with ⟨y, _, _, hR2, hR4⟩
  have hμ : ValidLasMoment n d (deltaMoment (0 : Fin n → ℝ)) :=
    deltaMoment_validLas (zero_mem_budgetedVertices n 2)
  have h2 := las_weak_duality hμ hR2
  have h4 := las_weak_duality hμ (hR4 ⟨0, hn⟩)
  simp only [dotPoly_sub_right, dotPoly_smul_right, dotPoly_deltaMoment,
    evalPoly_elemSym_zero, evalPoly_elemSym_one, dotPoly_singleVar, deltaMoment_zero,
    Pi.zero_apply, Finset.sum_const_zero, sub_zero, mul_one, Finset.singleton_ne_empty,
    ↓reduceIte] at h2 h4
  linarith

end Solution.PolyAlgebra
