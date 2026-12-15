import Robust.Hierarchy.Challenge
import Robust.Hierarchy.Solution.PolyAlgebra

/-!
# Parts III & IV Proof: Exact Lasserre Level-2 Barrier (`10/9`) and Constant-Rank Level-3 Collapse (`1`)

Proves Parts III and IV of `Challenge.sherali_adams_lasserre_budgeted_aro`:
1. **Part III (`∀ n ≥ 4`):** `sInf (lasLevelsN2 n 2 2) = 10 / 9 ∧ (10 / 9 : ℝ) ∈ lasLevelsN2 n 2 2`:
   - Primal upper bound: parabolic QDR `y_{10/9} = e₀ - (8/9) e₁ + (8/9) e₂ = (4/9)(e₁ - (3/2) e₀)²`
     with explicit `InLasCone n 2` certificates for `(R1)`, `(R2)`, and `(R4_i)`.
   - Dual lower bound over ALL (possibly non-symmetric) quadratic decision rules:
     3-measure `ValidLasMoment n 2` witness `μ₁ = (8/9) • fallingMoment n`, `μ₂ = (1/9) • δ_0`,
     `μ₄(i) = (2/3) δ_{e_i} + (1/3)/(n-1) ∑_{j ≠ i} δ_{e_i + e_j}`, where `ValidLasMoment n 2 (fallingMoment n)`
     is proved constructively for all `n ≥ 4` via the exact 7-invariant 3-term SOS congruence identity.
2. **Part IV (`∀ n ≥ 3`):** `sInf (lasLevelsN2 n 3 2) = 1 ∧ 1 ∈ lasLevelsN2 n 3 2`:
   - Primal upper bound: `yQuadExact n = e₀ - e₁ + e₂` with explicit rational `InLasCone n 3`
     certificates (`(1/2)(2 - e₁)(e₁ - e₀)² + 3 e₃` for `(R1)`, `e₂` for `(R2)`, and
     `(1/2)(2 - e₁) ∑_{j≠i} x_j² + (1/2) ∑_{j≠i} ((1 - x_i) x_j)²` for `(R4_i)`).
   - Dual lower bound: `1 ≤ η` from `lasLevels_ge_one`.
-/

noncomputable section

open scoped BigOperators
open Challenge Finset Solution.PolyAlgebra

namespace Solution.LasserreSeparation

/-! ## Section 1: Elementary SOS Building Blocks in `InLasCone` -/

lemma elemSym_mem_LasCone {n d r : ℕ} (hr : r ≤ d) :
    InLasCone n d (elemSym n r) := by
  rw [elemSym_eq_sum_monom]
  apply InLasCone.sum; intro S hS
  have hScard : S.card = r := (Finset.mem_filter.mp hS).2
  rw [← mulPoly_monom_self S]
  exact InLasCone.sq (monom S) (hasDegLe_monom (by omega))

lemma mulPoly_elemSym_one_sq (n : ℕ) :
    mulPoly (elemSym n 1) (elemSym n 1) = elemSym n 1 + (2 : ℝ) • elemSym n 2 := by
  rw [mulPoly_elemSym_one]
  funext S; simp

/-- Shared exact SOS identity for `(e₁ - x_i) - e₂` in `InLasCone n 2`:
`(e₁ - x_i) - e₂ = (1/2)(2 - e₁) ∑_{j ≠ i} x_j² + (1/2) ∑_{j ≠ i} ((1 - x_i) x_j)²`. -/
lemma residual_R4_mem_LasCone {n d : ℕ} (hd : 2 ≤ d) (i : Fin n) :
    InLasCone n d (elemSym n 1 - singleVar n i - elemSym n 2) := by
  let p : Fin n → Finset (Fin n) → ℝ := fun j => singleVar n j - monom {j, i}
  have hp_sq : ∀ j ∈ Finset.univ.erase i, mulPoly (p j) (p j) = p j := by
    intro j _
    dsimp only [p]
    rw [mulPoly_sub_left, mulPoly_sub_right, mulPoly_sub_right, ← monom_singleton,
        mulPoly_monom_self, mulPoly_monom_self, mulPoly_monom, mulPoly_monom]
    have h1 : ({j} : Finset (Fin n)) ∪ {j, i} = {j, i} := by ext x; simp
    have h2 : ({j, i} : Finset (Fin n)) ∪ {j} = {j, i} := by ext x; simp; tauto
    rw [h1, h2]
    funext S; simp
  have hp_deg : ∀ j : Fin n, hasDegLe d (p j) := by
    intro j
    apply hasDegLe_sub (hasDegLe_singleVar (by omega) j)
    apply hasDegLe_monom
    calc ({j, i} : Finset (Fin n)).card ≤ ({i} : Finset (Fin n)).card + 1 :=
          Finset.card_insert_le j {i}
      _ = 2 := by simp
      _ ≤ d := hd
  have hterm1 : InLasCone n d ((1 / 2 : ℝ) •
      ∑ j ∈ Finset.univ.erase i, mulPoly (budgetSlack n) (mulPoly (singleVar n j) (singleVar n j))) := by
    apply InLasCone.smul (by norm_num)
    apply InLasCone.sum; intro j _
    exact InLasCone.budgetSq (singleVar n j) (hasDegLe_singleVar (by omega) j)
  have hterm2 : InLasCone n d ((1 / 2 : ℝ) •
      ∑ j ∈ Finset.univ.erase i, mulPoly (p j) (p j)) := by
    apply InLasCone.smul (by norm_num)
    apply InLasCone.sum; intro j _
    exact InLasCone.sq (p j) (hp_deg j)
  have hsum_cone := InLasCone.add hterm1 hterm2
  have hbud_j : ∀ j : Fin n,
      mulPoly (budgetSlack n) (mulPoly (singleVar n j) (singleVar n j)) =
        singleVar n j - ∑ u ∈ Finset.univ.erase j, monom {j, u} := by
    intro j
    rw [← monom_singleton, mulPoly_monom_self, mulPoly_comm]
    unfold budgetSlack
    rw [mulPoly_sub_right, mulPoly_smul_right, mulPoly_elemSym_zero_right,
        elemSym_one_eq_sum_singleVar, mulPoly_sum_right]
    simp_rw [← monom_singleton, mulPoly_monom]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [Finset.union_idempotent]
    have hpair : ∀ u ∈ Finset.univ.erase j, monom ({j} ∪ {u}) = monom {j, u} := by
      intro u _; congr 1
    rw [Finset.sum_congr rfl hpair]
    funext S; simp [monom_singleton]; ring
  have hpair_sum :
      (∑ j ∈ Finset.univ.erase i, monom {j, i}) +
        (∑ j ∈ Finset.univ.erase i, ∑ u ∈ Finset.univ.erase j, monom {j, u}) =
      (2 : ℝ) • elemSym n 2 := by
    funext S
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monom, elemSym]
    by_cases hS2 : S.card = 2
    · rw [if_pos hS2, mul_one]
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS2
      have hpair_eq : ∀ x y : Fin n, ({a, b} : Finset (Fin n)) = {x, y} ↔
          (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        intro x y
        constructor
        · intro h
          have hx : x ∈ ({a, b} : Finset (Fin n)) := h ▸ (by simp)
          have hy : y ∈ ({a, b} : Finset (Fin n)) := h ▸ (by simp)
          have ha : a ∈ ({x, y} : Finset (Fin n)) := h ▸ (by simp)
          have hb : b ∈ ({x, y} : Finset (Fin n)) := h ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy ha hb
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · ext z; simp [or_comm]
      have hinner2 : ∀ j : Fin n,
          (∑ u ∈ Finset.univ.erase j, if ({a, b} : Finset (Fin n)) = {j, u} then (1 : ℝ) else 0) =
            if j = a ∨ j = b then 1 else 0 := by
        intro j
        by_cases hja : j = a
        · subst hja
          rw [if_pos (Or.inl rfl), Finset.sum_eq_single b]
          · simp
          · intro u _ hub
            exact if_neg (by rw [hpair_eq]; rintro (⟨_, rfl⟩ | ⟨h1, _⟩) <;> contradiction)
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩) h
        · by_cases hjb : j = b
          · subst hjb
            rw [if_pos (Or.inr rfl), Finset.sum_eq_single a]
            · simp [hpair_eq]
            · intro u _ hua
              exact if_neg (by rw [hpair_eq]; rintro (⟨h1, _⟩ | ⟨_, rfl⟩) <;> contradiction)
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩) h
          · rw [if_neg (by tauto)]
            apply Finset.sum_eq_zero; intro u _
            exact if_neg (by rw [hpair_eq]; rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction)
      simp_rw [hinner2]
      by_cases hia : i = a
      · subst hia
        have hs1 : ∑ j ∈ Finset.univ.erase i, (if ({i, b} : Finset (Fin n)) = {j, i} then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single b]
          · simp [hpair_eq]
          · intro j _ hjb
            exact if_neg (by rw [hpair_eq]; rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction)
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩) h
        have hs2 : ∑ j ∈ Finset.univ.erase i, (if j = i ∨ j = b then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro j hj hjb; simp [Finset.ne_of_mem_erase hj, hjb]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩) h
        rw [hs1, hs2]; norm_num
      · by_cases hib : i = b
        · subst hib
          have hs1 : ∑ j ∈ Finset.univ.erase i, (if ({a, i} : Finset (Fin n)) = {j, i} then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single a]
            · simp [hpair_eq]
            · intro j _ hja
              exact if_neg (by rw [hpair_eq]; rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> contradiction)
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩) h
          have hs2 : ∑ j ∈ Finset.univ.erase i, (if j = a ∨ j = i then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_eq_single a]
            · simp
            · intro j hj hja; simp [Finset.ne_of_mem_erase hj, hja]
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩) h
          rw [hs1, hs2]; norm_num
        · have hs1 : ∑ j ∈ Finset.univ.erase i, (if ({a, b} : Finset (Fin n)) = {j, i} then (1 : ℝ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            exact if_neg (by rw [hpair_eq]; rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> contradiction)
          have hs2 : ∑ j ∈ Finset.univ.erase i, (if j = a ∨ j = b then (1 : ℝ) else 0) = 2 := by
            have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ.erase i := by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hxb
              · exact Finset.mem_erase.mpr ⟨Ne.symm hia, Finset.mem_univ _⟩
              · rw [Finset.mem_singleton.mp hxb]
                exact Finset.mem_erase.mpr ⟨Ne.symm hib, Finset.mem_univ _⟩
            rw [← Finset.sum_subset hsub]
            · rw [Finset.sum_pair hab]; norm_num
            · intro j _ hj
              have h1 : j ≠ a := fun h => hj (by simp [h])
              have h2 : j ≠ b := fun h => hj (by simp [h])
              simp [h1, h2]
          rw [hs1, hs2]; norm_num
    · rw [if_neg hS2, mul_zero]
      have hs1 : ∑ j ∈ Finset.univ.erase i, (if S = {j, i} then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j hj
        exact if_neg (fun hEq => hS2 (by rw [hEq, Finset.card_pair (Finset.ne_of_mem_erase hj)]))
      have hs2 : ∑ j ∈ Finset.univ.erase i, ∑ u ∈ Finset.univ.erase j,
          (if S = {j, u} then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _; apply Finset.sum_eq_zero; intro u hu
        exact if_neg (fun hEq => hS2 (by rw [hEq, Finset.card_pair (Finset.ne_of_mem_erase hu).symm]))
      rw [hs1, hs2, add_zero]
  have hsum_sv : ∑ j ∈ Finset.univ.erase i, singleVar n j = elemSym n 1 - singleVar n i := by
    rw [elemSym_one_eq_sum_singleVar, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    funext S; simp
  have heq :
      (1 / 2 : ℝ) • ∑ j ∈ Finset.univ.erase i, mulPoly (budgetSlack n) (mulPoly (singleVar n j) (singleVar n j)) +
      (1 / 2 : ℝ) • ∑ j ∈ Finset.univ.erase i, mulPoly (p j) (p j) =
      elemSym n 1 - singleVar n i - elemSym n 2 := by
    simp_rw [hbud_j]
    rw [Finset.sum_congr rfl hp_sq]
    dsimp only [p]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum_sv]
    funext S
    have hpS := congrFun hpair_sum S
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpS ⊢
    linarith
  rwa [heq] at hsum_cone

/-! ## Section 2: Part III Primal Upper Bound (`10 / 9 ∈ lasLevelsN2 n 2 2`) -/

lemma ten_ninths_mem_lasLevels2 {n : ℕ} : (10 / 9 : ℝ) ∈ lasLevelsN2 n 2 2 := by
  let y : Finset (Fin n) → ℝ := elemSym n 0 - (8 / 9 : ℝ) • elemSym n 1 + (8 / 9 : ℝ) • elemSym n 2
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · exact hasDegLe_add
      (hasDegLe_sub (hasDegLe_elemSym (by omega)) (hasDegLe_smul (hasDegLe_elemSym (by omega))))
      (hasDegLe_smul (hasDegLe_elemSym (by omega)))
  · let p : Finset (Fin n) → ℝ := elemSym n 1 - (3 / 2 : ℝ) • elemSym n 0
    have hp_deg : hasDegLe 2 p :=
      hasDegLe_sub (hasDegLe_elemSym (by omega)) (hasDegLe_smul (hasDegLe_elemSym (by omega)))
    have hsq : (4 / 9 : ℝ) • mulPoly p p = y := by
      dsimp only [p, y]
      simp only [mulPoly_sub_left, mulPoly_sub_right, mulPoly_smul_left, mulPoly_smul_right,
        mulPoly_elemSym_zero_left, mulPoly_elemSym_zero_right, mulPoly_elemSym_one_sq]
      funext S; simp; ring
    rw [← hsq]
    exact InLasCone.smul (by norm_num) (InLasCone.sq p hp_deg)
  · have hR2 : y - (elemSym n 0 - elemSym n 1) =
        (1 / 9 : ℝ) • elemSym n 1 + (8 / 9 : ℝ) • elemSym n 2 := by
      dsimp only [y]; funext S; simp; ring
    rw [hR2]
    exact InLasCone.add (InLasCone.smul (by norm_num) (elemSym_mem_LasCone (by omega)))
      (InLasCone.smul (by norm_num) (elemSym_mem_LasCone (by omega)))
  · intro i
    have hsq1 : mulPoly (elemSym n 0 - singleVar n i) (elemSym n 0 - singleVar n i) =
        elemSym n 0 - singleVar n i := by
      simp only [mulPoly_sub_left, mulPoly_sub_right,
        mulPoly_elemSym_zero_left, mulPoly_elemSym_zero_right]
      rw [← monom_singleton, mulPoly_monom_self]
      funext S; simp
    have hR4 : (10 / 9 : ℝ) • elemSym n 0 - y - singleVar n i =
        (1 / 9 : ℝ) • mulPoly (elemSym n 0 - singleVar n i) (elemSym n 0 - singleVar n i) +
        (8 / 9 : ℝ) • (elemSym n 1 - singleVar n i - elemSym n 2) := by
      rw [hsq1]
      dsimp only [y]; funext S; simp; ring
    rw [hR4]
    exact InLasCone.add
      (InLasCone.smul (by norm_num)
        (InLasCone.sq _ (hasDegLe_sub (hasDegLe_elemSym (by omega)) (hasDegLe_singleVar (by omega) i))))
      (InLasCone.smul (by norm_num) (residual_R4_mem_LasCone (by omega) i))

/-! ## Section 3: Exact Falling-Factorial `s = 3/2` Dual Moment & 7-Invariant SOS Congruence (`n ≥ 4`) -/

/-- Falling-factorial symmetric pseudo-moment at `s = 3/2` (degrees `0..4`):
`m_0 = 1`, `m_1 = 3/(2n)`, `m_2 = 3/(4n(n-1))`, `m_3 = -3/(8n(n-1)(n-2))`,
`m_4 = 9/(16n(n-1)(n-2)(n-3))`. -/
def fallingVal (n r : ℕ) : ℝ :=
  match r with
  | 0 => 1
  | 1 => 3 / (2 * (n : ℝ))
  | 2 => 3 / (4 * (n : ℝ) * ((n : ℝ) - 1))
  | 3 => -3 / (8 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2))
  | 4 => 9 / (16 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))
  | _ => 0

/-- Symmetric Boolean pseudo-moment functional induced by `fallingVal n`. -/
def fallingMoment (n : ℕ) : Finset (Fin n) → ℝ :=
  fun S => fallingVal n S.card

/-- Exact localizing identity: for `r ∈ {0, 1, 2}`,
`(2 - r) * m_r - (n - r) * m_{r+1} = (1/2) * m_r`. -/
lemma fallingVal_localizing {n : ℕ} (hn : 4 ≤ n) {r : ℕ} (hr : r ≤ 2) :
    ((2 : ℝ) - (r : ℝ)) * fallingVal n r - ((n : ℝ) - (r : ℝ)) * fallingVal n (r + 1) =
      (1 / 2 : ℝ) * fallingVal n r := by
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  match r with
  | 0 => simp only [fallingVal, Nat.cast_zero]; field_simp; ring
  | 1 => simp only [fallingVal, Nat.cast_one]; field_simp; ring
  | 2 => simp only [fallingVal, Nat.cast_ofNat]; field_simp; ring
  | _ + 3 => omega

/-! ### Section 3.1: Modular Finset Cardinality & Degree-2 Splitting Helpers -/

private lemma card_union_single_single {n : ℕ} (i j : Fin n) :
    (({i} : Finset (Fin n)) ∪ {j}).card = if i = j then 1 else 2 := by
  by_cases h : i = j
  · subst h; simp
  · simp [h, Finset.card_pair h]

private lemma card_union_single_pair {n : ℕ} {i a b : Fin n} (hab : a ≠ b) :
    (({i} : Finset (Fin n)) ∪ {a, b}).card = if i = a ∨ i = b then 2 else 3 := by
  by_cases h : i = a ∨ i = b
  · rw [if_pos h]
    have hsub : ({i} : Finset (Fin n)) ⊆ {a, b} := by rcases h with rfl | rfl <;> simp
    rw [Finset.union_eq_right.mpr hsub, Finset.card_pair hab]
  · rw [if_neg h]
    have h1 : i ∉ ({a, b} : Finset (Fin n)) := by simp [not_or.mp h]
    rw [Finset.singleton_union, Finset.card_insert_of_notMem h1, Finset.card_pair hab]

private lemma card_union_pair_pair {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    (({a, b} : Finset (Fin n)) ∪ {c, d}).card =
      if (a = c ∧ b = d) ∨ (a = d ∧ b = c) then 2
      else if a = c ∨ a = d ∨ b = c ∨ b = d then 3
      else 4 := by
  by_cases h2 : (a = c ∧ b = d) ∨ (a = d ∧ b = c)
  · rw [if_pos h2]
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [Finset.card_pair hab]
    · have : ({a, b} : Finset (Fin n)) ∪ {b, a} = {a, b} := by ext x; simp; tauto
      rw [this, Finset.card_pair hab]
  · rw [if_neg h2]
    have hadd := Finset.card_union_add_card_inter ({a, b} : Finset (Fin n)) {c, d}
    rw [Finset.card_pair hab, Finset.card_pair hcd] at hadd
    by_cases h3 : a = c ∨ a = d ∨ b = c ∨ b = d
    · rw [if_pos h3]
      have hinter : (({a, b} : Finset (Fin n)) ∩ {c, d}).card = 1 := by
        rcases h3 with rfl | rfl | rfl | rfl
        · have hbd : b ≠ d := fun h => h2 (Or.inl ⟨rfl, h⟩)
          have : ({a, b} : Finset (Fin n)) ∩ {a, d} = {a} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h1 | h2⟩ <;> simp_all
            · rintro rfl; simp
          rw [this]; simp
        · have hbc : b ≠ c := fun h => h2 (Or.inr ⟨rfl, h⟩)
          have : ({a, b} : Finset (Fin n)) ∩ {c, a} = {a} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h1 | h2⟩ <;> simp_all
            · rintro rfl; simp
          rw [this]; simp
        · have had : a ≠ d := fun h => h2 (Or.inr ⟨h, rfl⟩)
          have : ({a, b} : Finset (Fin n)) ∩ {b, d} = {b} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h1 | h2⟩ <;> simp_all
            · rintro rfl; simp
          rw [this]; simp
        · have hac : a ≠ c := fun h => h2 (Or.inl ⟨h, rfl⟩)
          have : ({a, b} : Finset (Fin n)) ∩ {c, b} = {b} := by
            ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h1 | h2⟩ <;> simp_all
            · rintro rfl; simp
          rw [this]; simp
      omega
    · rw [if_neg h3]
      have hinter : ({a, b} : Finset (Fin n)) ∩ {c, d} = ∅ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, h1 | h2⟩ <;> simp_all
      rw [hinter, Finset.card_empty] at hadd
      omega

private lemma sum_deg2_split {n : ℕ} (p : Finset (Fin n) → ℝ) (hp : hasDegLe 2 p)
    (G : Finset (Fin n) → ℝ) :
    ∑ A : Finset (Fin n), p A * G A =
      p ∅ * G ∅ + (∑ i : Fin n, p {i} * G {i}) +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else p {i, j}) * G {i, j} := by
  let F0 : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.card = 0)
  let F1 : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.card = 1)
  let F2 : Finset (Finset (Fin n)) := Finset.univ.filter (fun S => S.card = 2)
  have hF0_eq : F0 = {∅} := by ext S; simp [F0]
  have hsum_F1 : ∀ g : Finset (Fin n) → ℝ, ∑ A ∈ F1, g A = ∑ i : Fin n, g {i} := by
    intro g
    refine Finset.sum_bij
      (fun A hA => (Finset.card_eq_one.mp (Finset.mem_filter.mp hA).2).choose) ?_ ?_ ?_ ?_
    · intro A _; exact Finset.mem_univ _
    · intro A hA B hB hEq
      have hA' := (Finset.card_eq_one.mp (Finset.mem_filter.mp hA).2).choose_spec
      have hB' := (Finset.card_eq_one.mp (Finset.mem_filter.mp hB).2).choose_spec
      rw [hA', hB', hEq]
    · intro i _
      refine ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton i⟩, ?_⟩
      have hspec := (Finset.card_eq_one.mp (Finset.card_singleton i)).choose_spec
      exact Finset.singleton_injective hspec.symm
    · intro A hA
      have hA' := (Finset.card_eq_one.mp (Finset.mem_filter.mp hA).2).choose_spec
      conv_lhs => rw [hA']
  have hsum_F2 : ∀ g : Finset (Fin n) → ℝ,
      2 * ∑ A ∈ F2, g A = ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else g {i, j} := by
    intro g
    have hinner : ∀ A ∈ F2,
        ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ ({i, j} : Finset (Fin n)) = A then g A else 0) =
          2 * g A := by
      intro A hA
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp hA).2
      have hpair_eq : ∀ x y : Fin n, (x ≠ y ∧ ({x, y} : Finset (Fin n)) = {a, b}) ↔
          (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
        intro x y
        constructor
        · rintro ⟨hxy, hEq⟩
          have hx : x ∈ ({a, b} : Finset (Fin n)) := hEq ▸ (by simp)
          have hy : y ∈ ({a, b} : Finset (Fin n)) := hEq ▸ (by simp)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hxy
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hxy
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, rfl⟩
          · exact ⟨Ne.symm hab, by ext z; simp [or_comm]⟩
      simp_rw [hpair_eq]
      rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hab]
        have ha_sum : ∑ y : Fin n, (if (a = a ∧ y = b) ∨ (a = b ∧ y = a) then g {a, b} else 0) = g {a, b} := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro y _ hy; simp [hy, hab]
          · intro h; exact absurd (Finset.mem_univ b) h
        have hb_sum : ∑ y : Fin n, (if (b = a ∧ y = b) ∨ (b = b ∧ y = a) then g {a, b} else 0) = g {a, b} := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro y _ hy; simp [hy, Ne.symm hab]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [ha_sum, hb_sum]; ring
      · intro x _ hx
        have hxa : x ≠ a := fun h => hx (by simp [h])
        have hxb : x ≠ b := fun h => hx (by simp [h])
        apply Finset.sum_eq_zero; intro y _; simp [hxa, hxb]
    calc 2 * ∑ A ∈ F2, g A = ∑ A ∈ F2, (2 * g A) := by rw [Finset.mul_sum]
      _ = ∑ A ∈ F2, ∑ i : Fin n, ∑ j : Fin n,
            (if i ≠ j ∧ ({i, j} : Finset (Fin n)) = A then g A else 0) :=
          Finset.sum_congr rfl fun A hA => (hinner A hA).symm
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ A ∈ F2,
            (if i ≠ j ∧ ({i, j} : Finset (Fin n)) = A then g A else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ j : Fin n, if i = j then 0 else g {i, j} := by
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _
          by_cases hij : i = j
          · simp [hij]
          · rw [if_neg hij]
            rw [Finset.sum_eq_single ({i, j} : Finset (Fin n))]
            · simp [hij]
            · intro A _ hAne; simp [Ne.symm hAne]
            · intro h
              exact absurd (Finset.mem_filter.mpr
                ⟨Finset.mem_univ ({i, j} : Finset (Fin n)), Finset.card_pair hij⟩) h
  have hsub : F0 ∪ F1 ∪ F2 ⊆ Finset.univ := Finset.subset_univ _
  have hd01 : Disjoint F0 F1 := Finset.disjoint_left.mpr fun S h0 h1 => by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hd012 : Disjoint (F0 ∪ F1) F2 := Finset.disjoint_left.mpr fun S h01 h2 => by
    have h2c := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h01 with h0 | h1
    · have := (Finset.mem_filter.mp h0).2; omega
    · have := (Finset.mem_filter.mp h1).2; omega
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_union hd012, Finset.sum_union hd01, hF0_eq, Finset.sum_singleton, hsum_F1]
    congr 1
    have h2 := hsum_F2 (fun A => p A * G A)
    have h2' : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else p {i, j} * G {i, j}) =
        ∑ i : Fin n, ∑ j : Fin n, (if i = j then 0 else p {i, j}) * G {i, j} := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> simp
    rw [h2'] at h2
    linarith
  · intro A _ hnot
    have hgt : 2 < A.card := by
      by_contra hle
      push_neg at hle
      apply hnot
      have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
      rcases this with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [hp A hgt, zero_mul]

/-! ### Section 3.2: Modular Block-Sum & Congruence Lemmas for `M_2(fallingMoment n)` -/

private lemma fallingMoment_B11 {n : ℕ} (c1 : Fin n → ℝ) :
    ∑ i : Fin n, c1 i * ∑ j : Fin n, c1 j * fallingMoment n ({i} ∪ {j}) =
      (∑ i : Fin n, (c1 i) ^ 2) * fallingVal n 1 +
      ((∑ i : Fin n, c1 i) ^ 2 - ∑ i : Fin n, (c1 i) ^ 2) * fallingVal n 2 := by
  let m1 := fallingVal n 1
  let m2 := fallingVal n 2
  have hmul : ∀ i : Fin n, c1 i * ∑ j : Fin n, c1 j * fallingMoment n ({i} ∪ {j}) =
      ∑ j : Fin n, (c1 i * c1 j * m2 + if i = j then (c1 i) ^ 2 * (m1 - m2) else 0) := by
    intro i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp only [fallingMoment, card_union_single_single]
    split_ifs with h
    · subst h; dsimp only [m1, m2]; ring
    · dsimp only [m2]; ring
  simp_rw [hmul, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, c1 i * c1 j * m2 = (∑ i : Fin n, c1 i) ^ 2 * m2 := by
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
  have h2 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (c1 i) ^ 2 * (m1 - m2) else 0) =
      (∑ i : Fin n, (c1 i) ^ 2) * (m1 - m2) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    simp
  rw [h1, h2]; ring

private lemma fallingMoment_B12 {n : ℕ} (c1 : Fin n → ℝ) (c2 : Fin n → Fin n → ℝ)
    (hc2_symm : ∀ i j, c2 i j = c2 j i) (hc2_diag : ∀ i, c2 i i = 0) :
    ∑ i : Fin n, c1 i * ((1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
          c2 a b * fallingMoment n ({i} ∪ {a, b})) =
      (∑ i : Fin n, c1 i * ∑ j : Fin n, c2 i j) * fallingVal n 2 +
      ((∑ i : Fin n, c1 i) * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, c2 i j) -
        ∑ i : Fin n, c1 i * ∑ j : Fin n, c2 i j) * fallingVal n 3 := by
  let deg2 : Fin n → ℝ := fun i => ∑ j : Fin n, c2 i j
  let u1 : ℝ := ∑ i : Fin n, c1 i
  let u2 : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, deg2 i
  let C12 : ℝ := ∑ i : Fin n, c1 i * deg2 i
  let m2 := fallingVal n 2
  let m3 := fallingVal n 3
  have hterm : ∀ i a b : Fin n,
      c1 i * (c2 a b * fallingMoment n ({i} ∪ {a, b})) =
        c1 i * c2 a b * m3 +
          (if i = a then c1 i * c2 i b * (m2 - m3) else 0) +
          (if i = b then c1 i * c2 a i * (m2 - m3) else 0) := by
    intro i a b
    by_cases hab : a = b
    · subst hab
      by_cases hia : i = a <;> simp [hia, hc2_diag]
    · simp only [fallingMoment, card_union_single_pair hab]
      by_cases hia : i = a
      · subst hia
        have hib : i ≠ b := hab
        simp only [true_or, ↓reduceIte, hib]
        dsimp only [m2, m3]; ring
      · by_cases hib : i = b
        · subst hib
          simp only [hia, or_true, ↓reduceIte]
          dsimp only [m2, m3]; ring
        · simp only [hia, hib, or_self, ↓reduceIte]
          dsimp only [m3]; ring
  have hsum_all :
      ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, c1 i * (c2 a b * fallingMoment n ({i} ∪ {a, b})) =
        2 * u1 * u2 * m3 + 2 * C12 * (m2 - m3) := by
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, c1 i * c2 a b * m3 = 2 * u1 * u2 * m3 := by
      have h2u2 : ∑ a : Fin n, ∑ b : Fin n, c2 a b = 2 * u2 := by dsimp only [u2, deg2]; ring
      calc ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n, c1 i * c2 a b * m3
          = ∑ i : Fin n, c1 i * (∑ a : Fin n, ∑ b : Fin n, c2 a b) * m3 := by
              apply Finset.sum_congr rfl; intro i _
              rw [Finset.mul_sum, Finset.sum_mul]
              apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum, Finset.sum_mul]
        _ = ∑ i : Fin n, c1 i * (2 * u2) * m3 := by simp_rw [h2u2]
        _ = (∑ i : Fin n, c1 i) * (2 * u2) * m3 := by rw [Finset.sum_mul, Finset.sum_mul]
        _ = 2 * u1 * u2 * m3 := by dsimp only [u1]; ring
    have h2 : ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        (if i = a then c1 i * c2 i b * (m2 - m3) else 0) = C12 * (m2 - m3) := by
      have hinner : ∀ i : Fin n,
          ∑ a : Fin n, ∑ b : Fin n, (if i = a then c1 i * c2 i b * (m2 - m3) else 0) =
            c1 i * deg2 i * (m2 - m3) := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, deg2, Finset.mul_sum, Finset.sum_mul]
        · intro a _ hai; simp [Ne.symm hai]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp_rw [hinner, ← Finset.sum_mul]; rfl
    have h3 : ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        (if i = b then c1 i * c2 a i * (m2 - m3) else 0) = C12 * (m2 - m3) := by
      have hinner : ∀ i : Fin n,
          ∑ a : Fin n, ∑ b : Fin n, (if i = b then c1 i * c2 a i * (m2 - m3) else 0) =
            c1 i * deg2 i * (m2 - m3) := by
        intro i
        have h1 : ∀ a : Fin n, ∑ b : Fin n, (if i = b then c1 i * c2 a i * (m2 - m3) else 0) =
            c1 i * c2 i a * (m2 - m3) := by
          intro a
          rw [Finset.sum_eq_single i]
          · simp [hc2_symm a i]
          · intro b _ hbi; simp [Ne.symm hbi]
          · intro h; exact absurd (Finset.mem_univ i) h
        simp_rw [h1, deg2, Finset.mul_sum, Finset.sum_mul]
      simp_rw [hinner, ← Finset.sum_mul]; rfl
    rw [h1, h2, h3]; ring
  calc ∑ i : Fin n, c1 i * ((1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
          c2 a b * fallingMoment n ({i} ∪ {a, b}))
      = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          c1 i * (c2 a b * fallingMoment n ({i} ∪ {a, b})) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _
          rw [← mul_assoc, mul_comm (c1 i), mul_assoc, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro a _; rw [Finset.mul_sum]
    _ = (1 / 2 : ℝ) * (2 * u1 * u2 * m3 + 2 * C12 * (m2 - m3)) := by rw [hsum_all]
    _ = C12 * m2 + (u1 * u2 - C12) * m3 := by ring

private lemma fallingMoment_B22 {n : ℕ} (c2 : Fin n → Fin n → ℝ)
    (hc2_symm : ∀ i j, c2 i j = c2 j i) (hc2_diag : ∀ i, c2 i i = 0) :
    (1 / 4 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      c2 a b * c2 c d * fallingMoment n ({a, b} ∪ {c, d}) =
    ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (c2 i j) ^ 2) * fallingVal n 2 +
    ((∑ i : Fin n, (∑ j : Fin n, c2 i j) ^ 2) -
      2 * ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (c2 i j) ^ 2)) * fallingVal n 3 +
    (((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, c2 i j) ^ 2 -
      (∑ i : Fin n, (∑ j : Fin n, c2 i j) ^ 2) +
      ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (c2 i j) ^ 2)) * fallingVal n 4 := by
  let deg2 : Fin n → ℝ := fun i => ∑ j : Fin n, c2 i j
  let u2 : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, deg2 i
  let D2 : ℝ := ∑ i : Fin n, (deg2 i) ^ 2
  let S2 : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (c2 i j) ^ 2
  let m2 := fallingVal n 2
  let m3 := fallingVal n 3
  let m4 := fallingVal n 4
  have hpt : ∀ a b c d : Fin n,
      c2 a b * c2 c d * fallingMoment n ({a, b} ∪ {c, d}) =
        c2 a b * c2 c d * m4 +
        (if a = c then c2 a b * c2 a d * (m3 - m4) else 0) +
        (if a = d then c2 a b * c2 c a * (m3 - m4) else 0) +
        (if b = c then c2 a b * c2 b d * (m3 - m4) else 0) +
        (if b = d then c2 a b * c2 c b * (m3 - m4) else 0) +
        (if a = c ∧ b = d then (c2 a b) ^ 2 * (m2 - 2 * m3 + m4) else 0) +
        (if a = d ∧ b = c then (c2 a b) ^ 2 * (m2 - 2 * m3 + m4) else 0) := by
    intro a b c d
    by_cases hab : a = b
    · subst hab; split_ifs <;> simp_all [hc2_diag]
    · by_cases hcd : c = d
      · subst hcd; split_ifs <;> simp_all [hc2_diag]
      · simp only [fallingMoment, card_union_pair_pair hab hcd]
        by_cases h1 : a = c ∧ b = d
        · rcases h1 with ⟨rfl, rfl⟩
          have hne1 : a ≠ b := hab
          have hne2 : b ≠ a := Ne.symm hab
          simp only [true_and, true_or, ↓reduceIte, hne1, hne2, false_and]
          dsimp only [m2, m3, m4]; ring
        · by_cases h2 : a = d ∧ b = c
          · rcases h2 with ⟨rfl, rfl⟩
            have hne1 : a ≠ b := hab
            have hne2 : b ≠ a := Ne.symm hab
            simp only [true_and, or_true, ↓reduceIte, hne1, hne2, false_and]
            rw [hc2_symm b a]
            dsimp only [m2, m3, m4]; ring
          · have hnot2 : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := not_or.mpr ⟨h1, h2⟩
            rw [if_neg hnot2, if_neg h1, if_neg h2]
            by_cases hac : a = c
            · subst hac
              have hbd : b ≠ d := fun h => h1 ⟨rfl, h⟩
              have had : a ≠ d := hcd
              have hba : b ≠ a := Ne.symm hab
              simp only [true_or, ↓reduceIte, had, hba, hbd]
              dsimp only [m3, m4]; ring
            · by_cases had : a = d
              · subst had
                have hbc : b ≠ c := fun h => h2 ⟨rfl, h⟩
                have hba : b ≠ a := Ne.symm hab
                simp only [hac, true_or, or_true, ↓reduceIte, hbc, hba]
                dsimp only [m3, m4]; ring
              · by_cases hbc : b = c
                · subst hbc
                  have hbd : b ≠ d := hcd
                  simp only [hac, had, true_or, or_true, ↓reduceIte, hbd]
                  dsimp only [m3, m4]; ring
                · by_cases hbd : b = d
                  · subst hbd
                    simp only [hac, had, hbc, or_true, ↓reduceIte]
                    dsimp only [m3, m4]; ring
                  · simp only [hac, had, hbc, hbd, or_self, ↓reduceIte]
                    dsimp only [m4]; ring
  simp_rw [hpt, Finset.sum_add_distrib]
  have hs_m4 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, c2 a b * c2 c d * m4 =
      4 * u2 ^ 2 * m4 := by
    have h2u2 : ∑ a : Fin n, ∑ b : Fin n, c2 a b = 2 * u2 := by dsimp only [u2, deg2]; ring
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, c2 a b * c2 c d * m4
        = (∑ a : Fin n, ∑ b : Fin n, c2 a b) * (∑ c : Fin n, ∑ d : Fin n, c2 c d) * m4 := by
            rw [Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro b _
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro c _
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = (2 * u2) * (2 * u2) * m4 := by rw [h2u2]
      _ = 4 * u2 ^ 2 * m4 := by ring
  have hs_ac : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if a = c then c2 a b * c2 a d * (m3 - m4) else 0) = D2 * (m3 - m4) := by
    have hinner : ∀ a : Fin n,
        ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, (if a = c then c2 a b * c2 a d * (m3 - m4) else 0) =
          (deg2 a) ^ 2 * (m3 - m4) := by
      intro a
      have hb : ∀ b : Fin n,
          ∑ c : Fin n, ∑ d : Fin n, (if a = c then c2 a b * c2 a d * (m3 - m4) else 0) =
            c2 a b * deg2 a * (m3 - m4) := by
        intro b
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, deg2, Finset.mul_sum, Finset.sum_mul]
        · intro c _ hca; simp [Ne.symm hca]
        · intro h; exact absurd (Finset.mem_univ a) h
      simp_rw [hb, ← Finset.sum_mul, sq]; rfl
    simp_rw [hinner, ← Finset.sum_mul]; rfl
  have hs_ad : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if a = d then c2 a b * c2 c a * (m3 - m4) else 0) = D2 * (m3 - m4) := by
    have hswap : ∀ a b : Fin n,
        ∑ c : Fin n, ∑ d : Fin n, (if a = d then c2 a b * c2 c a * (m3 - m4) else 0) =
          ∑ c : Fin n, ∑ d : Fin n, (if a = c then c2 a b * c2 a d * (m3 - m4) else 0) := by
      intro a b
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      apply Finset.sum_congr rfl; intro y _
      rw [hc2_symm y a]
    simp_rw [hswap]; exact hs_ac
  have hs_bc : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if b = c then c2 a b * c2 b d * (m3 - m4) else 0) = D2 * (m3 - m4) := by
    trans (∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if b = c then c2 b a * c2 b d * (m3 - m4) else 0))
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      rw [hc2_symm a b]
    · exact hs_ac
  have hs_bd : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if b = d then c2 a b * c2 c b * (m3 - m4) else 0) = D2 * (m3 - m4) := by
    trans (∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if b = d then c2 b a * c2 c b * (m3 - m4) else 0))
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro c _
      apply Finset.sum_congr rfl; intro d _
      rw [hc2_symm a b]
    · exact hs_ad
  have hs_p1 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if a = c ∧ b = d then (c2 a b) ^ 2 * (m2 - 2 * m3 + m4) else 0) =
      2 * S2 * (m2 - 2 * m3 + m4) := by
    have hinner : ∀ a b : Fin n,
        ∑ c : Fin n, ∑ d : Fin n, (if a = c ∧ b = d then (c2 a b) ^ 2 * (m2 - 2 * m3 + m4) else 0) =
          (c2 a b) ^ 2 * (m2 - 2 * m3 + m4) := by
      intro a b
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro d _ hdb; simp [Ne.symm hdb]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro c _ hca; apply Finset.sum_eq_zero; intro d _; simp [Ne.symm hca]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp_rw [hinner, ← Finset.sum_mul]
    dsimp only [S2]; ring
  have hs_p2 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (if a = d ∧ b = c then (c2 a b) ^ 2 * (m2 - 2 * m3 + m4) else 0) =
      2 * S2 * (m2 - 2 * m3 + m4) := by
    have hswap : ∀ a b : Fin n,
        ∑ c : Fin n, ∑ d : Fin n, (if a = d ∧ b = c then (c2 a b) ^ 2 * (m2 - 2 * m3 + m4) else 0) =
          ∑ c : Fin n, ∑ d : Fin n, (if a = c ∧ b = d then (c2 a b) ^ 2 * (m2 - 2 * m3 + m4) else 0) := by
      intro a b; rw [Finset.sum_comm]
    simp_rw [hswap]; exact hs_p1
  rw [hs_m4, hs_ac, hs_ad, hs_bc, hs_bd, hs_p1, hs_p2]
  dsimp only [u2, D2, S2, deg2, m2, m3, m4]
  ring

private lemma fallingMoment_lhs_expand {n : ℕ} (p : Finset (Fin n) → ℝ) (hp : hasDegLe 2 p) :
    let c0 := p ∅
    let c1 : Fin n → ℝ := fun i => p {i}
    let c2 : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else p {i, j}
    let u1 := ∑ i : Fin n, c1 i
    let S1 := ∑ i : Fin n, (c1 i) ^ 2
    let deg2 : Fin n → ℝ := fun i => ∑ j : Fin n, c2 i j
    let u2 := (1 / 2 : ℝ) * ∑ i : Fin n, deg2 i
    let C12 := ∑ i : Fin n, c1 i * deg2 i
    let D2 := ∑ i : Fin n, (deg2 i) ^ 2
    let S2 := (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (c2 i j) ^ 2
    dotPoly (fallingMoment n) (mulPoly p p) =
      c0 ^ 2 * fallingVal n 0 + 2 * c0 * u1 * fallingVal n 1 + 2 * c0 * u2 * fallingVal n 2 +
      S1 * fallingVal n 1 + (u1 ^ 2 - S1) * fallingVal n 2 +
      2 * C12 * fallingVal n 2 + 2 * (u1 * u2 - C12) * fallingVal n 3 +
      S2 * fallingVal n 2 + (D2 - 2 * S2) * fallingVal n 3 + (u2 ^ 2 - D2 + S2) * fallingVal n 4 := by
  intro c0 c1 c2 u1 S1 deg2 u2 C12 D2 S2
  have hc2_symm : ∀ i j : Fin n, c2 i j = c2 j i := by
    intro i j; dsimp only [c2]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]; congr 1; ext x; simp [or_comm]
  have hc2_diag : ∀ i : Fin n, c2 i i = 0 := fun i => by simp [c2]
  have hB11 := fallingMoment_B11 c1
  have hB12 := fallingMoment_B12 c1 c2 hc2_symm hc2_diag
  have hB22 := fallingMoment_B22 c2 hc2_symm hc2_diag
  rw [dotPoly_mulPoly]
  have houter : ∀ A : Finset (Fin n),
      ∑ B : Finset (Fin n), p A * p B * fallingMoment n (A ∪ B) =
        p A * ∑ B : Finset (Fin n), p B * fallingMoment n (A ∪ B) := by
    intro A; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro B _; ring
  simp_rw [houter]
  rw [sum_deg2_split p hp (fun A => ∑ B : Finset (Fin n), p B * fallingMoment n (A ∪ B))]
  have hA0 : ∑ B : Finset (Fin n), p B * fallingMoment n (∅ ∪ B) =
      c0 * fallingVal n 0 + u1 * fallingVal n 1 + u2 * fallingVal n 2 := by
    rw [sum_deg2_split p hp (fun B => fallingMoment n (∅ ∪ B))]
    simp only [Finset.empty_union, fallingMoment, Finset.card_empty, Finset.card_singleton]
    have h1 : ∑ i : Fin n, c1 i * fallingVal n 1 = u1 * fallingVal n 1 := by
      rw [← Finset.sum_mul]
    have h2 : (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, c2 i j * fallingVal n ({i, j} : Finset (Fin n)).card =
        u2 * fallingVal n 2 := by
      have hpt : ∀ i j : Fin n,
          c2 i j * fallingVal n ({i, j} : Finset (Fin n)).card = c2 i j * fallingVal n 2 := by
        intro i j
        by_cases hij : i = j
        · subst hij; simp [hc2_diag]
        · simp [Finset.card_pair hij]
      simp_rw [hpt, ← Finset.sum_mul]
      dsimp only [u2, deg2]; ring
    rw [h1, h2]
  have hA1 : ∑ i : Fin n, c1 i * ∑ B : Finset (Fin n), p B * fallingMoment n ({i} ∪ B) =
      c0 * u1 * fallingVal n 1 + (S1 * fallingVal n 1 + (u1 ^ 2 - S1) * fallingVal n 2) +
      (C12 * fallingVal n 2 + (u1 * u2 - C12) * fallingVal n 3) := by
    have hsplit1 : ∀ i : Fin n,
        ∑ B : Finset (Fin n), p B * fallingMoment n ({i} ∪ B) =
          c0 * fallingVal n 1 + (∑ j : Fin n, c1 j * fallingMoment n ({i} ∪ {j})) +
            (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, c2 a b * fallingMoment n ({i} ∪ {a, b}) := by
      intro i
      rw [sum_deg2_split p hp (fun B => fallingMoment n ({i} ∪ B))]
      simp only [Finset.union_empty, fallingMoment, Finset.card_singleton]; rfl
    simp_rw [hsplit1, mul_add, Finset.sum_add_distrib]
    have h0 : ∑ i : Fin n, c1 i * (c0 * fallingVal n 1) = c0 * u1 * fallingVal n 1 := by
      rw [← Finset.sum_mul]; dsimp only [u1]; ring
    rw [h0, hB11, hB12]
  have hA2 : (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, c2 a b *
        ∑ B : Finset (Fin n), p B * fallingMoment n ({a, b} ∪ B) =
      c0 * u2 * fallingVal n 2 + (C12 * fallingVal n 2 + (u1 * u2 - C12) * fallingVal n 3) +
        (S2 * fallingVal n 2 + (D2 - 2 * S2) * fallingVal n 3 + (u2 ^ 2 - D2 + S2) * fallingVal n 4) := by
    have hsplit2 : ∀ a b : Fin n,
        c2 a b * ∑ B : Finset (Fin n), p B * fallingMoment n ({a, b} ∪ B) =
          c2 a b * (c0 * fallingVal n 2) +
          c2 a b * (∑ i : Fin n, c1 i * fallingMoment n ({i} ∪ {a, b})) +
          c2 a b * ((1 / 2 : ℝ) * ∑ c : Fin n, ∑ d : Fin n, c2 c d * fallingMoment n ({a, b} ∪ {c, d})) := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp [hc2_diag]
      · rw [sum_deg2_split p hp (fun B => fallingMoment n ({a, b} ∪ B))]
        simp only [Finset.union_empty, fallingMoment, Finset.card_pair hab]
        have hcomm : ∀ i : Fin n, ({a, b} : Finset (Fin n)) ∪ {i} = {i} ∪ {a, b} :=
          fun i => Finset.union_comm _ _
        simp_rw [hcomm]
        dsimp only [c0, c1, c2]; ring
    simp_rw [hsplit2, Finset.sum_add_distrib, mul_add]
    have h0 : (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, c2 a b * (c0 * fallingVal n 2) =
        c0 * u2 * fallingVal n 2 := by
      simp_rw [← Finset.sum_mul]; dsimp only [u2, deg2]; ring
    have h1 : (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
          c2 a b * ∑ i : Fin n, c1 i * fallingMoment n ({i} ∪ {a, b}) =
        C12 * fallingVal n 2 + (u1 * u2 - C12) * fallingVal n 3 := by
      rw [← hB12]
      have heq : ∑ a : Fin n, ∑ b : Fin n, c2 a b * ∑ i : Fin n, c1 i * fallingMoment n ({i} ∪ {a, b}) =
          ∑ i : Fin n, c1 i * ∑ a : Fin n, ∑ b : Fin n, c2 a b * fallingMoment n ({i} ∪ {a, b}) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        trans (∑ b : Fin n, ∑ i : Fin n, ∑ a : Fin n, c2 a b * (c1 i * fallingMoment n ({i} ∪ {a, b})))
        · apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _; ring
      rw [heq, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have h2 : (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n,
          c2 a b * ((1 / 2 : ℝ) * ∑ c : Fin n, ∑ d : Fin n, c2 c d * fallingMoment n ({a, b} ∪ {c, d})) =
        S2 * fallingVal n 2 + (D2 - 2 * S2) * fallingVal n 3 + (u2 ^ 2 - D2 + S2) * fallingVal n 4 := by
      rw [← hB22]
      have : ∑ a : Fin n, ∑ b : Fin n, c2 a b * ((1 / 2 : ℝ) *
            ∑ c : Fin n, ∑ d : Fin n, c2 c d * fallingMoment n ({a, b} ∪ {c, d})) =
          (1 / 2 : ℝ) * ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            c2 a b * c2 c d * fallingMoment n ({a, b} ∪ {c, d}) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [← mul_assoc, mul_comm (c2 a b), mul_assoc, Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
      rw [this]; ring
    rw [h0, h1, h2]
  rw [hA0, hA1, hA2]; ring

private lemma fallingMoment_w_sq {n : ℕ} (hn : 4 ≤ n) (c2 : Fin n → Fin n → ℝ)
    (hc2_symm : ∀ i j, c2 i j = c2 j i) (hc2_diag : ∀ i, c2 i i = 0) :
    let deg2 : Fin n → ℝ := fun i => ∑ j : Fin n, c2 i j
    let u2 := (1 / 2 : ℝ) * ∑ i : Fin n, deg2 i
    let D2 := ∑ i : Fin n, (deg2 i) ^ 2
    let S2 := (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (c2 i j) ^ 2
    let v2 : Fin n → ℝ := fun i => deg2 i - 2 * u2 / (n : ℝ)
    let w : Fin n → Fin n → ℝ := fun i j =>
      if i = j then 0 else c2 i j - (v2 i + v2 j) / ((n : ℝ) - 2) - 2 * u2 / ((n : ℝ) * ((n : ℝ) - 1))
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (w i j) ^ 2 =
      S2 - (D2 - 4 * u2 ^ 2 / (n : ℝ)) / ((n : ℝ) - 2) - 2 * u2 ^ 2 / ((n : ℝ) * ((n : ℝ) - 1)) := by
  intro deg2 u2 D2 S2 v2 w
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hv2_sum : ∑ i : Fin n, v2 i = 0 := by
    dsimp only [v2]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]; field_simp; dsimp only [u2]; ring
  have hsum_v2_sq : ∑ i : Fin n, (v2 i) ^ 2 = D2 - 4 * u2 ^ 2 / (n : ℝ) := by
    have h : ∀ i : Fin n, (v2 i) ^ 2 = (deg2 i) ^ 2 - 2 * (2 * u2 / (n : ℝ)) * deg2 i + (2 * u2 / (n : ℝ)) ^ 2 :=
      fun i => by dsimp only [v2]; ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2u2 : ∑ i : Fin n, deg2 i = 2 * u2 := by dsimp only [u2]; ring
    rw [h2u2]; dsimp only [D2]; field_simp; ring
  let A : Fin n → Fin n → ℝ := fun i j => (v2 i + v2 j) / ((n : ℝ) - 2)
  let B : ℝ := 2 * u2 / ((n : ℝ) * ((n : ℝ) - 1))
  have hpt : ∀ i j : Fin n, (w i j) ^ 2 =
      (c2 i j) ^ 2 - 2 * c2 i j * A i j - 2 * c2 i j * B +
      (if i = j then 0 else (A i j) ^ 2 + 2 * A i j * B + B ^ 2) := by
    intro i j
    dsimp only [w, A, B]
    by_cases hij : i = j
    · subst hij; simp [hc2_diag]
    · simp only [hij, ↓reduceIte]; ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (c2 i j) ^ 2 = 2 * S2 := by dsimp only [S2]; ring
  have h2 : ∑ i : Fin n, ∑ j : Fin n, 2 * c2 i j * A i j =
      (4 / ((n : ℝ) - 2)) * (D2 - 4 * u2 ^ 2 / (n : ℝ)) := by
    have hsp : ∀ i j : Fin n, 2 * c2 i j * A i j =
        (2 / ((n : ℝ) - 2)) * (c2 i j * v2 i) + (2 / ((n : ℝ) - 2)) * (c2 i j * v2 j) :=
      fun i j => by dsimp only [A]; ring
    simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsym : ∑ i : Fin n, ∑ j : Fin n, c2 i j * v2 j = ∑ i : Fin n, ∑ j : Fin n, c2 i j * v2 i := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      rw [hc2_symm j i]
    rw [hsym]
    have hval : ∑ i : Fin n, ∑ j : Fin n, c2 i j * v2 i = D2 - 4 * u2 ^ 2 / (n : ℝ) := by
      have : ∀ i : Fin n, ∑ j : Fin n, c2 i j * v2 i = deg2 i * v2 i :=
        fun i => by rw [← Finset.sum_mul]
      simp_rw [this]
      have hdiff : ∑ i : Fin n, deg2 i * v2 i = ∑ i : Fin n, (v2 i) ^ 2 := by
        have : ∀ i : Fin n, deg2 i * v2 i = (v2 i) ^ 2 + (2 * u2 / (n : ℝ)) * v2 i :=
          fun i => by dsimp only [v2]; ring
        simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hv2_sum, mul_zero, add_zero]
      rw [hdiff, hsum_v2_sq]
    rw [hval]; ring
  have h3 : ∑ i : Fin n, ∑ j : Fin n, 2 * c2 i j * B = 4 * u2 * B := by
    have h2u2 : ∑ i : Fin n, ∑ j : Fin n, c2 i j = 2 * u2 := by dsimp only [u2, deg2]; ring
    have : ∑ i : Fin n, ∑ j : Fin n, 2 * c2 i j * B = 2 * (∑ i : Fin n, ∑ j : Fin n, c2 i j) * B := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [this, h2u2]; ring
  have h4 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (0 : ℝ) else (A i j) ^ 2 + 2 * A i j * B + B ^ 2) =
      (2 / ((n : ℝ) - 2)) * (D2 - 4 * u2 ^ 2 / (n : ℝ)) + (n : ℝ) * ((n : ℝ) - 1) * B ^ 2 := by
    have hsplit : ∀ i j : Fin n,
        (if i = j then (0 : ℝ) else (A i j) ^ 2 + 2 * A i j * B + B ^ 2) =
          ((A i j) ^ 2 - (if i = j then (A i i) ^ 2 else 0)) +
          (2 * A i j * B - (if i = j then 2 * A i i * B else 0)) +
          (B ^ 2 - (if i = j then B ^ 2 else 0)) := by
      intro i j; split_ifs with h <;> (try subst h) <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hA_all : ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2 =
        (2 * (n : ℝ) / ((n : ℝ) - 2) ^ 2) * (D2 - 4 * u2 ^ 2 / (n : ℝ)) := by
      have hsp : ∀ i j : Fin n, (A i j) ^ 2 =
          (1 / ((n : ℝ) - 2) ^ 2) * ((v2 i) ^ 2 + 2 * v2 i * v2 j + (v2 j) ^ 2) := by
        intro i j; dsimp only [A]; field_simp; ring
      simp_rw [hsp, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hcross : ∑ i : Fin n, ∑ j : Fin n, 2 * v2 i * v2 j = 0 := by
        calc ∑ i : Fin n, ∑ j : Fin n, 2 * v2 i * v2 j
            = ∑ i : Fin n, (2 * v2 i) * ∑ j : Fin n, v2 j := by
                apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
          _ = 0 := by simp [hv2_sum]
      have hleft : ∑ i : Fin n, ∑ j : Fin n, (v2 i) ^ 2 = (n : ℝ) * (D2 - 4 * u2 ^ 2 / (n : ℝ)) := by
        simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_v2_sq]
      have hright : ∑ i : Fin n, ∑ j : Fin n, (v2 j) ^ 2 = (n : ℝ) * (D2 - 4 * u2 ^ 2 / (n : ℝ)) := by
        simp_rw [hsum_v2_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hleft, hcross, hright]; ring
    have hA_diag : ∑ i : Fin n, ∑ j : Fin n, (if i = j then (A i i) ^ 2 else 0) =
        (4 / ((n : ℝ) - 2) ^ 2) * (D2 - 4 * u2 ^ 2 / (n : ℝ)) := by
      have hinner : ∀ i : Fin n, ∑ j : Fin n, (if i = j then (A i i) ^ 2 else 0) =
          (4 / ((n : ℝ) - 2) ^ 2) * (v2 i) ^ 2 := by
        intro i; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, A]; field_simp; ring
      simp_rw [hinner, ← Finset.mul_sum, hsum_v2_sq]
    have hAB_all : ∑ i : Fin n, ∑ j : Fin n, 2 * A i j * B = 0 := by
      have hsp : ∀ i j : Fin n, 2 * A i j * B =
          (2 * B / ((n : ℝ) - 2)) * v2 i + (2 * B / ((n : ℝ) - 2)) * v2 j :=
        fun i j => by dsimp only [A]; ring
      simp_rw [hsp, Finset.sum_add_distrib]
      have h1 : ∑ i : Fin n, ∑ j : Fin n, (2 * B / ((n : ℝ) - 2)) * v2 i = 0 := by
        calc ∑ i : Fin n, ∑ j : Fin n, (2 * B / ((n : ℝ) - 2)) * v2 i
            = (n : ℝ) * (2 * B / ((n : ℝ) - 2)) * ∑ i : Fin n, v2 i := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl; intro i _
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ = 0 := by rw [hv2_sum, mul_zero]
      have h2 : ∑ i : Fin n, ∑ j : Fin n, (2 * B / ((n : ℝ) - 2)) * v2 j = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [← Finset.mul_sum, hv2_sum, mul_zero]
      rw [h1, h2, add_zero]
    have hAB_diag : ∑ i : Fin n, ∑ j : Fin n, (if i = j then 2 * A i i * B else 0) = 0 := by
      have hinner : ∀ i : Fin n, ∑ j : Fin n, (if i = j then 2 * A i i * B else 0) =
          (4 * B / ((n : ℝ) - 2)) * v2 i := by
        intro i; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, A]; ring
      simp_rw [hinner, ← Finset.mul_sum, hv2_sum, mul_zero]
    have hB_all : ∑ i : Fin n, ∑ j : Fin n, B ^ 2 = (n : ℝ) * (n : ℝ) * B ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hB_diag : ∑ i : Fin n, ∑ j : Fin n, (if i = j then B ^ 2 else 0) = (n : ℝ) * B ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hA_all, hA_diag, hAB_all, hAB_diag, hB_all, hB_diag]
    field_simp; ring
  rw [h1, h2, h3, h4]
  dsimp only [B]
  field_simp; ring

/-- Pure real-algebraic 7-invariant identity (`n ≥ 4`), factored into 7 tiny 1-variable identities
for tiny kernel proof terms and sub-second `leanchecker` validation. -/
private lemma fallingMoment_seven_invariant_alg {n c0 u1 S1 u2 C12 D2 S2 : ℝ} (hn : 4 ≤ n) :
    c0 ^ 2 * 1 + 2 * c0 * u1 * (3 / (2 * n)) + 2 * c0 * u2 * (3 / (4 * n * (n - 1))) +
      S1 * (3 / (2 * n)) + (u1 ^ 2 - S1) * (3 / (4 * n * (n - 1))) +
      2 * C12 * (3 / (4 * n * (n - 1))) + 2 * (u1 * u2 - C12) * (-3 / (8 * n * (n - 1) * (n - 2))) +
      S2 * (3 / (4 * n * (n - 1))) + (D2 - 2 * S2) * (-3 / (8 * n * (n - 1) * (n - 2))) +
      (u2 ^ 2 - D2 + S2) * (9 / (16 * n * (n - 1) * (n - 2) * (n - 3))) =
    (c0 + (3 / (2 * n)) * u1 + (3 / (4 * n * (n - 1))) * u2) ^ 2 +
    (3 * (2 * n - 3) / (4 * n * (n - 1))) *
      ((S1 - u1 ^ 2 / n) + (C12 - 2 * u1 * u2 / n) / (n - 2) +
        (D2 - 4 * u2 ^ 2 / n) / (4 * (n - 2) ^ 2)) +
    (3 * (2 * n - 5) * (2 * n - 3) / (16 * n * (n - 1) * (n - 2) * (n - 3))) *
      (S2 - (D2 - 4 * u2 ^ 2 / n) / (n - 2) - 2 * u2 ^ 2 / (n * (n - 1))) := by
  have hn0 : n ≠ 0 := by linarith
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn2 : n - 2 ≠ 0 := by linarith
  have hn3 : n - 3 ≠ 0 := by linarith
  have hS1 : (3 / (2 * n)) - (3 / (4 * n * (n - 1))) = 3 * (2 * n - 3) / (4 * n * (n - 1)) := by
    field_simp; ring
  have hC12 : 2 * (3 / (4 * n * (n - 1))) - 2 * (-3 / (8 * n * (n - 1) * (n - 2))) =
      (3 * (2 * n - 3) / (4 * n * (n - 1))) / (n - 2) := by
    field_simp; ring
  have hS2 : (3 / (4 * n * (n - 1))) - 2 * (-3 / (8 * n * (n - 1) * (n - 2))) +
      (9 / (16 * n * (n - 1) * (n - 2) * (n - 3))) =
      3 * (2 * n - 5) * (2 * n - 3) / (16 * n * (n - 1) * (n - 2) * (n - 3)) := by
    field_simp; ring
  have hD2 : (-3 / (8 * n * (n - 1) * (n - 2))) - (9 / (16 * n * (n - 1) * (n - 2) * (n - 3))) =
      (3 * (2 * n - 3) / (4 * n * (n - 1))) / (4 * (n - 2) ^ 2) -
      (3 * (2 * n - 5) * (2 * n - 3) / (16 * n * (n - 1) * (n - 2) * (n - 3))) / (n - 2) := by
    field_simp; ring
  have hu1 : (3 / (4 * n * (n - 1))) =
      (3 / (2 * n)) ^ 2 - (3 * (2 * n - 3) / (4 * n * (n - 1))) / n := by
    field_simp; ring
  have hu12 : 2 * (-3 / (8 * n * (n - 1) * (n - 2))) =
      2 * (3 / (2 * n)) * (3 / (4 * n * (n - 1))) -
      (3 * (2 * n - 3) / (4 * n * (n - 1))) * (2 / n / (n - 2)) := by
    field_simp; ring
  have hu2 : (9 / (16 * n * (n - 1) * (n - 2) * (n - 3))) =
      (3 / (4 * n * (n - 1))) ^ 2 -
      (3 * (2 * n - 3) / (4 * n * (n - 1))) * (4 / n / (4 * (n - 2) ^ 2)) +
      (3 * (2 * n - 5) * (2 * n - 3) / (16 * n * (n - 1) * (n - 2) * (n - 3))) *
        (4 / n / (n - 2) - 2 / (n * (n - 1))) := by
    field_simp; ring
  have hL :
      c0 ^ 2 * 1 + 2 * c0 * u1 * (3 / (2 * n)) + 2 * c0 * u2 * (3 / (4 * n * (n - 1))) +
        S1 * (3 / (2 * n)) + (u1 ^ 2 - S1) * (3 / (4 * n * (n - 1))) +
        2 * C12 * (3 / (4 * n * (n - 1))) + 2 * (u1 * u2 - C12) * (-3 / (8 * n * (n - 1) * (n - 2))) +
        S2 * (3 / (4 * n * (n - 1))) + (D2 - 2 * S2) * (-3 / (8 * n * (n - 1) * (n - 2))) +
        (u2 ^ 2 - D2 + S2) * (9 / (16 * n * (n - 1) * (n - 2) * (n - 3))) =
      c0 ^ 2 + 2 * c0 * u1 * (3 / (2 * n)) + 2 * c0 * u2 * (3 / (4 * n * (n - 1))) +
        S1 * ((3 / (2 * n)) - (3 / (4 * n * (n - 1)))) +
        C12 * (2 * (3 / (4 * n * (n - 1))) - 2 * (-3 / (8 * n * (n - 1) * (n - 2)))) +
        S2 * ((3 / (4 * n * (n - 1))) - 2 * (-3 / (8 * n * (n - 1) * (n - 2))) +
          (9 / (16 * n * (n - 1) * (n - 2) * (n - 3)))) +
        D2 * ((-3 / (8 * n * (n - 1) * (n - 2))) - (9 / (16 * n * (n - 1) * (n - 2) * (n - 3)))) +
        u1 ^ 2 * (3 / (4 * n * (n - 1))) +
        u1 * u2 * (2 * (-3 / (8 * n * (n - 1) * (n - 2)))) +
        u2 ^ 2 * (9 / (16 * n * (n - 1) * (n - 2) * (n - 3))) := by ring
  rw [hL, hS1, hC12, hS2, hD2,
      congrArg (u1 ^ 2 * ·) hu1,
      congrArg (u1 * u2 * ·) hu12,
      congrArg (u2 ^ 2 * ·) hu2]
  ring

/-- **7-Invariant Exact Sum-of-Squares Congruence Identity for `M_2(fallingMoment n)` (`n ≥ 4`):**
For EVERY (not necessarily symmetric) degree-2 polynomial `p : Finset (Fin n) → ℝ`,
`dotPoly (fallingMoment n) (mulPoly p p) ≥ 0`. -/
lemma fallingMoment_M2_nonneg {n : ℕ} (hn : 4 ≤ n)
    (p : Finset (Fin n) → ℝ) (hp : hasDegLe 2 p) :
    0 ≤ dotPoly (fallingMoment n) (mulPoly p p) := by
  have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have hn3 : (0 : ℝ) < (n : ℝ) - 3 := by linarith
  let c0 : ℝ := p ∅
  let c1 : Fin n → ℝ := fun i => p {i}
  let c2 : Fin n → Fin n → ℝ := fun i j => if i = j then 0 else p {i, j}
  have hc2_symm : ∀ i j : Fin n, c2 i j = c2 j i := by
    intro i j; dsimp only [c2]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]; congr 1; ext x; simp [or_comm]
  have hc2_diag : ∀ i : Fin n, c2 i i = 0 := fun i => by simp [c2]
  let u1 : ℝ := ∑ i : Fin n, c1 i
  let S1 : ℝ := ∑ i : Fin n, (c1 i) ^ 2
  let deg2 : Fin n → ℝ := fun i => ∑ j : Fin n, c2 i j
  let u2 : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, deg2 i
  let C12 : ℝ := ∑ i : Fin n, c1 i * deg2 i
  let D2 : ℝ := ∑ i : Fin n, (deg2 i) ^ 2
  let S2 : ℝ := (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (c2 i j) ^ 2
  let v1 : Fin n → ℝ := fun i => c1 i - u1 / (n : ℝ)
  let v2 : Fin n → ℝ := fun i => deg2 i - 2 * u2 / (n : ℝ)
  let w : Fin n → Fin n → ℝ := fun i j =>
    if i = j then 0 else c2 i j - (v2 i + v2 j) / ((n : ℝ) - 2) - 2 * u2 / ((n : ℝ) * ((n : ℝ) - 1))
  have hsum_v1_sq : ∑ i : Fin n, (v1 i) ^ 2 = S1 - u1 ^ 2 / (n : ℝ) := by
    have h : ∀ i : Fin n, (v1 i) ^ 2 = (c1 i) ^ 2 - 2 * (u1 / (n : ℝ)) * c1 i + (u1 / (n : ℝ)) ^ 2 :=
      fun i => by dsimp only [v1]; ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    dsimp only [S1, u1]; field_simp; ring
  have hsum_v1_v2 : ∑ i : Fin n, v1 i * v2 i = C12 - 2 * u1 * u2 / (n : ℝ) := by
    have h : ∀ i : Fin n, v1 i * v2 i = c1 i * deg2 i - (2 * u2 / (n : ℝ)) * c1 i -
        (u1 / (n : ℝ)) * deg2 i + (u1 / (n : ℝ)) * (2 * u2 / (n : ℝ)) :=
      fun i => by dsimp only [v1, v2]; ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2u2 : ∑ i : Fin n, deg2 i = 2 * u2 := by dsimp only [u2]; ring
    rw [h2u2]; dsimp only [C12, u1]; field_simp; ring
  have hsum_v2_sq : ∑ i : Fin n, (v2 i) ^ 2 = D2 - 4 * u2 ^ 2 / (n : ℝ) := by
    have h : ∀ i : Fin n, (v2 i) ^ 2 = (deg2 i) ^ 2 - 2 * (2 * u2 / (n : ℝ)) * deg2 i + (2 * u2 / (n : ℝ)) ^ 2 :=
      fun i => by dsimp only [v2]; ring
    simp_rw [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2u2 : ∑ i : Fin n, deg2 i = 2 * u2 := by dsimp only [u2]; ring
    rw [h2u2]; dsimp only [D2]; field_simp; ring
  have ht1_expand : ∑ i : Fin n, (v1 i + v2 i / (2 * ((n : ℝ) - 2))) ^ 2 =
      (S1 - u1 ^ 2 / (n : ℝ)) + (C12 - 2 * u1 * u2 / (n : ℝ)) / ((n : ℝ) - 2) +
        (D2 - 4 * u2 ^ 2 / (n : ℝ)) / (4 * ((n : ℝ) - 2) ^ 2) := by
    have hsp : ∀ i : Fin n, (v1 i + v2 i / (2 * ((n : ℝ) - 2))) ^ 2 =
        (v1 i) ^ 2 + (1 / ((n : ℝ) - 2)) * (v1 i * v2 i) +
          (1 / (4 * ((n : ℝ) - 2) ^ 2)) * (v2 i) ^ 2 := by
      intro i; field_simp; ring
    simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_v1_sq, hsum_v1_v2, hsum_v2_sq]
    field_simp
  have hLHS := fallingMoment_lhs_expand p hp
  have hW := fallingMoment_w_sq hn c2 hc2_symm hc2_diag
  have hAlg := fallingMoment_seven_invariant_alg (c0 := c0) (u1 := u1) (S1 := S1)
    (u2 := u2) (C12 := C12) (D2 := D2) (S2 := S2) hn_r
  have hident : dotPoly (fallingMoment n) (mulPoly p p) =
      (c0 + (3 / (2 * (n : ℝ))) * u1 + (3 / (4 * (n : ℝ) * ((n : ℝ) - 1))) * u2) ^ 2 +
      (3 * (2 * (n : ℝ) - 3) / (4 * (n : ℝ) * ((n : ℝ) - 1))) *
        ∑ i : Fin n, (v1 i + v2 i / (2 * ((n : ℝ) - 2))) ^ 2 +
      (3 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) /
        (16 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) *
        ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (w i j) ^ 2) := by
    rw [hLHS, ht1_expand, hW]
    simpa only [fallingVal] using hAlg
  rw [hident]
  have h0_nn : 0 ≤ (c0 + (3 / (2 * (n : ℝ))) * u1 + (3 / (4 * (n : ℝ) * ((n : ℝ) - 1))) * u2) ^ 2 :=
    sq_nonneg _
  have h1_nn : 0 ≤ (3 * (2 * (n : ℝ) - 3) / (4 * (n : ℝ) * ((n : ℝ) - 1))) *
      ∑ i : Fin n, (v1 i + v2 i / (2 * ((n : ℝ) - 2))) ^ 2 :=
    mul_nonneg (div_nonneg (by linarith) (by positivity)) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h2_nn : 0 ≤ (3 * (2 * (n : ℝ) - 5) * (2 * (n : ℝ) - 3) /
        (16 * (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3))) *
        ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (w i j) ^ 2) :=
    mul_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by positivity))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _))
  linarith

/-- Localizing PSDness `L_1((2 - e_1) * fallingMoment n) ≥ 0` follows immediately from
`L_1 = (1/2) M_1` and `fallingMoment_M2_nonneg`! -/
lemma fallingMoment_validLas2 {n : ℕ} (hn : 4 ≤ n) :
    ValidLasMoment n 2 (fallingMoment n) := by
  refine ⟨fun p hp => fallingMoment_M2_nonneg hn p hp, fun q hq => ?_⟩
  have hloc : dotPoly (fallingMoment n) (mulPoly (budgetSlack n) (mulPoly q q)) =
      (1 / 2 : ℝ) * dotPoly (fallingMoment n) (mulPoly q q) := by
    have hdeg_qq : hasDegLe 2 (mulPoly q q) := by
      intro U hU
      unfold mulPoly
      apply Finset.sum_eq_zero; intro A _
      apply Finset.sum_eq_zero; intro B _
      split_ifs with hAB
      · by_cases hA : 1 < A.card
        · rw [hq A hA, zero_mul]
        · by_cases hB : 1 < B.card
          · rw [hq B hB, mul_zero]
          · exfalso
            have hle : (A ∪ B).card ≤ A.card + B.card := Finset.card_union_le A B
            rw [hAB] at hle; omega
      · rfl
    unfold budgetSlack
    rw [mulPoly_sub_left, mulPoly_smul_left, mulPoly_elemSym_zero_left,
        dotPoly_sub_right, dotPoly_smul_right]
    have hterm1 : dotPoly (fallingMoment n) (mulPoly (elemSym n 1) (mulPoly q q)) =
        ∑ B : Finset (Fin n), mulPoly q q B *
          ∑ i : Fin n, fallingMoment n ({i} ∪ B) := by
      rw [dotPoly_mulPoly, elemSym_one_eq_sum_singleVar, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro B _
      simp_rw [Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
      · simp [singleVar]
      · intro A _ hA; simp [singleVar, hA]
      · intro h; exact absurd (Finset.mem_univ {i}) h
    rw [hterm1]
    unfold dotPoly
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro B _
    by_cases hB : B.card ≤ 2
    · have hsplit_i : ∑ i : Fin n, fallingMoment n ({i} ∪ B) =
          (B.card : ℝ) * fallingVal n B.card + ((n : ℝ) - (B.card : ℝ)) * fallingVal n (B.card + 1) := by
        have huniv : (Finset.univ : Finset (Fin n)) = B ∪ Bᶜ := by simp
        rw [huniv, Finset.sum_union disjoint_compl_right]
        have h1 : ∑ i ∈ B, fallingMoment n ({i} ∪ B) = (B.card : ℝ) * fallingVal n B.card := by
          have : ∀ i ∈ B, fallingMoment n ({i} ∪ B) = fallingVal n B.card := by
            intro i hi
            have : ({i} : Finset (Fin n)) ∪ B = B :=
              Finset.union_eq_right.mpr (Finset.singleton_subset_iff.mpr hi)
            simp [fallingMoment, this]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ i ∈ Bᶜ, fallingMoment n ({i} ∪ B) =
            ((n : ℝ) - (B.card : ℝ)) * fallingVal n (B.card + 1) := by
          have : ∀ i ∈ Bᶜ, fallingMoment n ({i} ∪ B) = fallingVal n (B.card + 1) := by
            intro i hi
            have hi' : i ∉ B := Finset.mem_compl.mp hi
            rw [fallingMoment, Finset.singleton_union, Finset.card_insert_of_notMem hi']
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul,
              Finset.card_compl, Fintype.card_fin]
          have hBle : B.card ≤ n := by simpa using Finset.card_le_univ B
          rw [Nat.cast_sub hBle]
        rw [h1, h2]
      rw [hsplit_i]
      have hlocB := fallingVal_localizing hn hB
      simp only [fallingMoment]
      have hmulB : mulPoly q q B * (((2 : ℝ) - (B.card : ℝ)) * fallingVal n B.card -
            ((n : ℝ) - (B.card : ℝ)) * fallingVal n (B.card + 1)) =
          mulPoly q q B * ((1 / 2 : ℝ) * fallingVal n B.card) := congrArg (mulPoly q q B * ·) hlocB
      linarith
    · rw [hdeg_qq B (by omega)]; ring
  rw [hloc]
  exact mul_nonneg (by norm_num) (fallingMoment_M2_nonneg hn q (hasDegLe_mono (by omega) hq))

/-- **Exact Dual Lower Bound for `Las_2` on Quadratic Decision Rules (`n ≥ 4`):**
Every `η ∈ lasLevelsN2 n 2 2` satisfies `10 / 9 ≤ η`. -/
lemma ten_ninths_le_lasLevels2 {n : ℕ} (hn : 4 ≤ n) {η : ℝ} (hη : η ∈ lasLevelsN2 n 2 2) :
    (10 / 9 : ℝ) ≤ η := by
  rcases hη with ⟨y, hy_deg, hR1, hR2, hR4⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let μ₁ : Finset (Fin n) → ℝ := (8 / 9 : ℝ) • fallingMoment n
  let μ₂ : Finset (Fin n) → ℝ := (1 / 9 : ℝ) • deltaMoment (0 : Fin n → ℝ)
  let μ₄ : Fin n → Finset (Fin n) → ℝ := fun i =>
    (2 / 3 : ℝ) • deltaMoment (Pi.single i (1 : ℝ)) +
    (1 / (3 * ((n : ℝ) - 1))) • ∑ j ∈ Finset.univ.erase i,
      deltaMoment (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
  let μ₄avg : Finset (Fin n) → ℝ := ((1 : ℝ) / (n : ℝ)) • ∑ i : Fin n, μ₄ i
  have hμ₁ : ValidLasMoment n 2 μ₁ := validLas_smul (by norm_num) (fallingMoment_validLas2 hn)
  have hμ₂ : ValidLasMoment n 2 μ₂ := validLas_smul (by norm_num) (deltaMoment_validLas (zero_mem_budgetedVertices n 2))
  have hμ₄ : ∀ i : Fin n, ValidLasMoment n 2 (μ₄ i) := by
    intro i
    apply validLas_add
    · exact validLas_smul (by norm_num) (deltaMoment_validLas (unit_mem_budgetedVertices (by omega) i))
    · apply validLas_smul (by positivity)
      apply validLas_sum; intro j hj
      exact deltaMoment_validLas (pair_mem_budgetedVertices (by omega) (Finset.ne_of_mem_erase hj).symm)
  have hmatch : ∀ S : Finset (Fin n), S.card ≤ 2 → (μ₁ + μ₂) S = μ₄avg S := by
    intro S hS
    simp only [Pi.add_apply, μ₁, μ₂, μ₄avg, μ₄, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      fallingMoment, deltaMoment_zero, deltaMoment_unit]
    have hS_cases : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hS_cases with h0 | h1 | h2
    · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
      subst hSe
      have hpair_empty : ∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, deltaMoment (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ∅ =
            (n : ℝ) - 1 := by
        intro i
        have hpt : ∀ j ∈ Finset.univ.erase i,
            deltaMoment (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ∅ = 1 :=
          fun j hj => by rw [deltaMoment_pair (Finset.ne_of_mem_erase hj).symm]; simp
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
      simp_rw [hpair_empty]
      simp only [Finset.card_empty, fallingVal, ↓reduceIte, Finset.empty_subset,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp; ring
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      have hpair_one : ∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, deltaMoment (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) {a} =
            if i = a then (n : ℝ) - 1 else 1 := by
        intro i
        by_cases hia : i = a
        · subst hia
          have hpt : ∀ j ∈ Finset.univ.erase i,
              deltaMoment (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) {i} = 1 :=
            fun j hj => by rw [deltaMoment_pair (Finset.ne_of_mem_erase hj).symm]; simp
          rw [if_pos rfl, Finset.sum_congr rfl hpt, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
        · rw [if_neg hia]
          rw [Finset.sum_eq_single a]
          · rw [deltaMoment_pair hia]; simp
          · intro j hj hja
            rw [deltaMoment_pair (Finset.ne_of_mem_erase hj).symm]
            simp [Ne.symm hia, Ne.symm hja]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hia, Finset.mem_univ a⟩) h
      simp_rw [hpair_one]
      have hsum_i : ∑ i : Fin n,
          (2 / 3 * (if ({a} : Finset (Fin n)) ⊆ {i} then (1 : ℝ) else 0) +
           1 / (3 * ((n : ℝ) - 1)) * (if i = a then (n : ℝ) - 1 else 1)) = 4 / 3 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        have hs1 : ∑ i : Fin n, (if ({a} : Finset (Fin n)) ⊆ {i} then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro i _ hi; simp [Ne.symm hi]
          · intro h; exact absurd (Finset.mem_univ a) h
        have hs2 : ∑ i : Fin n, (if i = a then (n : ℝ) - 1 else 1) = 2 * ((n : ℝ) - 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          simp only [↓reduceIte]
          have her : ∑ i ∈ Finset.univ.erase a, (if i = a then (n : ℝ) - 1 else 1) = (n : ℝ) - 1 := by
            have : ∀ i ∈ Finset.univ.erase a, (if i = a then (n : ℝ) - 1 else 1) = 1 :=
              fun i hi => if_neg (Finset.ne_of_mem_erase hi)
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
          rw [her]; ring
        rw [hs1, hs2]; field_simp; ring
      rw [hsum_i]
      simp only [Finset.card_singleton, fallingVal, Finset.singleton_ne_empty, ↓reduceIte,
        mul_zero, add_zero]
      field_simp; ring
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h2
      have hunit0 : ∀ i : Fin n, (if ({a, b} : Finset (Fin n)) ⊆ {i} then (1 : ℝ) else 0) = 0 := by
        intro i; rw [if_neg]; intro hsub
        have := Finset.card_le_card hsub; rw [Finset.card_pair hab, Finset.card_singleton] at this; omega
      have hpair_two : ∀ i : Fin n,
          ∑ j ∈ Finset.univ.erase i, deltaMoment (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) {a, b} =
            if i = a ∨ i = b then 1 else 0 := by
        intro i
        by_cases hia : i = a
        · subst hia
          rw [if_pos (Or.inl rfl), Finset.sum_eq_single b]
          · rw [deltaMoment_pair hab]; simp
          · intro j hj hjb
            rw [deltaMoment_pair (Finset.ne_of_mem_erase hj).symm, if_neg]
            intro hsub
            have hb : b ∈ ({i, j} : Finset (Fin n)) := hsub (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb
            rcases hb with h | h
            · exact hab h.symm
            · exact hjb h.symm
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩) h
        · by_cases hib : i = b
          · subst hib
            rw [if_pos (Or.inr rfl), Finset.sum_eq_single a]
            · rw [deltaMoment_pair (Ne.symm hab), if_pos]; intro x hx; simp at hx ⊢; tauto
            · intro j hj hja
              rw [deltaMoment_pair (Finset.ne_of_mem_erase hj).symm, if_neg]
              intro hsub
              have ha : a ∈ ({i, j} : Finset (Fin n)) := hsub (by simp)
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha
              rcases ha with h | h
              · exact hab h
              · exact hja h.symm
            · intro h; exact absurd (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩) h
          · rw [if_neg (by tauto)]
            apply Finset.sum_eq_zero; intro j hj
            rw [deltaMoment_pair (Finset.ne_of_mem_erase hj).symm, if_neg]
            intro hsub
            have ha : a ∈ ({i, j} : Finset (Fin n)) := hsub (by simp)
            have hb : b ∈ ({i, j} : Finset (Fin n)) := hsub (by simp)
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with h | rfl
            · exact hia h.symm
            · rcases hb with h | h
              · exact hib h.symm
              · exact hab h.symm
      simp_rw [hunit0, hpair_two, mul_zero, zero_add]
      rw [← Finset.mul_sum]
      have hs2 : ∑ i : Fin n, (if i = a ∨ i = b then (1 : ℝ) else 0) = 2 := by
        rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hab]; norm_num
        · intro i _ hi
          have h1 : i ≠ a := fun h => hi (by simp [h])
          have h2 : i ≠ b := fun h => hi (by simp [h])
          simp [h1, h2]
      rw [hs2]
      have hne_empty : ({a, b} : Finset (Fin n)) ≠ ∅ := by simp
      rw [Finset.card_pair hab, if_neg hne_empty]
      simp only [fallingVal, mul_zero, add_zero]
      field_simp; ring
  have d1 : 0 ≤ dotPoly μ₁ y := las_weak_duality hμ₁ hR1
  have d2 : 0 ≤ dotPoly μ₂ (y - (elemSym n 0 - elemSym n 1)) := las_weak_duality hμ₂ hR2
  have d4_avg : 0 ≤ ((1 : ℝ) / (n : ℝ)) *
      ∑ i : Fin n, dotPoly (μ₄ i) (η • elemSym n 0 - y - singleVar n i) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => las_weak_duality (hμ₄ i) (hR4 i))
  have hd2_const : dotPoly μ₂ (elemSym n 0 - elemSym n 1) = 1 / 9 := by
    dsimp only [μ₂]
    rw [dotPoly_sub_right, dotPoly_smul_left, dotPoly_smul_left,
        dotPoly_deltaMoment, dotPoly_deltaMoment,
        evalPoly_elemSym_zero, evalPoly_elemSym_one]
    simp
  rw [dotPoly_sub_right, hd2_const] at d2
  have hd4_eval : ∀ i : Fin n,
      dotPoly (μ₄ i) (η • elemSym n 0 - y - singleVar n i) = η - dotPoly (μ₄ i) y - 1 := by
    intro i
    rw [dotPoly_sub_right, dotPoly_sub_right, dotPoly_smul_right, dotPoly_elemSym_zero, dotPoly_singleVar]
    have h0 : μ₄ i ∅ = 1 := by
      dsimp only [μ₄]
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, deltaMoment_unit,
        Finset.empty_subset, ↓reduceIte, mul_one]
      have hpt : ∀ j ∈ Finset.univ.erase i,
          deltaMoment (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) ∅ = 1 :=
        fun j hj => by rw [deltaMoment_pair (Finset.ne_of_mem_erase hj).symm]; simp
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
      field_simp; ring
    have h1 : μ₄ i {i} = 1 := by
      dsimp only [μ₄]
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, deltaMoment_unit,
        Finset.Subset.refl, ↓reduceIte, mul_one]
      have hpt : ∀ j ∈ Finset.univ.erase i,
          deltaMoment (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ)) {i} = 1 :=
        fun j hj => by rw [deltaMoment_pair (Finset.ne_of_mem_erase hj).symm]; simp
      rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega), Nat.cast_one]
      field_simp; ring
    rw [h0, h1, mul_one]
  simp_rw [hd4_eval, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at d4_avg
  have hsum_y : ((1 : ℝ) / (n : ℝ)) * ∑ i : Fin n, dotPoly (μ₄ i) y = dotPoly μ₄avg y := by
    dsimp only [μ₄avg]; rw [dotPoly_smul_left, dotPoly_sum_left]
  have hy_cancel : dotPoly μ₁ y + dotPoly μ₂ y = dotPoly μ₄avg y := by
    rw [← dotPoly_add_left]
    exact dotPoly_eq_of_deg hy_deg hmatch
  have hd4_simp : 0 ≤ η - dotPoly μ₄avg y - 1 := by
    have hmul : ((1 : ℝ) / (n : ℝ)) * ((n : ℝ) * η - ∑ i : Fin n, dotPoly (μ₄ i) y - (n : ℝ) * 1) =
        η - dotPoly μ₄avg y - 1 := by
      rw [← hsum_y]; field_simp
    linarith
  linarith

/-! ## Section 4: Part IV Exact Constant-Rank Lasserre Level-3 Collapse (`1 ∈ lasLevelsN2 n 3 2`) -/

/-- Exact rational `InLasCone n 3` certificate for `(R1)` of `yQuadExact n`:
`1 - e₁ + e₂ = (1/2)(2 - e₁)(e₁ - e₀)² + 3 e₃`. -/
lemma yQuadExact_R1_mem_LasCone3 {n : ℕ} : InLasCone n 3 (yQuadExact n) := by
  let q : Finset (Fin n) → ℝ := elemSym n 1 - elemSym n 0
  have hq_deg : hasDegLe 2 q :=
    hasDegLe_sub (hasDegLe_elemSym (by omega)) (hasDegLe_elemSym (by omega))
  have hq_sq : mulPoly q q = elemSym n 0 - elemSym n 1 + (2 : ℝ) • elemSym n 2 := by
    dsimp only [q]
    simp only [mulPoly_sub_left, mulPoly_sub_right,
      mulPoly_elemSym_zero_left, mulPoly_elemSym_zero_right, mulPoly_elemSym_one_sq]
    funext S; simp; ring
  have hbud_q : mulPoly (budgetSlack n) (mulPoly q q) =
      (2 : ℝ) • elemSym n 0 - (2 : ℝ) • elemSym n 1 + (2 : ℝ) • elemSym n 2 - (6 : ℝ) • elemSym n 3 := by
    rw [hq_sq, mulPoly_comm, mulPoly_add_left, mulPoly_sub_left, mulPoly_smul_left,
        mulPoly_elemSym_budgetSlack, mulPoly_elemSym_budgetSlack, mulPoly_elemSym_budgetSlack]
    funext S; simp; ring
  have hident : yQuadExact n =
      (1 / 2 : ℝ) • mulPoly (budgetSlack n) (mulPoly q q) + (3 : ℝ) • elemSym n 3 := by
    rw [hbud_q]; unfold yQuadExact; funext S; simp; ring
  rw [hident]
  exact InLasCone.add
    (InLasCone.smul (by norm_num) (InLasCone.budgetSq q hq_deg))
    (InLasCone.smul (by norm_num) (elemSym_mem_LasCone (by omega)))

lemma one_mem_lasLevels3 {n : ℕ} : (1 : ℝ) ∈ lasLevelsN2 n 3 2 := by
  refine ⟨yQuadExact n, ?_, yQuadExact_R1_mem_LasCone3, ?_, ?_⟩
  · unfold yQuadExact
    exact hasDegLe_add
      (hasDegLe_sub (hasDegLe_elemSym (by omega)) (hasDegLe_elemSym (by omega)))
      (hasDegLe_elemSym (by omega))
  · have hR2 : yQuadExact n - (elemSym n 0 - elemSym n 1) = elemSym n 2 := by
      unfold yQuadExact; funext S; simp
    rw [hR2]
    exact elemSym_mem_LasCone (by omega)
  · intro i
    have hR4 : (1 : ℝ) • elemSym n 0 - yQuadExact n - singleVar n i =
        elemSym n 1 - singleVar n i - elemSym n 2 := by
      unfold yQuadExact; funext S; simp; ring
    rw [hR4]
    exact residual_R4_mem_LasCone (by omega) i

/-! ## Section 5: Assembled Parts III and IV -/

/-- Assembled Part III of `Challenge.sherali_adams_lasserre_budgeted_aro`. -/
theorem part3_lasserre_level2_barrier :
    ∀ n : ℕ, 4 ≤ n →
      sInf (lasLevelsN2 n 2 2) = 10 / 9 ∧ (10 / 9 : ℝ) ∈ lasLevelsN2 n 2 2 := by
  intro n hn
  have hmem : (10 / 9 : ℝ) ∈ lasLevelsN2 n 2 2 := ten_ninths_mem_lasLevels2
  have hlb : ∀ η ∈ lasLevelsN2 n 2 2, (10 / 9 : ℝ) ≤ η := fun _ h => ten_ninths_le_lasLevels2 hn h
  exact ⟨le_antisymm (csInf_le ⟨10 / 9, fun _ h => hlb _ h⟩ hmem) (le_csInf ⟨10 / 9, hmem⟩ hlb), hmem⟩

/-- Assembled Part IV of `Challenge.sherali_adams_lasserre_budgeted_aro`. -/
theorem part4_lasserre_level3_collapse :
    ∀ n : ℕ, 3 ≤ n →
      sInf (lasLevelsN2 n 3 2) = 1 ∧ (1 : ℝ) ∈ lasLevelsN2 n 3 2 := by
  intro n hn
  have hmem : (1 : ℝ) ∈ lasLevelsN2 n 3 2 := one_mem_lasLevels3
  have hlb : ∀ η ∈ lasLevelsN2 n 3 2, (1 : ℝ) ≤ η := fun _ h => lasLevels_ge_one (by omega) h
  exact ⟨le_antisymm (csInf_le ⟨1, fun _ h => hlb _ h⟩ hmem) (le_csInf ⟨1, hmem⟩ hlb), hmem⟩

end Solution.LasserreSeparation
