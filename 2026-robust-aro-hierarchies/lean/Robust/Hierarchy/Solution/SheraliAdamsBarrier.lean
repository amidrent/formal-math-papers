import Robust.Hierarchy.Challenge
import Robust.Hierarchy.Solution.PolyAlgebra

/-!
# Part II Proof: Exact Closed-Form Sherali–Adams Value and `Θ(n)` Linear Collapse-Rank Barrier

Proves Part II of `Challenge.sherali_adams_lasserre_budgeted_aro`:
For every `n ≥ 3` and every `k ≤ n - 1`:
  `sInf (saLevelsN2 n k) = saOptValue n k`,
  `saOptValue n k ∈ saLevelsN2 n k`, and
  `sInf (saLevelsN2 n k) = 1 ↔ k = n - 1`,
where `saOptValue n k = (3*n - k) / (2*n)` for `k ≤ n - 2` and `1` for `k = n - 1`.

- **Lower bound (`k ≤ n - 2`, arbitrary non-symmetric degree-`(k+1)` polynomials):**
  Constructive 3-measure dual `ValidSAMoment n k` witness:
  `μ₁ = ((n + k)/(2n)) • symMoment (2/(n+k))`, `μ₂ = ((n - k)/(2n)) • δ_0`, `μ₄(i) = δ_{e_i}`.
- **Primal upper bound (`0 ≤ k ≤ n - 1`):**
  Constructive `InSACone n k` certificates using the exact closed-form quadratic policy
  `y_t = e₀ - ((1 + t)/2) e₁ + t e₂` (`t = k/n` for `k ≤ n - 2`, `t = 1` for `k = n - 1`)
  and the one-line algebraic annihilation identity for `±e_r` (`3 ≤ r ≤ k + 1`).
-/

noncomputable section

open scoped BigOperators
open Challenge Finset Solution.PolyAlgebra

namespace Solution.SheraliAdamsBarrier

/-! ## Section 1: Dual `ValidSAMoment` Lower Bound for `k ≤ n - 2` -/

/-- Symmetric rank-1 pseudo-moment vector: `m_0 = 1`, `m_1 = p`, `m_r = 0` (`r ≥ 2`). -/
def symLinearMoment (n : ℕ) (p : ℝ) : Finset (Fin n) → ℝ :=
  fun S => if S.card = 0 then 1 else if S.card = 1 then p else 0

lemma dotPoly_symLinear_saAtom {n : ℕ} (p : ℝ) (I J : Finset (Fin n)) (hd : Disjoint I J) :
    dotPoly (symLinearMoment n p) (saAtom I J) =
      if I.card = 0 then 1 - (J.card : ℝ) * p
      else if I.card = 1 then p
      else 0 := by
  unfold dotPoly symLinearMoment saAtom
  by_cases hI0 : I.card = 0
  · rw [if_pos hI0]
    have hIe : I = ∅ := Finset.card_eq_zero.mp hI0
    subst hIe
    -- Only S = ∅ (card 0) and S = {j} for j ∈ J (card 1) contribute
    have hsplit :
        ∑ S : Finset (Fin n),
          (if S.card = 0 then (1 : ℝ) else if S.card = 1 then p else 0) *
            (if ∅ ⊆ S ∧ S ⊆ ∅ ∪ J then (-1 : ℝ) ^ (S \ ∅).card else 0) =
        1 + ∑ j ∈ J, (-p) := by
      have h0 : (∅ : Finset (Fin n)) ∈ (Finset.univ : Finset (Finset (Fin n))) := Finset.mem_univ _
      rw [← Finset.add_sum_erase _ _ h0]
      simp only [Finset.card_empty, ↓reduceIte, Finset.empty_subset, Finset.empty_union,
        Finset.sdiff_empty, pow_zero, mul_one, true_and]
      congr 1
      -- Remaining terms with S ≠ ∅ only contribute when S = {j}, j ∈ J
      have hsub : (J.image (fun j => ({j} : Finset (Fin n)))) ⊆ Finset.univ.erase ∅ := by
        intro S hS
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hS
        exact Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty j, Finset.mem_univ _⟩
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
        apply Finset.sum_congr rfl; intro j hj
        simp [hj]
      · intro S hS hnot
        have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
        have hSc0 : S.card ≠ 0 := fun h => hSne (Finset.card_eq_zero.mp h)
        by_cases hSc1 : S.card = 1
        · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hSc1
          have haJ : a ∉ J := fun ha => hnot (Finset.mem_image_of_mem _ ha)
          simp [Finset.singleton_subset_iff, haJ]
        · simp [hSc0, hSc1]
    rw [hsplit]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  · by_cases hI1 : I.card = 1
    · rw [if_neg hI0, if_pos hI1]
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hI1
      rw [Finset.sum_eq_single ({a} : Finset (Fin n))]
      · simp
      · intro S _ hSne
        by_cases hSc0 : S.card = 0
        · have hSe : S = ∅ := Finset.card_eq_zero.mp hSc0
          subst hSe; simp
        · by_cases hSc1 : S.card = 1
          · have hnot : ¬ ({a} : Finset (Fin n)) ⊆ S := by
              intro hsub
              exact hSne (Finset.eq_of_subset_of_card_le hsub (by simp [hSc1])).symm
            simp [hSc0, hSc1, hnot]
          · simp [hSc0, hSc1]
      · intro h; exact absurd (Finset.mem_univ {a}) h
    · rw [if_neg hI0, if_neg hI1]
      apply Finset.sum_eq_zero; intro S _
      by_cases hSc0 : S.card = 0
      · have hSe : S = ∅ := Finset.card_eq_zero.mp hSc0
        subst hSe
        have hnot : ¬ I ⊆ ∅ := fun h => hI0 (by rw [Finset.subset_empty.mp h]; simp)
        simp [hnot]
      · by_cases hSc1 : S.card = 1
        · have hnot : ¬ I ⊆ S := by
            intro hsub
            have := Finset.card_le_card hsub
            omega
          simp [hSc0, hSc1, hnot]
        · simp [hSc0, hSc1]

lemma mulPoly_saAtom_singleVar_mem {n : ℕ} {I J : Finset (Fin n)} (hd : Disjoint I J)
    (u : Fin n) :
    mulPoly (saAtom I J) (singleVar n u) =
      if u ∈ I then saAtom I J
      else if u ∈ J then 0
      else saAtom (insert u I) J := by
  -- Evaluate via Boolean uniqueness or direct finite sum!
  -- Actually direct coefficient comparison is super clean!
  funext U
  unfold mulPoly singleVar
  have hinner : ∀ A : Finset (Fin n),
      (∑ B : Finset (Fin n), if A ∪ B = U then saAtom I J A * (if B = {u} then 1 else 0) else 0) =
        if A ∪ {u} = U then saAtom I J A else 0 := by
    intro A
    rw [Finset.sum_eq_single ({u} : Finset (Fin n))]
    · simp
    · intro B _ hB; simp [hB]
    · intro h; exact absurd (Finset.mem_univ {u}) h
  simp_rw [hinner]
  by_cases huI : u ∈ I
  · rw [if_pos huI]
    by_cases hUI : I ⊆ U ∧ U ⊆ I ∪ J
    · have huU : u ∈ U := hUI.1 huI
      rw [Finset.sum_eq_single U]
      · have hUu : U ∪ {u} = U := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr huU)
        simp [hUu]
      · intro A _ hAne
        by_cases hAI : I ⊆ A ∧ A ⊆ I ∪ J
        · have huA : u ∈ A := hAI.1 huI
          have hAu : A ∪ {u} = A := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr huA)
          simp [hAu, hAne]
        · simp [saAtom, hAI]
      · intro h; exact absurd (Finset.mem_univ U) h
    · rw [saAtom, if_neg hUI]
      apply Finset.sum_eq_zero; intro A _
      by_cases hAI : I ⊆ A ∧ A ⊆ I ∪ J
      · have huA : u ∈ A := hAI.1 huI
        have hAu : A ∪ {u} = A := Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr huA)
        rw [hAu]
        split_ifs with hAU
        · subst hAU; exact absurd hAI hUI
        · rfl
      · simp [saAtom, hAI]
  · by_cases huJ : u ∈ J
    · rw [if_neg huI, if_pos huJ]
      simp only [Pi.zero_apply]
      by_cases hU : I ⊆ U ∧ U ⊆ I ∪ J ∧ u ∈ U
      · -- Exactly two sets A satisfy A ∪ {u} = U: A = U and A = U.erase u, with opposite signs!
        have hne : U ≠ U.erase u := fun h => (Finset.notMem_erase u U) (h ▸ hU.2.2)
        have hU_sub : U ∪ {u} = U :=
          Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hU.2.2)
        have hUe_sub : (U.erase u) ∪ {u} = U := by
          ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
          by_cases hx : x = u
          · subst hx; simp [hU.2.2]
          · simp [hx]
        rw [← Finset.sum_subset (s₁ := {U, U.erase u}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne, if_pos hU_sub, if_pos hUe_sub]
          have hI_er : I ⊆ U.erase u := by
            intro x hx
            exact Finset.mem_erase.mpr ⟨fun hxu => huI (hxu ▸ hx), hU.1 hx⟩
          have hIJ_er : U.erase u ⊆ I ∪ J := (Finset.erase_subset u U).trans hU.2.1
          simp only [saAtom, hU.1, hU.2.1, hI_er, hIJ_er, and_self, ↓reduceIte]
          have hcard : (U \ I).card = ((U.erase u) \ I).card + 1 := by
            have hu_mem : u ∈ U \ I := Finset.mem_sdiff.mpr ⟨hU.2.2, huI⟩
            have her_eq : (U.erase u) \ I = (U \ I).erase u := by
              ext x; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
            rw [her_eq, Finset.card_erase_of_mem hu_mem]
            have hpos : 1 ≤ (U \ I).card := Finset.one_le_card.mpr ⟨u, hu_mem⟩
            omega
          rw [hcard, pow_succ]
          ring
        · intro A _ hnot
          split_ifs with hAu
          · exfalso
            have hAsubU : A ⊆ U := hAu ▸ Finset.subset_union_left
            by_cases huA : u ∈ A
            · have : A = U := by rw [← hAu]; exact (Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr huA)).symm
              exact hnot (by simp [this])
            · have : A = U.erase u := by
                ext x; simp only [Finset.mem_erase]
                constructor
                · intro hx; exact ⟨fun h => huA (h ▸ hx), hAsubU hx⟩
                · rintro ⟨hxu, hxU⟩
                  rw [← hAu, Finset.mem_union, Finset.mem_singleton] at hxU
                  exact hxU.resolve_right hxu
              exact hnot (by simp [this])
          · rfl
      · apply Finset.sum_eq_zero; intro A _
        split_ifs with hAu
        · by_cases hAI : I ⊆ A ∧ A ⊆ I ∪ J
          · exfalso
            apply hU
            refine ⟨hAI.1.trans (hAu ▸ Finset.subset_union_left), ?_, ?_⟩
            · rw [← hAu]; exact Finset.union_subset hAI.2
                (Finset.singleton_subset_iff.mpr (Finset.mem_union_right I huJ))
            · rw [← hAu]; exact Finset.mem_union_right A (Finset.mem_singleton_self u)
          · simp [saAtom, hAI]
        · rfl
    · rw [if_neg huI, if_neg huJ]
      -- u ∉ I and u ∉ J, so u ∉ I ∪ J; every valid A has u ∉ A, so A = U.erase u is unique!
      by_cases hU : insert u I ⊆ U ∧ U ⊆ insert u I ∪ J
      · have huU : u ∈ U := hU.1 (Finset.mem_insert_self u I)
        have hI_er : I ⊆ U.erase u := by
          intro x hx; exact Finset.mem_erase.mpr ⟨fun h => huI (h ▸ hx), hU.1 (Finset.mem_insert_of_mem hx)⟩
        have hIJ_er : U.erase u ⊆ I ∪ J := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxu, hxU⟩
          have hx' := hU.2 hxU
          simp only [Finset.mem_union, Finset.mem_insert] at hx' ⊢
          rcases hx' with (rfl | hxI) | hxJ
          · exact absurd rfl hxu
          · exact Or.inl hxI
          · exact Or.inr hxJ
        have hUe_sub : (U.erase u) ∪ {u} = U := by
          ext x; simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
          by_cases hx : x = u
          · subst hx; simp [huU]
          · simp [hx]
        rw [Finset.sum_eq_single (U.erase u)]
        · rw [if_pos hUe_sub]
          simp only [saAtom, hI_er, hIJ_er, hU.1, hU.2, and_self, ↓reduceIte]
          congr 2
          ext x; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
        · intro A _ hAne
          split_ifs with hAu
          · by_cases hAI : I ⊆ A ∧ A ⊆ I ∪ J
            · exfalso
              have huA : u ∉ A := by
                intro huA
                rcases Finset.mem_union.mp (hAI.2 huA) with h | h
                · exact huI h
                · exact huJ h
              apply hAne
              ext x; simp only [Finset.mem_erase]
              constructor
              · intro hx; exact ⟨fun h => huA (h ▸ hx), hAu ▸ Finset.mem_union_left _ hx⟩
              · rintro ⟨hxu, hxU⟩
                rw [← hAu, Finset.mem_union, Finset.mem_singleton] at hxU
                exact hxU.resolve_right hxu
            · simp [saAtom, hAI]
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [saAtom, if_neg hU]
        apply Finset.sum_eq_zero; intro A _
        split_ifs with hAu
        · by_cases hAI : I ⊆ A ∧ A ⊆ I ∪ J
          · exfalso; apply hU
            refine ⟨?_, ?_⟩
            · rw [← hAu]; exact Finset.insert_subset_iff.mpr
                ⟨Finset.mem_union_right A (Finset.mem_singleton_self u),
                 hAI.1.trans Finset.subset_union_left⟩
            · rw [← hAu]; apply Finset.union_subset
              · exact hAI.2.trans (Finset.union_subset_union_left (Finset.subset_insert u I))
              · exact Finset.singleton_subset_iff.mpr
                  (Finset.mem_union_left J (Finset.mem_insert_self u I))
          · simp [saAtom, hAI]
        · rfl

/-- Exact expansion of `p_{I,J}(x) * (2 - e_1(x))`:
`(2 - |I|) p_{I,J}(x) - ∑_{u ∉ I ∪ J} p_{I ∪ {u}, J}(x)`. -/
lemma mulPoly_saAtom_budgetSlack {n : ℕ} {I J : Finset (Fin n)} (hd : Disjoint I J) :
    mulPoly (saAtom I J) (budgetSlack n) =
      ((2 : ℝ) - (I.card : ℝ)) • saAtom I J -
        ∑ u ∈ (I ∪ J)ᶜ, saAtom (insert u I) J := by
  unfold budgetSlack
  rw [mulPoly_sub_right, mulPoly_smul_right, mulPoly_elemSym_zero_right,
      elemSym_one_eq_sum_singleVar, mulPoly_sum_right]
  simp_rw [mulPoly_saAtom_singleVar_mem hd]
  -- Split ∑ u : Fin n into u ∈ I, u ∈ J, u ∈ (I ∪ J)ᶜ
  have hpart :
      ∑ u : Fin n, (if u ∈ I then saAtom I J else if u ∈ J then 0 else saAtom (insert u I) J) =
        (I.card : ℝ) • saAtom I J + ∑ u ∈ (I ∪ J)ᶜ, saAtom (insert u I) J := by
    have hdisj_compl : Disjoint (I ∪ J) (I ∪ J)ᶜ := disjoint_compl_right
    have huniv : (Finset.univ : Finset (Fin n)) = (I ∪ J) ∪ (I ∪ J)ᶜ :=
      (Finset.union_compl (I ∪ J)).symm
    rw [huniv, Finset.sum_union hdisj_compl, Finset.sum_union hd]
    have h1 : ∑ u ∈ I, (if u ∈ I then saAtom I J else if u ∈ J then 0 else saAtom (insert u I) J) =
        (I.card : ℝ) • saAtom I J := by
      have : ∀ u ∈ I, (if u ∈ I then saAtom I J else if u ∈ J then 0 else saAtom (insert u I) J) = saAtom I J :=
        fun u hu => if_pos hu
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
      funext U; simp
    have h2 : ∑ u ∈ J, (if u ∈ I then saAtom I J else if u ∈ J then 0 else saAtom (insert u I) J) = 0 := by
      apply Finset.sum_eq_zero; intro u hu
      have huI : u ∉ I := Finset.disjoint_right.mp hd hu
      simp [huI, hu]
    have h3 : ∑ u ∈ (I ∪ J)ᶜ, (if u ∈ I then saAtom I J else if u ∈ J then 0 else saAtom (insert u I) J) =
        ∑ u ∈ (I ∪ J)ᶜ, saAtom (insert u I) J := by
      apply Finset.sum_congr rfl; intro u hu
      have hnot : u ∉ I ∪ J := Finset.mem_compl.mp hu
      have huI : u ∉ I := fun h => hnot (Finset.mem_union_left J h)
      have huJ : u ∉ J := fun h => hnot (Finset.mem_union_right I h)
      simp [huI, huJ]
    rw [h1, h2, h3, add_zero]
  rw [hpart]
  funext U
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The symmetric linear pseudo-moment `symLinearMoment n (2 / (n + k))` satisfies ALL
`ValidSAMoment n k` inequalities whenever `k ≤ n - 2` (`n ≥ 3`). -/
lemma symLinearMoment_validSA {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n - 2) :
    ValidSAMoment n k (symLinearMoment n (2 / ((n : ℝ) + (k : ℝ)))) := by
  set p : ℝ := 2 / ((n : ℝ) + (k : ℝ))
  have hden : (0 : ℝ) < (n : ℝ) + (k : ℝ) := by positivity
  have hp_pos : 0 ≤ p := by positivity
  constructor
  · intro I J hd hc
    rw [dotPoly_symLinear_saAtom p I J hd]
    split_ifs with hI0 hI1
    · have hJle : J.card ≤ k + 1 := by omega
      have h1 : ((J.card : ℝ) * 2) ≤ (n : ℝ) + (k : ℝ) := by
        have hnat : 2 * J.card ≤ n + k := by omega
        have : (2 : ℝ) * (J.card : ℝ) ≤ (n : ℝ) + (k : ℝ) := by exact_mod_cast hnat
        linarith
      have hmul : (J.card : ℝ) * p ≤ 1 := by
        dsimp only [p]
        rw [mul_div_assoc', div_le_one hden]
        exact h1
      linarith
    · exact hp_pos
    · exact le_rfl
  · intro I J hd hc
    rw [mulPoly_saAtom_budgetSlack hd, dotPoly_sub_right, dotPoly_smul_right]
    have hsum : dotPoly (symLinearMoment n p) (∑ u ∈ (I ∪ J)ᶜ, saAtom (insert u I) J) =
        ∑ u ∈ (I ∪ J)ᶜ, dotPoly (symLinearMoment n p) (saAtom (insert u I) J) := by
      unfold dotPoly
      simp_rw [Finset.sum_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hsum, dotPoly_symLinear_saAtom p I J hd]
    by_cases hI0 : I.card = 0
    · rw [if_pos hI0]
      have hterm : ∀ u ∈ (I ∪ J)ᶜ,
          dotPoly (symLinearMoment n p) (saAtom (insert u I) J) = p := by
        intro u hu
        have hnot : u ∉ I ∪ J := Finset.mem_compl.mp hu
        have huI : u ∉ I := fun h => hnot (Finset.mem_union_left J h)
        have huJ : u ∉ J := fun h => hnot (Finset.mem_union_right I h)
        have hd' : Disjoint (insert u I) J := Finset.disjoint_insert_left.mpr ⟨huJ, hd⟩
        rw [dotPoly_symLinear_saAtom p (insert u I) J hd']
        have hcard : (insert u I).card = 1 := by rw [Finset.card_insert_of_notMem huI, hI0]
        simp [hcard]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hcompl_card : ((I ∪ J)ᶜ : Finset (Fin n)).card = n - J.card := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hd, hI0, zero_add]
      have hJle_n : J.card ≤ n := by
        have := Finset.card_le_univ J; simpa using this
      rw [hcompl_card, Nat.cast_sub hJle_n, hI0]
      simp only [Nat.cast_zero, sub_zero]
      have hJle_k : (J.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : J.card ≤ k)
      have hident : 2 * (1 - (J.card : ℝ) * p) - ((n : ℝ) - (J.card : ℝ)) * p =
          2 - ((n : ℝ) + (J.card : ℝ)) * p := by ring
      rw [hident]
      have hbd : ((n : ℝ) + (J.card : ℝ)) * p ≤ 2 := by
        dsimp only [p]
        rw [mul_div_assoc', div_le_iff₀ hden]
        linarith
      linarith
    · by_cases hI1 : I.card = 1
      · rw [if_neg hI0, if_pos hI1, hI1]
        have hterm : ∀ u ∈ (I ∪ J)ᶜ,
            dotPoly (symLinearMoment n p) (saAtom (insert u I) J) = 0 := by
          intro u hu
          have hnot : u ∉ I ∪ J := Finset.mem_compl.mp hu
          have huI : u ∉ I := fun h => hnot (Finset.mem_union_left J h)
          have huJ : u ∉ J := fun h => hnot (Finset.mem_union_right I h)
          have hd' : Disjoint (insert u I) J := Finset.disjoint_insert_left.mpr ⟨huJ, hd⟩
          rw [dotPoly_symLinear_saAtom p (insert u I) J hd']
          have hcard : (insert u I).card = 2 := by rw [Finset.card_insert_of_notMem huI, hI1]
          simp [hcard]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero]
        norm_num
        exact hp_pos
      · rw [if_neg hI0, if_neg hI1]
        have hterm : ∀ u ∈ (I ∪ J)ᶜ,
            dotPoly (symLinearMoment n p) (saAtom (insert u I) J) = 0 := by
          intro u hu
          have hnot : u ∉ I ∪ J := Finset.mem_compl.mp hu
          have huI : u ∉ I := fun h => hnot (Finset.mem_union_left J h)
          have huJ : u ∉ J := fun h => hnot (Finset.mem_union_right I h)
          have hd' : Disjoint (insert u I) J := Finset.disjoint_insert_left.mpr ⟨huJ, hd⟩
          rw [dotPoly_symLinear_saAtom p (insert u I) J hd']
          have hcard : 2 ≤ (insert u I).card := by rw [Finset.card_insert_of_notMem huI]; omega
          have h0 : (insert u I).card ≠ 0 := by omega
          have h1 : (insert u I).card ≠ 1 := by omega
          simp [h0, h1]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const_zero]
        norm_num

/-- **Exact Dual Lower Bound for `SA_k` (`k ≤ n - 2`):**
Every feasible level `η ∈ saLevelsN2 n k` (even for arbitrary non-symmetric polynomials of
degree `≤ k + 1`) satisfies `(3*n - k) / (2*n) ≤ η`. -/
lemma saLevels_lower_of_le {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n - 2) {η : ℝ}
    (hη : η ∈ saLevelsN2 n k) :
    (3 * (n : ℝ) - (k : ℝ)) / (2 * (n : ℝ)) ≤ η := by
  rcases hη with ⟨y, hy_deg, hR1, hR2, hR4⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnk_pos : (0 : ℝ) < (n : ℝ) + (k : ℝ) := by positivity
  let α : ℝ := ((n : ℝ) - (k : ℝ)) / (2 * (n : ℝ))
  let β : ℝ := ((n : ℝ) + (k : ℝ)) / (2 * (n : ℝ))
  have hα_nn : 0 ≤ α := by
    dsimp only [α]
    have hkn : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : k ≤ n)
    apply div_nonneg (by linarith) (by positivity)
  have hβ_nn : 0 ≤ β := by positivity
  let μ₁ : Finset (Fin n) → ℝ := β • symLinearMoment n (2 / ((n : ℝ) + (k : ℝ)))
  let μ₂ : Finset (Fin n) → ℝ := α • deltaMoment (0 : Fin n → ℝ)
  let μ₄avg : Finset (Fin n) → ℝ := ((1 : ℝ) / (n : ℝ)) • ∑ i : Fin n, deltaMoment (Pi.single i (1 : ℝ))
  have hμ₁ : ValidSAMoment n k μ₁ := validSA_smul hβ_nn (symLinearMoment_validSA hn hk)
  have hμ₂ : ValidSAMoment n k μ₂ := validSA_smul hα_nn (deltaMoment_validSA (zero_mem_budgetedVertices n 2))
  -- Exact moment cancellation: μ₁ + μ₂ = μ₄avg on EVERY subset S!
  have hmatch : ∀ S : Finset (Fin n), μ₁ S + μ₂ S = μ₄avg S := by
    intro S
    simp only [μ₁, μ₂, μ₄avg, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      symLinearMoment, deltaMoment_zero, deltaMoment_unit]
    by_cases hS0 : S.card = 0
    · have hSe : S = ∅ := Finset.card_eq_zero.mp hS0
      subst hSe
      simp only [Finset.card_empty, ↓reduceIte, Finset.empty_subset, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      dsimp only [α, β]
      field_simp
      ring
    · have hSne : S ≠ ∅ := fun h => hS0 (h ▸ Finset.card_empty)
      by_cases hS1 : S.card = 1
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hS1
        simp only [Finset.card_singleton, one_ne_zero, ↓reduceIte, Finset.singleton_ne_empty,
          mul_zero, add_zero]
        have hsum_a : ∑ i : Fin n, (if ({a} : Finset (Fin n)) ⊆ {i} then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro i _ hi
            rw [if_neg]; simp [Ne.symm hi]
          · intro h; exact absurd (Finset.mem_univ a) h
        rw [hsum_a, mul_one]
        dsimp only [β]
        field_simp
      · simp only [hS0, hS1, ↓reduceIte, hSne, mul_zero, add_zero]
        symm
        have hsum0 : ∑ i : Fin n, (if S ⊆ {i} then (1 : ℝ) else 0) = 0 := by
          apply Finset.sum_eq_zero; intro i _
          rw [if_neg]
          intro hsub
          have := Finset.card_le_card hsub
          simp only [Finset.card_singleton] at this
          omega
        rw [hsum0, mul_zero]
  -- Apply weak duality to R1 (μ₁), R2 (μ₂), and average of R4_i (δ_{e_i})
  have d1 : 0 ≤ dotPoly μ₁ y := sa_weak_duality hμ₁ hR1
  have d2 : 0 ≤ dotPoly μ₂ (y - (elemSym n 0 - elemSym n 1)) := sa_weak_duality hμ₂ hR2
  have d4_i : ∀ i : Fin n,
      0 ≤ dotPoly (deltaMoment (Pi.single i (1 : ℝ))) (η • elemSym n 0 - y - singleVar n i) :=
    fun i => sa_weak_duality (deltaMoment_validSA (unit_mem_budgetedVertices (by omega) i)) (hR4 i)
  have d4_avg : 0 ≤ ((1 : ℝ) / (n : ℝ)) *
      ∑ i : Fin n, dotPoly (deltaMoment (Pi.single i (1 : ℝ))) (η • elemSym n 0 - y - singleVar n i) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => d4_i i)
  -- Expand d2
  have hd2_const : dotPoly μ₂ (elemSym n 0 - elemSym n 1) = α := by
    dsimp only [μ₂]
    rw [dotPoly_sub_right, dotPoly_smul_left, dotPoly_smul_left,
        dotPoly_deltaMoment, dotPoly_deltaMoment,
        evalPoly_elemSym_zero, evalPoly_elemSym_one]
    simp
  rw [dotPoly_sub_right, hd2_const] at d2
  -- Expand d4_avg
  have hd4_eval : ∀ i : Fin n,
      dotPoly (deltaMoment (Pi.single i (1 : ℝ))) (η • elemSym n 0 - y - singleVar n i) =
        η - dotPoly (deltaMoment (Pi.single i (1 : ℝ))) y - 1 := by
    intro i
    rw [dotPoly_sub_right, dotPoly_sub_right, dotPoly_smul_right, dotPoly_elemSym_zero,
        dotPoly_singleVar, deltaMoment_unit, deltaMoment_unit]
    simp
  simp_rw [hd4_eval, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at d4_avg
  have hsum_y : ((1 : ℝ) / (n : ℝ)) * ∑ i : Fin n, dotPoly (deltaMoment (Pi.single i (1 : ℝ))) y =
      dotPoly μ₄avg y := by
    dsimp only [μ₄avg]
    rw [dotPoly_smul_left, dotPoly_sum_left]
  have hy_cancel : dotPoly μ₁ y + dotPoly μ₂ y = dotPoly μ₄avg y := by
    rw [← dotPoly_add_left]
    unfold dotPoly
    apply Finset.sum_congr rfl; intro S _
    rw [Pi.add_apply, hmatch S]
  have hd4_simp : 0 ≤ η - dotPoly μ₄avg y - 1 := by
    have hmul : ((1 : ℝ) / (n : ℝ)) * ((n : ℝ) * η - ∑ i : Fin n, dotPoly (deltaMoment (Pi.single i (1 : ℝ))) y - (n : ℝ) * 1) =
        η - dotPoly μ₄avg y - 1 := by
      rw [← hsum_y]
      field_simp
    linarith
  have hcomb : 1 + α ≤ η := by linarith
  have hval : 1 + α = (3 * (n : ℝ) - (k : ℝ)) / (2 * (n : ℝ)) := by
    dsimp only [α]; field_simp; ring
  linarith

/-! ## Section 2: Constructive Primal `InSACone n k` Certificates (`0 ≤ k ≤ n - 1`) -/

lemma elemSym_mem_SACone {n k r : ℕ} (hr : r ≤ k + 1) :
    InSACone n k (elemSym n r) := by
  rw [elemSym_eq_sum_monom]
  apply InSACone.sum
  intro S hS
  have hScard : S.card = r := (Finset.mem_filter.mp hS).2
  have hmonom : monom S = saAtom S ∅ := by
    funext T
    simp only [monom, saAtom, Finset.union_empty]
    by_cases hT : T = S
    · subst hT; simp
    · rw [if_neg hT, if_neg]
      rintro ⟨h1, h2⟩
      exact hT (Finset.Subset.antisymm h2 h1)
  rw [hmonom]
  exact InSACone.atom S ∅ (Finset.disjoint_empty_right S) (by simp; omega)

/-- One-line algebraic annihilation identity for `-e_r` (`3 ≤ r ≤ k + 1`) inside `InSACone n k`:
`-e_r = (1/r) * [ e_{r-1} * (2 - e_1) + (r - 3) * e_{r-1} ]`. -/
lemma neg_elemSym_mem_SACone {n k r : ℕ} (hr3 : 3 ≤ r) (hrk : r ≤ k + 1) :
    InSACone n k ((-1 : ℝ) • elemSym n r) := by
  have hrm1_le : r - 1 ≤ k := by omega
  have hbud : InSACone n k (mulPoly (elemSym n (r - 1)) (budgetSlack n)) := by
    rw [elemSym_eq_sum_monom, mulPoly_sum_left]
    apply InSACone.sum
    intro S hS
    have hScard : S.card = r - 1 := (Finset.mem_filter.mp hS).2
    have hmonom : monom S = saAtom S ∅ := by
      funext T
      simp only [monom, saAtom, Finset.union_empty]
      by_cases hT : T = S
      · subst hT; simp
      · rw [if_neg hT, if_neg]; rintro ⟨h1, h2⟩; exact hT (Finset.Subset.antisymm h2 h1)
    rw [hmonom]
    exact InSACone.budget S ∅ (Finset.disjoint_empty_right S) (by simp; omega)
  have hpos : InSACone n k (((r : ℝ) - 3) • elemSym n (r - 1)) := by
    apply InSACone.smul
    · have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
      linarith
    · exact elemSym_mem_SACone (by omega)
  have hcomb : InSACone n k ((1 / (r : ℝ)) • (mulPoly (elemSym n (r - 1)) (budgetSlack n) +
      ((r : ℝ) - 3) • elemSym n (r - 1))) :=
    InSACone.smul (by positivity) (InSACone.add hbud hpos)
  have heq : (1 / (r : ℝ)) • (mulPoly (elemSym n (r - 1)) (budgetSlack n) +
      ((r : ℝ) - 3) • elemSym n (r - 1)) = (-1 : ℝ) • elemSym n r := by
    rw [mulPoly_elemSym_budgetSlack]
    have hr_succ : r - 1 + 1 = r := by omega
    rw [hr_succ]
    have hr_cast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hr_ne : (r : ℝ) ≠ 0 := by positivity
    funext U
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, hr_cast]
    field_simp
    ring
  rwa [heq] at hcomb

lemma any_smul_elemSym_mem_SACone {n k r : ℕ} (hr3 : 3 ≤ r) (hrk : r ≤ k + 1) (c : ℝ) :
    InSACone n k (c • elemSym n r) := by
  by_cases hc : 0 ≤ c
  · exact InSACone.smul hc (elemSym_mem_SACone hrk)
  · have hneg : 0 ≤ -c := by linarith
    have heq : c • elemSym n r = (-c) • ((-1 : ℝ) • elemSym n r) := by
      funext U; simp
    rw [heq]
    exact InSACone.smul hneg (neg_elemSym_mem_SACone hr3 hrk)

/-- Exact expansion of `∑_{|J|=k} p_{∅, J}` in elementary symmetric polynomials:
`∑_{r=0}^k (-1)^r C(n - r, k - r) e_r`. -/
lemma sum_empty_saAtom_eq_elemSym (n k : ℕ) :
    (∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k, saAtom ∅ J) =
      ∑ r ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ r * (Nat.choose (n - r) (k - r) : ℝ)) • elemSym n r := by
  funext S
  simp only [Finset.sum_apply, saAtom, Finset.empty_subset, Finset.empty_union, Finset.sdiff_empty,
    true_and, Pi.smul_apply, smul_eq_mul, elemSym]
  by_cases hSk : S.card ≤ k
  · -- RHS collapses to the single term r = S.card
    rw [Finset.sum_eq_single S.card]
    · simp only [↓reduceIte, mul_one]
      -- LHS counts k-subsets J containing S, multiplied by (-1)^S.card
      have hcount :
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (if S ⊆ J then (-1 : ℝ) ^ S.card else 0) =
          (-1 : ℝ) ^ S.card * ((Sᶜ.powersetCard (k - S.card)).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
        congr 1
        norm_cast
        refine Finset.card_bij (fun J _ => J \ S) ?_ ?_ ?_
        · intro J hJ
          rcases Finset.mem_filter.mp hJ with ⟨hJk, hSJ⟩
          have hJcard : J.card = k := (Finset.mem_powersetCard.mp hJk).2
          rw [Finset.mem_powersetCard]
          refine ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2, ?_⟩
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSJ, hJcard]
        · intro J₁ hJ₁ J₂ hJ₂ hEq
          have h1 : S ⊆ J₁ := (Finset.mem_filter.mp hJ₁).2
          have h2 : S ⊆ J₂ := (Finset.mem_filter.mp hJ₂).2
          rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, hEq]
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          have hdisj : Disjoint T S := Finset.disjoint_left.mpr fun x hx => Finset.mem_compl.mp (hT.1 hx)
          refine ⟨T ∪ S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
            Finset.subset_union_right⟩, Finset.union_sdiff_cancel_right hdisj⟩
          rw [Finset.card_union_of_disjoint hdisj, hT.2]
          omega
      rw [hcount, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
    · intro r _ hr; simp [Ne.symm hr]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · -- When k < S.card, both sides are 0
    have hlhs : ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (if S ⊆ J then (-1 : ℝ) ^ S.card else 0) = 0 := by
      apply Finset.sum_eq_zero; intro J hJ
      have hJcard : J.card = k := (Finset.mem_powersetCard.mp hJ).2
      have hnot : ¬ S ⊆ J := fun hsub => by have := Finset.card_le_card hsub; omega
      simp [hnot]
    have hrhs : ∑ r ∈ Finset.range (k + 1),
        (-1 : ℝ) ^ r * (Nat.choose (n - r) (k - r) : ℝ) * (if S.card = r then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro r hr
      have hrl : r < k + 1 := Finset.mem_range.mp hr
      have hne : S.card ≠ r := by omega
      simp [hne]
    rw [hlhs, hrhs]

/-- Exact `(R1)` certificate in `InSACone n k` for `y_k* = e₀ - ((n+k)/(2n)) e₁ + (k/n) e₂`
(`0 ≤ k ≤ n - 2`, `n ≥ 3`). -/
lemma yOpt_R1_mem_SACone {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n - 2) :
    InSACone n k (elemSym n 0 - (((n : ℝ) + (k : ℝ)) / (2 * (n : ℝ))) • elemSym n 1 +
      ((k : ℝ) / (n : ℝ)) • elemSym n 2) := by
  have hck_pos : (0 : ℝ) < (Nat.choose n k : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k ≤ n)
  have hden_pos : (0 : ℝ) < 2 * (Nat.choose n k : ℝ) := by positivity
  let base : Finset (Fin n) → ℝ :=
    (1 / (2 * (Nat.choose n k : ℝ))) •
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k, mulPoly (saAtom ∅ J) (budgetSlack n)
  have hbase_mem : InSACone n k base := by
    apply InSACone.smul (by positivity)
    apply InSACone.sum; intro J hJ
    have hJcard : J.card = k := (Finset.mem_powersetCard.mp hJ).2
    exact InSACone.budget ∅ J (Finset.disjoint_empty_left J) (by simp [hJcard])
  -- Compute coefficient of elemSym n r in base for each r ≤ k + 1
  let c : ℕ → ℝ := fun r =>
    (1 / (2 * (Nat.choose n k : ℝ))) *
      ((if r ≤ k then (-1 : ℝ) ^ r * (Nat.choose (n - r) (k - r) : ℝ) * (2 - (r : ℝ)) else 0) -
       (if 1 ≤ r then (-1 : ℝ) ^ (r - 1) * (Nat.choose (n - (r - 1)) (k - (r - 1)) : ℝ) * (r : ℝ) else 0))
  have hbase_eq : base = ∑ r ∈ Finset.range (k + 2), c r • elemSym n r := by
    dsimp only [base]
    rw [← mulPoly_sum_left, sum_empty_saAtom_eq_elemSym, mulPoly_sum_left]
    simp_rw [mulPoly_smul_left, mulPoly_elemSym_budgetSlack]
    funext S
    simp only [Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, smul_eq_mul, elemSym]
    by_cases hS : S.card < k + 2
    · have hrhs_eq : ∑ r ∈ Finset.range (k + 2), c r * (if S.card = r then 1 else 0) = c S.card := by
        rw [Finset.sum_eq_single S.card]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_range.mpr hS) h
      rw [hrhs_eq]
      have hpart1 :
          ∑ x ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ x * (Nat.choose (n - x) (k - x) : ℝ) *
              ((2 - (x : ℝ)) * if S.card = x then 1 else 0) =
          if S.card ≤ k then (-1 : ℝ) ^ S.card * (Nat.choose (n - S.card) (k - S.card) : ℝ) * (2 - (S.card : ℝ)) else 0 := by
        by_cases hSk : S.card ≤ k
        · rw [if_pos hSk, Finset.sum_eq_single S.card]
          · simp
          · intro x _ hx; simp [Ne.symm hx]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [if_neg hSk]
          apply Finset.sum_eq_zero; intro x hx
          have hxlt : x < k + 1 := Finset.mem_range.mp hx
          have hne : S.card ≠ x := by omega
          simp [hne]
      have hpart2 :
          ∑ x ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ x * (Nat.choose (n - x) (k - x) : ℝ) *
              (((x + 1 : ℕ) : ℝ) * if S.card = x + 1 then 1 else 0) =
          if 1 ≤ S.card then (-1 : ℝ) ^ (S.card - 1) * (Nat.choose (n - (S.card - 1)) (k - (S.card - 1)) : ℝ) * (S.card : ℝ) else 0 := by
        by_cases hS1 : 1 ≤ S.card
        · rw [if_pos hS1, Finset.sum_eq_single (S.card - 1)]
          · have hs : S.card - 1 + 1 = S.card := by omega
            simp [hs]
          · intro x _ hx
            have hne : S.card ≠ x + 1 := by omega
            simp [hne]
          · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
        · rw [if_neg hS1]
          apply Finset.sum_eq_zero; intro x _
          have hne : S.card ≠ x + 1 := by omega
          simp [hne]
      have hlhs_rw :
          ∑ x ∈ Finset.range (k + 1),
            (-1 : ℝ) ^ x * (Nat.choose (n - x) (k - x) : ℝ) *
              ((2 - (x : ℝ)) * (if S.card = x then 1 else 0) -
               ((x + 1 : ℕ) : ℝ) * (if S.card = x + 1 then 1 else 0)) =
          (if S.card ≤ k then (-1 : ℝ) ^ S.card * (Nat.choose (n - S.card) (k - S.card) : ℝ) * (2 - (S.card : ℝ)) else 0) -
          (if 1 ≤ S.card then (-1 : ℝ) ^ (S.card - 1) * (Nat.choose (n - (S.card - 1)) (k - (S.card - 1)) : ℝ) * (S.card : ℝ) else 0) := by
        rw [← hpart1, ← hpart2, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      dsimp only [c]
      rw [hlhs_rw]
    · -- S.card ≥ k + 2: both sides are 0
      have hrhs0 : ∑ r ∈ Finset.range (k + 2), c r * (if S.card = r then 1 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro r hr
        have hne : S.card ≠ r := by have := Finset.mem_range.mp hr; omega
        simp [hne]
      have hlhs0 : ∑ x ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ x * (Nat.choose (n - x) (k - x) : ℝ) *
            ((2 - (x : ℝ)) * (if S.card = x then 1 else 0) -
             ((x + 1 : ℕ) : ℝ) * (if S.card = x + 1 then 1 else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro x hx
        have hxlt : x < k + 1 := Finset.mem_range.mp hx
        have h1 : S.card ≠ x := by omega
        have h2 : S.card ≠ x + 1 := by omega
        simp [h1, h2]
      rw [hrhs0, hlhs0, mul_zero]
  -- Evaluate c 0, c 1, c 2 explicitly!
  have hc0 : c 0 = 1 := by
    dsimp only [c]
    have hnot10 : ¬ ((1 : ℕ) ≤ 0) := by omega
    simp only [Nat.zero_le, ↓reduceIte, pow_zero, Nat.sub_zero, Nat.cast_zero, sub_zero,
      one_mul, hnot10]
    field_simp
  have hchoose_id : k ≠ 0 →
      (n : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose n k : ℝ) := by
    intro hk0
    have hnat : n * Nat.choose (n - 1) (k - 1) = k * Nat.choose n k := by
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      simpa [mul_comm] using Nat.add_one_mul_choose_eq n' k'
    exact_mod_cast hnat
  have hc1 : c 1 = -(((n : ℝ) + (k : ℝ)) / (2 * (n : ℝ))) := by
    dsimp only [c]
    by_cases hk0 : k = 0
    · subst hk0
      norm_num
      have hne : (n : ℝ) ≠ 0 := by positivity
      field_simp
    · have h1k : 1 ≤ k := by omega
      simp only [h1k, ↓reduceIte, pow_one, Nat.cast_one, le_refl, Nat.sub_self, pow_zero,
        Nat.sub_zero, one_mul, mul_one]
      have hne : (n : ℝ) ≠ 0 := by positivity
      have hch : (Nat.choose (n - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose n k : ℝ) / (n : ℝ) := by
        have := hchoose_id hk0
        field_simp
        linarith
      rw [hch]
      field_simp
      ring
  have hc2 : 1 ≤ k → c 2 = (k : ℝ) / (n : ℝ) := by
    intro hk1
    dsimp only [c]
    have hch : (Nat.choose (n - 1) (k - 1) : ℝ) = (k : ℝ) * (Nat.choose n k : ℝ) / (n : ℝ) := by
      have := hchoose_id (by omega)
      field_simp
      linarith
    have h2_0 : (if 2 ≤ k then (-1 : ℝ) ^ 2 * (Nat.choose (n - 2) (k - 2) : ℝ) * (2 - (2 : ℝ)) else 0) = 0 := by
      split_ifs <;> ring
    have h12 : (1 : ℕ) ≤ 2 := by omega
    simp only [Nat.cast_ofNat]
    rw [h2_0, if_pos h12]
    norm_num
    rw [hch]
    have hne : (n : ℝ) ≠ 0 := by positivity
    field_simp
  -- Add corrective terms ∑_{r ∈ Ico 3 (k+2)} (-c r) • elemSym n r (all in InSACone n k!)
  let corr : Finset (Fin n) → ℝ := ∑ r ∈ Finset.Ico 3 (k + 2), (-c r) • elemSym n r
  have hcorr_mem : InSACone n k corr := by
    apply InSACone.sum; intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hr3, hrk⟩
    exact any_smul_elemSym_mem_SACone hr3 (by omega) (-c r)
  have hsum_mem : InSACone n k (base + corr) := InSACone.add hbase_mem hcorr_mem
  have hfinal : base + corr = elemSym n 0 - (((n : ℝ) + (k : ℝ)) / (2 * (n : ℝ))) • elemSym n 1 +
      ((k : ℝ) / (n : ℝ)) • elemSym n 2 := by
    rw [hbase_eq]
    dsimp only [corr]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.cast_zero, add_zero, zero_div, zero_smul, add_zero]
      have hico : Finset.Ico 3 2 = ∅ := by decide
      rw [hico, Finset.sum_empty, add_zero, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1]
      funext S; simp; ring
    · have hk1 : 1 ≤ k := by omega
      have hsplit : Finset.range (k + 2) = {0, 1, 2} ∪ Finset.Ico 3 (k + 2) := by
        ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_Ico]; omega
      have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Ico 3 (k + 2)) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr1
        rcases Finset.mem_Ico.mp hr2 with ⟨hr3, _⟩
        omega
      rw [hsplit, Finset.sum_union hdisj, add_assoc]
      have hcancel : (∑ r ∈ Finset.Ico 3 (k + 2), c r • elemSym n r) +
          (∑ r ∈ Finset.Ico 3 (k + 2), (-c r) • elemSym n r) = 0 := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_eq_zero; intro r _
        funext S; simp
      rw [hcancel, add_zero]
      have h012 : ∑ r ∈ ({0, 1, 2} : Finset ℕ), c r • elemSym n r =
          c 0 • elemSym n 0 + c 1 • elemSym n 1 + c 2 • elemSym n 2 := by
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        abel
      rw [h012, hc0, hc1, hc2 hk1]
      funext S; simp; ring
  rwa [hfinal] at hsum_mem

/-- Exact `(R1)` certificate in `InSACone n (n - 1)` for `yQuadExact n = e₀ - e₁ + e₂` (`n ≥ 3`). -/
lemma yQuadExact_R1_mem_SACone {n : ℕ} (hn : 3 ≤ n) :
    InSACone n (n - 1) (yQuadExact n) := by
  have hatom : InSACone n (n - 1) (saAtom (∅ : Finset (Fin n)) Finset.univ) :=
    InSACone.atom ∅ Finset.univ (Finset.disjoint_empty_left _) (by simp; omega)
  have hexp : saAtom (∅ : Finset (Fin n)) Finset.univ =
      ∑ r ∈ Finset.range (n + 1), (-1 : ℝ) ^ r • elemSym n r := by
    funext S
    simp only [saAtom, Finset.empty_subset, Finset.empty_union, Finset.subset_univ, and_self,
      ↓reduceIte, Finset.sdiff_empty, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, elemSym]
    rw [Finset.sum_eq_single S.card]
    · simp
    · intro r _ hr; simp [Ne.symm hr]
    · intro h
      have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
      exact absurd (Finset.mem_range.mpr (by omega)) h
  let corr : Finset (Fin n) → ℝ := ∑ r ∈ Finset.Ico 3 (n + 1), (-((-1 : ℝ) ^ r)) • elemSym n r
  have hcorr : InSACone n (n - 1) corr := by
    apply InSACone.sum; intro r hr
    rcases Finset.mem_Ico.mp hr with ⟨hr3, hrn⟩
    exact any_smul_elemSym_mem_SACone hr3 (by omega) _
  have hsum := InSACone.add hatom hcorr
  have hfinal : saAtom (∅ : Finset (Fin n)) Finset.univ + corr = yQuadExact n := by
    rw [hexp]
    dsimp only [corr]
    have hsplit : Finset.range (n + 1) = {0, 1, 2} ∪ Finset.Ico 3 (n + 1) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Ico]; omega
    have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Ico 3 (n + 1)) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr1
      rcases Finset.mem_Ico.mp hr2 with ⟨hr3, _⟩
      omega
    rw [hsplit, Finset.sum_union hdisj, add_assoc]
    have hcancel : (∑ r ∈ Finset.Ico 3 (n + 1), (-1 : ℝ) ^ r • elemSym n r) +
        (∑ r ∈ Finset.Ico 3 (n + 1), (-(-1 : ℝ) ^ r) • elemSym n r) = 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_eq_zero; intro r _
      funext S; simp
    rw [hcancel, add_zero]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    unfold yQuadExact
    funext S; simp; ring
  rwa [hfinal] at hsum

/-- Unified algebraic identity for `(R4_i)` of `y_t = e₀ - ((1+t)/2) e₁ + t e₂` at `η_t = (3-t)/2`:
`η_t e₀ - y_t - x_i = ((1-t)/2) p_{∅,{i}} + ((1-t)/2) ∑_{j≠i} p_{{j},∅}
  + (t/2) ∑_{j≠i} p_{{j},{i}} + (t/2) ∑_{j≠i} p_{{j},∅} (2 - e₁)`. -/
lemma unified_R4_identity {n : ℕ} (t : ℝ) (i : Fin n) :
    ((3 - t) / 2) • elemSym n 0 -
        (elemSym n 0 - ((1 + t) / 2) • elemSym n 1 + t • elemSym n 2) - singleVar n i =
      ((1 - t) / 2) • saAtom ∅ {i} +
      ((1 - t) / 2) • (∑ j ∈ Finset.univ.erase i, saAtom {j} ∅) +
      (t / 2) • (∑ j ∈ Finset.univ.erase i, saAtom {j} {i}) +
      (t / 2) • (∑ j ∈ Finset.univ.erase i, mulPoly (saAtom {j} ∅) (budgetSlack n)) := by
  -- Evaluate both sides cleanly at every subset S : Finset (Fin n)!
  have hatom_0i : saAtom (∅ : Finset (Fin n)) {i} = elemSym n 0 - singleVar n i := by
    funext S
    simp only [saAtom, Finset.empty_subset, Finset.empty_union, Finset.sdiff_empty, true_and,
      Pi.sub_apply, elemSym, singleVar]
    by_cases hS0 : S = ∅
    · subst hS0; simp
    · by_cases hSi : S = {i}
      · subst hSi; simp
      · have hnot : ¬ S ⊆ {i} := by
          intro hsub
          rcases Finset.subset_singleton_iff.mp hsub with h | h
          · exact hS0 h
          · exact hSi h
        have hSc : S.card ≠ 0 := fun h => hS0 (Finset.card_eq_zero.mp h)
        simp [hnot, hSc, hSi]
  have hatom_j0 : ∀ j : Fin n, saAtom ({j} : Finset (Fin n)) ∅ = singleVar n j := by
    intro j; funext S
    simp only [saAtom, Finset.union_empty, singleVar]
    by_cases hSj : S = {j}
    · subst hSj; simp
    · rw [if_neg hSj, if_neg]; rintro ⟨h1, h2⟩; exact hSj (Finset.Subset.antisymm h2 h1)
  have hatom_ji : ∀ j ∈ Finset.univ.erase i,
      saAtom ({j} : Finset (Fin n)) {i} = singleVar n j - monom {j, i} := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    funext S
    simp only [saAtom, Pi.sub_apply, singleVar, monom]
    by_cases hSj : S = {j}
    · subst hSj
      have hne : ({j} : Finset (Fin n)) ≠ {j, i} := by
        intro h
        have hi : i ∈ ({j} : Finset (Fin n)) := h ▸ (by simp)
        exact hji (Finset.mem_singleton.mp hi).symm
      simp [hne]
    · by_cases hSji : S = {j, i}
      · subst hSji
        have hsub1 : ({j} : Finset (Fin n)) ⊆ {j, i} := by simp
        have hsub2 : ({j, i} : Finset (Fin n)) ⊆ {j} ∪ {i} := by simp
        have hsdiff : (({j, i} : Finset (Fin n)) \ {j}).card = 1 := by
          have : ({j, i} : Finset (Fin n)) \ {j} = {i} := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h⟩
              · exact absurd rfl h
              · rfl
            · rintro rfl; exact ⟨Or.inr rfl, Ne.symm hji⟩
          rw [this]; simp
        rw [if_pos ⟨hsub1, hsub2⟩, hsdiff, if_neg hSj, if_pos rfl]
        norm_num
      · have hnot : ¬ ({j} ⊆ S ∧ S ⊆ {j} ∪ {i}) := by
          rintro ⟨h1, h2⟩
          have hjS : j ∈ S := Finset.singleton_subset_iff.mp h1
          by_cases hiS : i ∈ S
          · apply hSji
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hx; have := h2 hx; simpa using this
            · rintro (rfl | rfl) <;> assumption
          · apply hSj
            ext x; simp only [Finset.mem_singleton]
            constructor
            · intro hx
              have hx' := h2 hx
              simp only [Finset.mem_union, Finset.mem_singleton] at hx'
              exact hx'.resolve_right (fun h => hiS (h ▸ hx))
            · rintro rfl; exact hjS
        rw [if_neg hnot, if_neg hSj, if_neg hSji]
        ring
  have hbud_j : ∀ j : Fin n,
      mulPoly (saAtom ({j} : Finset (Fin n)) ∅) (budgetSlack n) =
        singleVar n j - ∑ u ∈ Finset.univ.erase j, monom {j, u} := by
    intro j
    rw [mulPoly_saAtom_budgetSlack (Finset.disjoint_empty_right {j}), hatom_j0]
    simp only [Finset.card_singleton, Nat.cast_one, Finset.union_empty]
    have hcompl : ({j} : Finset (Fin n))ᶜ = Finset.univ.erase j := by
      ext u; simp
    rw [hcompl]
    have hterm : ∀ u ∈ Finset.univ.erase j, saAtom (insert u {j}) ∅ = monom {j, u} := by
      intro u _
      have hpair : insert u ({j} : Finset (Fin n)) = {j, u} := by
        ext x; simp [or_comm]
      rw [hpair]
      funext S
      simp only [saAtom, Finset.union_empty, monom]
      by_cases hS : S = {j, u}
      · subst hS; simp
      · rw [if_neg hS, if_neg]; rintro ⟨h1, h2⟩; exact hS (Finset.Subset.antisymm h2 h1)
    rw [Finset.sum_congr rfl hterm]
    funext S; simp; ring
  -- Now substitute and compare at each S : Finset (Fin n)!
  rw [hatom_0i]
  have hsum_j0 : ∑ j ∈ Finset.univ.erase i, saAtom ({j} : Finset (Fin n)) ∅ =
      elemSym n 1 - singleVar n i := by
    rw [elemSym_one_eq_sum_singleVar, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp_rw [hatom_j0]
    funext S; simp
  have hsum_ji : ∑ j ∈ Finset.univ.erase i, saAtom ({j} : Finset (Fin n)) {i} =
      (elemSym n 1 - singleVar n i) - ∑ j ∈ Finset.univ.erase i, monom {j, i} := by
    rw [Finset.sum_congr rfl hatom_ji, Finset.sum_sub_distrib]
    congr 1
    rw [← hsum_j0]
    exact Finset.sum_congr rfl fun j _ => (hatom_j0 j).symm
  have hsum_bud : ∑ j ∈ Finset.univ.erase i, mulPoly (saAtom ({j} : Finset (Fin n)) ∅) (budgetSlack n) =
      (elemSym n 1 - singleVar n i) -
        ∑ j ∈ Finset.univ.erase i, ∑ u ∈ Finset.univ.erase j, monom {j, u} := by
    simp_rw [hbud_j]
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [← hsum_j0]
    exact Finset.sum_congr rfl fun j _ => (hatom_j0 j).symm
  -- Key pair-counting identity:
  -- (∑_{j ≠ i} monom {j, i}) + (∑_{j ≠ i} ∑_{u ≠ j} monom {j, u}) = 2 • elemSym n 2!
  have hpair_sum :
      (∑ j ∈ Finset.univ.erase i, monom {j, i}) +
        (∑ j ∈ Finset.univ.erase i, ∑ u ∈ Finset.univ.erase j, monom {j, u}) =
      (2 : ℝ) • elemSym n 2 := by
    funext S
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, monom, elemSym]
    by_cases hS2 : S.card = 2
    · rw [if_pos hS2, mul_one]
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS2
      -- Count how many times {a, b} is hit:
      -- If i ∈ {a, b}, say a = i (or b = i):
      --   First sum hits once (j = other). Second sum hits once (j = other, u = i). Total = 2!
      -- If i ∉ {a, b}:
      --   First sum hits 0 times. Second sum hits twice ((j=a,u=b) and (j=b,u=a)). Total = 2!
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
          · intro j hj hjb
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            simp [hji, hjb]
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
            · intro j hj hja
              have hji : j ≠ i := Finset.ne_of_mem_erase hj
              simp [hji, hja]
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
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        rw [if_neg]; intro hEq
        exact hS2 (by rw [hEq, Finset.card_pair hji])
      have hs2 : ∑ j ∈ Finset.univ.erase i, ∑ u ∈ Finset.univ.erase j,
          (if S = {j, u} then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        apply Finset.sum_eq_zero; intro u hu
        have huj : j ≠ u := (Finset.ne_of_mem_erase hu).symm
        rw [if_neg]; intro hEq
        exact hS2 (by rw [hEq, Finset.card_pair huj])
      rw [hs1, hs2, add_zero]
  rw [hsum_j0, hsum_ji, hsum_bud]
  funext S
  have hpS := congrFun hpair_sum S
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpS ⊢
  have hmul : (t / 2) * ((∑ j ∈ Finset.univ.erase i, monom {j, i}) S +
      (∑ j ∈ Finset.univ.erase i, ∑ u ∈ Finset.univ.erase j, monom {j, u}) S) =
      t * elemSym n 2 S := by
    rw [hpS]; ring
  linarith

/-- Primal membership `saOptValue n k ∈ saLevelsN2 n k` for every `n ≥ 3` and `k ≤ n - 1`. -/
lemma saOptValue_mem_saLevels {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n - 1) :
    saOptValue n k ∈ saLevelsN2 n k := by
  by_cases hkn : k ≤ n - 2
  · -- Case k ≤ n - 2: t = k / n, η = (3*n - k)/(2*n) = (3 - t)/2
    have hopt : saOptValue n k = (3 * (n : ℝ) - (k : ℝ)) / (2 * (n : ℝ)) := by
      simp [saOptValue, hkn]
    rw [hopt]
    let t : ℝ := (k : ℝ) / (n : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      dsimp only [t]
      rw [div_le_one (by positivity)]
      exact_mod_cast (by omega : k ≤ n)
    let y : Finset (Fin n) → ℝ :=
      elemSym n 0 - ((1 + t) / 2) • elemSym n 1 + t • elemSym n 2
    have hy_eq : y = elemSym n 0 - (((n : ℝ) + (k : ℝ)) / (2 * (n : ℝ))) • elemSym n 1 +
        ((k : ℝ) / (n : ℝ)) • elemSym n 2 := by
      dsimp only [y, t]
      have hne : (n : ℝ) ≠ 0 := by positivity
      have h1 : (1 + (k : ℝ) / (n : ℝ)) / 2 = ((n : ℝ) + (k : ℝ)) / (2 * (n : ℝ)) := by
        field_simp
      rw [h1]
    have hη_eq : (3 * (n : ℝ) - (k : ℝ)) / (2 * (n : ℝ)) = (3 - t) / 2 := by
      dsimp only [t]
      have hne : (n : ℝ) ≠ 0 := by positivity
      field_simp
    refine ⟨y, ?_, ?_, ?_, ?_⟩
    · -- Degree ≤ k + 1
      by_cases hk0 : k = 0
      · subst hk0
        have hy0 : y = elemSym n 0 - (1 / 2 : ℝ) • elemSym n 1 := by
          dsimp only [y, t]; funext S; simp
        rw [hy0]
        exact hasDegLe_sub (hasDegLe_elemSym (by omega)) (hasDegLe_smul (hasDegLe_elemSym (by omega)))
      · exact hasDegLe_add
          (hasDegLe_sub (hasDegLe_elemSym (by omega)) (hasDegLe_smul (hasDegLe_elemSym (by omega))))
          (hasDegLe_smul (hasDegLe_elemSym (by omega)))
    · -- (R1)
      rw [hy_eq]; exact yOpt_R1_mem_SACone hn hkn
    · -- (R2): y - (e₀ - e₁) = ((1 - t)/2) e₁ + t e₂
      have hR2_eq : y - (elemSym n 0 - elemSym n 1) =
          ((1 - t) / 2) • elemSym n 1 + t • elemSym n 2 := by
        dsimp only [y]; funext S; simp; ring
      rw [hR2_eq]
      apply InSACone.add
      · exact InSACone.smul (by linarith) (elemSym_mem_SACone (by omega))
      · by_cases hk0 : k = 0
        · subst hk0; simp only [t, Nat.cast_zero, zero_div, zero_smul]; exact InSACone.zero
        · exact InSACone.smul ht0 (elemSym_mem_SACone (by omega))
    · -- (R4_i)
      intro i
      rw [hη_eq, unified_R4_identity t i]
      apply InSACone.add
      · apply InSACone.add
        · apply InSACone.add
          · exact InSACone.smul (by linarith)
              (InSACone.atom ∅ {i} (Finset.disjoint_empty_left _) (by simp))
          · apply InSACone.smul (by linarith)
            apply InSACone.sum; intro j _
            exact InSACone.atom {j} ∅ (Finset.disjoint_empty_right _) (by simp)
        · by_cases hk0 : k = 0
          · subst hk0; simp only [t, Nat.cast_zero, zero_div, zero_smul]; exact InSACone.zero
          · apply InSACone.smul (by linarith)
            apply InSACone.sum; intro j hj
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            exact InSACone.atom {j} {i} (Finset.disjoint_singleton.mpr hji) (by simp; omega)
      · by_cases hk0 : k = 0
        · subst hk0; simp only [t, Nat.cast_zero, zero_div, zero_smul]; exact InSACone.zero
        · apply InSACone.smul (by linarith)
          apply InSACone.sum; intro j _
          exact InSACone.budget {j} ∅ (Finset.disjoint_empty_right _) (by simp; omega)
  · -- Case k = n - 1: t = 1, η = 1, y = yQuadExact n
    have hkeq : k = n - 1 := by omega
    subst hkeq
    have hopt : saOptValue n (n - 1) = 1 := by
      simp [saOptValue, show ¬ n - 1 ≤ n - 2 by omega]
    rw [hopt]
    refine ⟨yQuadExact n, ?_, yQuadExact_R1_mem_SACone hn, ?_, ?_⟩
    · unfold yQuadExact
      exact hasDegLe_add
        (hasDegLe_sub (hasDegLe_elemSym (by omega)) (hasDegLe_elemSym (by omega)))
        (hasDegLe_elemSym (by omega))
    · have hR2_eq : yQuadExact n - (elemSym n 0 - elemSym n 1) = elemSym n 2 := by
        unfold yQuadExact; funext S; simp
      rw [hR2_eq]
      exact elemSym_mem_SACone (by omega)
    · intro i
      have hR4_eq : (1 : ℝ) • elemSym n 0 - yQuadExact n - singleVar n i =
          ((3 - (1 : ℝ)) / 2) • elemSym n 0 -
            (elemSym n 0 - ((1 + (1 : ℝ)) / 2) • elemSym n 1 + (1 : ℝ) • elemSym n 2) - singleVar n i := by
        unfold yQuadExact; funext S; simp; ring
      rw [hR4_eq, unified_R4_identity 1 i]
      have hzero : (1 - (1 : ℝ)) / 2 = 0 := by norm_num
      simp only [hzero, zero_smul, zero_add]
      apply InSACone.add
      · apply InSACone.smul (by norm_num)
        apply InSACone.sum; intro j hj
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        exact InSACone.atom {j} {i} (Finset.disjoint_singleton.mpr hji) (by simp; omega)
      · apply InSACone.smul (by norm_num)
        apply InSACone.sum; intro j _
        exact InSACone.budget {j} ∅ (Finset.disjoint_empty_right _) (by simp; omega)

/-- Assembled Part II of `Challenge.sherali_adams_lasserre_budgeted_aro`. -/
theorem part2_sherali_adams_linear_rank :
    ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, k ≤ n - 1 →
      sInf (saLevelsN2 n k) = saOptValue n k ∧
      saOptValue n k ∈ saLevelsN2 n k ∧
      (sInf (saLevelsN2 n k) = 1 ↔ k = n - 1) := by
  intro n hn k hk
  have hmem : saOptValue n k ∈ saLevelsN2 n k := saOptValue_mem_saLevels hn hk
  have hlb : ∀ η ∈ saLevelsN2 n k, saOptValue n k ≤ η := by
    intro η hη
    by_cases hkn : k ≤ n - 2
    · rw [saOptValue, if_pos hkn]
      exact saLevels_lower_of_le hn hkn hη
    · rw [saOptValue, if_neg hkn]
      exact saLevels_ge_one (by omega) hη
  have hinf : sInf (saLevelsN2 n k) = saOptValue n k :=
    le_antisymm (csInf_le ⟨saOptValue n k, fun _ h => hlb _ h⟩ hmem)
      (le_csInf ⟨saOptValue n k, hmem⟩ hlb)
  refine ⟨hinf, hmem, ?_⟩
  rw [hinf]
  constructor
  · intro heq
    by_contra hne
    have hkn : k ≤ n - 2 := by omega
    rw [saOptValue, if_pos hkn] at heq
    have h1 : (n : ℝ) < 3 * (n : ℝ) - (k : ℝ) := by
      have : (k : ℝ) < 2 * (n : ℝ) := by
        have hnat : k < 2 * n := by omega
        exact_mod_cast hnat
      linarith
    have h2 : (2 : ℝ) * (n : ℝ) < 3 * (n : ℝ) - (k : ℝ) := by
      have hnat : k < n := by omega
      have hkr : (k : ℝ) < (n : ℝ) := by exact_mod_cast hnat
      linarith
    have hgt : (1 : ℝ) < (3 * (n : ℝ) - (k : ℝ)) / (2 * (n : ℝ)) := by
      rw [one_lt_div (by positivity)]
      exact h2
    linarith
  · intro hkeq
    subst hkeq
    simp [saOptValue, show ¬ n - 1 ≤ n - 2 by omega]

end Solution.SheraliAdamsBarrier
