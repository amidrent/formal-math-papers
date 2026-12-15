import Robust.Hierarchy.Challenge
import Robust.Hierarchy.Solution.PolyAlgebra
import Robust.Hierarchy.Solution.SheraliAdamsBarrier
import Robust.Hierarchy.Solution.LasserreSeparation

/-!
# Target Proof Assembly & Part I Proof for Track 1 Discovery 5 (`t1-sherali-adams-lasserre-budget`)

Proves Part I (exact ARO = `1`, exact LDR = `3/2`, vertex-exact quadratic rule `yQuadExact n`)
and assembles all four modular components (`PolyAlgebra`, `SheraliAdamsBarrier`,
`LasserreSeparation`, and Part I) into the locked `Challenge.sherali_adams_lasserre_budgeted_aro`
specification with zero `sorry` and standard Lean axioms only
(`{propext, Classical.choice, Quot.sound}`).
-/

noncomputable section

open scoped BigOperators
open Challenge Finset Solution.PolyAlgebra

namespace Solution

private lemma zero_mem_budgetedPolytope (n : ℕ) : (0 : Fin n → ℝ) ∈ budgetedPolytope n 2 := by
  refine ⟨fun _ => ⟨le_rfl, zero_le_one⟩, ?_⟩
  simp

private lemma unit_mem_budgetedPolytope {n : ℕ} (i : Fin n) :
    (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ budgetedPolytope n 2 := by
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_apply]

private lemma pair_mem_budgetedPolytope {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin n → ℝ) ∈ budgetedPolytope n 2 := by
  refine ⟨fun l => ?_, ?_⟩
  · by_cases hli : l = i
    · subst hli; simp [Pi.single_eq_of_ne hij]
    · by_cases hlj : l = j
      · subst hlj; simp [Pi.single_eq_of_ne (Ne.symm hij)]
      · simp [Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj]
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Pi.single_apply, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    norm_num

/-- Part I.a: Exact two-stage ARO optimum on continuous `U_{n,2}` equals `1`. -/
lemma aro_exact (n : ℕ) (hn : 2 ≤ n) :
    sInf (aroLevelsN2 n) = 1 ∧ (1 : ℝ) ∈ aroLevelsN2 n := by
  have hmem : (1 : ℝ) ∈ aroLevelsN2 n := by
    intro ξ hξ
    refine ⟨max 0 (1 - ∑ i : Fin n, ξ i), le_max_left _ _, le_max_right _ _, fun i => ?_⟩
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, ξ j :=
      Finset.sum_nonneg fun j _ => (hξ.1 j).1
    have htot : ∑ j : Fin n, ξ j = ξ i + ∑ j ∈ Finset.univ.erase i, ξ j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hi1 : ξ i ≤ 1 := (hξ.1 i).2
    rcases le_total 0 (1 - ∑ j : Fin n, ξ j) with hle | hge
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hge]; linarith
  have hlb : ∀ η ∈ aroLevelsN2 n, (1 : ℝ) ≤ η := by
    intro η hη
    obtain ⟨y, _, hy2, hy4⟩ := hη 0 (zero_mem_budgetedPolytope n)
    have h4 := hy4 ⟨0, by omega⟩
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero, add_zero] at hy2 h4
    linarith
  exact ⟨le_antisymm (csInf_le ⟨1, fun _ h => hlb _ h⟩ hmem) (le_csInf ⟨1, hmem⟩ hlb), hmem⟩

/-- Part I.b: Exact LDR optimum on continuous `U_{n,2}` equals `3/2`. -/
lemma ldr_exact (n : ℕ) (hn : 2 ≤ n) :
    sInf (ldrLevelsN2 n) = 3 / 2 ∧ (3 / 2 : ℝ) ∈ ldrLevelsN2 n := by
  have hmem : (3 / 2 : ℝ) ∈ ldrLevelsN2 n := by
    refine ⟨1, fun _ => -(1 / 2 : ℝ), fun ξ hξ => ?_⟩
    have hsum : ∑ i : Fin n, (-(1 / 2 : ℝ)) * ξ i = -(1 / 2 : ℝ) * ∑ i : Fin n, ξ i := by
      rw [← Finset.mul_sum]
    rw [hsum]
    have hs0 : 0 ≤ ∑ i : Fin n, ξ i := Finset.sum_nonneg fun i _ => (hξ.1 i).1
    have hs2 : ∑ i : Fin n, ξ i ≤ 2 := hξ.2
    refine ⟨by linarith, by linarith, fun i => ?_⟩
    have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, ξ j :=
      Finset.sum_nonneg fun j _ => (hξ.1 j).1
    have htot : ∑ j : Fin n, ξ j = ξ i + ∑ j ∈ Finset.univ.erase i, ξ j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hi1 : ξ i ≤ 1 := (hξ.1 i).2
    linarith
  have hlb : ∀ η ∈ ldrLevelsN2 n, (3 / 2 : ℝ) ≤ η := by
    intro η ⟨a, b, hfeas⟩
    have h0 := (hfeas 0 (zero_mem_budgetedPolytope n)).2.1
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, sub_zero] at h0
    have hpair : ∀ i j : Fin n, i ≠ j → 0 ≤ a + b i + b j := by
      intro i j hij
      have hp := (hfeas _ (pair_mem_budgetedPolytope hij)).1
      have hsum_ij : ∑ l : Fin n, b l * ((Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ) : Fin n → ℝ) l) = b i + b j := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite,
          mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hsum_ij] at hp
      linarith
    have hunit : ∀ i : Fin n, a + b i + 1 ≤ η := by
      intro i
      have hu := (hfeas _ (unit_mem_budgetedPolytope i)).2.2 i
      have hsum_i : ∑ l : Fin n, b l * ((Pi.single i (1 : ℝ) : Fin n → ℝ) l) = b i := by
        simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hsum_i] at hu
      simp only [Pi.single_eq_same] at hu
      exact hu
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := by simp [i0, i1]
    have h1 := hpair i0 i1 hne
    have hu0 := hunit i0
    have hu1 := hunit i1
    linarith
  exact ⟨le_antisymm (csInf_le ⟨3 / 2, fun _ h => hlb _ h⟩ hmem) (le_csInf ⟨3 / 2, hmem⟩ hlb), hmem⟩

/-- Part I.c: `yQuadExact n = 1 - e₁ + e₂` attains level `1` on every extreme point of `U_{n,2}`. -/
lemma evalPoly_yQuadExact_on_vertex {n : ℕ} {ξ : Fin n → ℝ}
    (hξ : ξ ∈ budgetedVertices n 2) :
    lpN2FeasibleAt n ξ (evalPoly (yQuadExact n) ξ) 1 := by
  rcases hξ with ⟨hbool, hsum⟩
  classical
  let T : Finset (Fin n) := Finset.univ.filter (fun i => ξ i = 1)
  have hξ_eq : ∀ i : Fin n, ξ i = if i ∈ T then 1 else 0 := by
    intro i
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hbool i with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have hsum_eq : ∑ i : Fin n, ξ i = (T.card : ℝ) := by
    simp_rw [hξ_eq]
    simp
  have hTcard : T.card ≤ 2 := by
    rw [hsum_eq] at hsum
    exact_mod_cast hsum
  have hprod : ∀ S : Finset (Fin n), (∏ i ∈ S, ξ i) = if S ⊆ T then 1 else 0 := by
    intro S
    by_cases hST : S ⊆ T
    · rw [if_pos hST]
      apply Finset.prod_eq_one; intro i hi
      rw [hξ_eq i, if_pos (hST hi)]
    · rw [if_neg hST]
      obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.mp hST
      exact Finset.prod_eq_zero hiS (by rw [hξ_eq i, if_neg hiT])
  have heval_r : ∀ r : ℕ, evalPoly (elemSym n r) ξ = (Nat.choose T.card r : ℝ) := by
    intro r
    unfold evalPoly elemSym
    simp_rw [hprod]
    have hfilt : ∑ S : Finset (Fin n), (if S.card = r then (1 : ℝ) else 0) * (if S ⊆ T then 1 else 0) =
        ((T.powersetCard r).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      symm
      rw [← Finset.sum_subset (Finset.subset_univ (T.powersetCard r))]
      · apply Finset.sum_congr rfl; intro S hS
        obtain ⟨hST, hSr⟩ := Finset.mem_powersetCard.mp hS
        simp [hST, hSr]
      · intro S _ hS
        rw [Finset.mem_powersetCard] at hS
        by_cases hSr : S.card = r
        · have hnot : ¬ S ⊆ T := fun h => hS ⟨h, hSr⟩
          simp [hSr, hnot]
        · simp [hSr]
    rw [hfilt, Finset.card_powersetCard]
  have hy_val : evalPoly (yQuadExact n) ξ =
      (Nat.choose T.card 0 : ℝ) - (Nat.choose T.card 1 : ℝ) + (Nat.choose T.card 2 : ℝ) := by
    rw [← dotPoly_deltaMoment]
    unfold yQuadExact
    rw [dotPoly_add_right, dotPoly_sub_right, dotPoly_deltaMoment, dotPoly_deltaMoment,
        dotPoly_deltaMoment, heval_r 0, heval_r 1, heval_r 2]
  unfold lpN2FeasibleAt
  rw [hy_val, hsum_eq]
  have hcases : T.card = 0 ∨ T.card = 1 ∨ T.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · rw [h0]
    refine ⟨by norm_num, by norm_num, fun i => ?_⟩
    have hi : i ∉ T := by rw [Finset.card_eq_zero.mp h0]; simp
    rw [hξ_eq i, if_neg hi]; norm_num
  · rw [h1]
    refine ⟨by norm_num, by norm_num, fun i => ?_⟩
    rw [hξ_eq i]; split_ifs <;> norm_num
  · rw [h2]
    refine ⟨by norm_num, by norm_num, fun i => ?_⟩
    rw [hξ_eq i]; split_ifs <;> norm_num

/-- Assembled Part I of `Challenge.sherali_adams_lasserre_budgeted_aro`. -/
theorem part1_aro_ldr_and_vertex_qdr :
    ∀ n : ℕ, 2 ≤ n →
      (sInf (aroLevelsN2 n) = 1 ∧ (1 : ℝ) ∈ aroLevelsN2 n) ∧
      (sInf (ldrLevelsN2 n) = 3 / 2 ∧ (3 / 2 : ℝ) ∈ ldrLevelsN2 n) ∧
      (∀ ξ ∈ budgetedVertices n 2, lpN2FeasibleAt n ξ (evalPoly (yQuadExact n) ξ) 1) := by
  intro n hn
  exact ⟨aro_exact n hn, ldr_exact n hn, fun _ hξ => evalPoly_yQuadExact_on_vertex hξ⟩

/-- Verified proof of `Challenge.sherali_adams_lasserre_budgeted_aro` establishing:
1. Exact ARO (`1`) vs. LDR (`3/2`) separation and vertex-exact QDR on `U_{n,2}` (`∀ n ≥ 2`),
2. Exact closed-form Sherali–Adams value `saOptValue n k = (3n - k)/(2n)` (`k ≤ n - 2`)
   and exact linear collapse rank `n - 1 = Θ(n)` across arbitrary polynomial degree (`∀ n ≥ 3`),
3. Exact Lasserre level-2 barrier `10/9` on quadratic decision rules (`∀ n ≥ 4`),
4. Exact constant-rank Lasserre level-3 collapse `1 = V*_ARO` (`∀ n ≥ 3`). -/
theorem sherali_adams_lasserre_budgeted_aro :
    Challenge.sherali_adams_lasserre_budgeted_aro :=
  ⟨part1_aro_ldr_and_vertex_qdr,
   Solution.SheraliAdamsBarrier.part2_sherali_adams_linear_rank,
   Solution.LasserreSeparation.part3_lasserre_level2_barrier,
   Solution.LasserreSeparation.part4_lasserre_level3_collapse⟩

end Solution
