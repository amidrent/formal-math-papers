import WOWII137.Challenge
import WOWII137.Solution.Helper
import Mathlib.Tactic.Linarith

/-!
# Main Proof of Written on the Wall II — Conjecture 137

Combines Seinsche's Theorem (`seinsche_cograph_disconnected`) with the path-cover lower bounds
and induced-path lower bounds from `Solution.Helper` to resolve WOWII Conjecture 137 for all
finite nontrivial simple connected graphs.
-/

namespace Solution.Main

open SimpleGraph Challenge Solution.Helper

/-- If `G` is connected on a nontrivial finite vertex set and `P₄`-free, then `p(Gᶜ) ≥ 2`. -/
lemma two_le_compl_pathCover_of_p4_free {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hG : G.Connected) (hnoP4 : ¬ HasInducedP4 G) :
    2 ≤ pathCoverNumber Gᶜ := by
  have hcard : 2 ≤ Fintype.card α := Fintype.one_lt_card
  have hdisc := seinsche_cograph_disconnected (Fintype.card α) hcard rfl G hnoP4
  rcases hdisc with hnotG | hnotGc
  · exact absurd hG hnotG
  · exact two_le_pathCoverNumber_of_not_connected Gᶜ hnotGc

/-- Complete resolution of WOWII Conjecture 137 matching `Challenge.wowii_conj137` with zero drift. -/
theorem wowii_conj137 : Challenge.wowii_conj137 := by
  intro α _ _ _ G hG
  by_cases hP4 : HasInducedP4 G
  · have hpath4 : (4 : ℝ) ≤ (path G : ℝ) := by
      exact_mod_cast four_le_path_of_hasInducedP4 G hP4
    have hp1 : (1 : ℝ) ≤ (pathCoverNumber Gᶜ : ℝ) := by
      exact_mod_cast one_le_pathCoverNumber Gᶜ
    have hdiv : (4 : ℝ) / (pathCoverNumber Gᶜ : ℝ) ≤ 4 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (pathCoverNumber Gᶜ : ℝ))]
      linarith
    linarith
  · have hpath2 : (2 : ℝ) ≤ (path G : ℝ) := by
      exact_mod_cast two_le_path_of_connected G hG
    have hp2 : (2 : ℝ) ≤ (pathCoverNumber Gᶜ : ℝ) := by
      exact_mod_cast two_le_compl_pathCover_of_p4_free G hG hP4
    have hdiv : (4 : ℝ) / (pathCoverNumber Gᶜ : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < (pathCoverNumber Gᶜ : ℝ))]
      linarith
    linarith

end Solution.Main
