import WOWII402.Challenge
import WOWII402.Solution.Helper

/-!
# Main Disproof of Written on the Wall II — Conjecture 402

Proves `Challenge.wowii_conj402_disproof` (both the exact negation of WOWII Conjecture 402
witnessed at `n = 13` and the infinite unbounded-gap family `n = 4m + 5` for all `m ≥ 2`).
-/

namespace Solution.Main

open SimpleGraph Challenge Solution.Helper

/-- For every `m ≥ 2`, `windmillGraph m` on `4m + 5` vertices has conjectured RHS `≤ 4`
while `γ_2(windmillGraph m) ≥ m + 3`, violating WOWII Conjecture 402 by margin `≥ m - 1`. -/
lemma windmillGraph_violates_402 (m : ℕ) (hm : 2 ≤ m) :
    let G := windmillGraph m
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
    2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card +
      (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card +
      totalDominationNumber G) + (m - 2) < kDominationNumber G 2 := by
  intro G Ad AD
  have hiso : (Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card = 0 :=
    isolates_Ad_eq_zero m (by omega)
  have hone : (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card = 0 :=
    one_neighbor_AD_eq_zero m (by omega)
  have hgt : totalDominationNumber G ≤ 2 := totalDominationNumber_le_two m
  have hg2 : m + 3 ≤ kDominationNumber G 2 := kDominationNumber_ge m hm
  omega

/-- Complete formal disproof of WOWII Conjecture 402 with unbounded violation gap. -/
theorem wowii_conj402_disproof : Challenge.wowii_conj402_disproof := by
  constructor
  · intro hall
    have h13 := @hall 13 (windmillGraph 2) (instDecidableWindmillGraphAdj 2)
      (windmillGraph_connected 2) (by omega)
    have hviol := windmillGraph_violates_402 2 (by omega)
    unfold WOWII402Holds at h13
    dsimp only at h13 hviol
    exact Nat.not_le_of_lt (by simpa using hviol) h13
  · intro gap
    refine ⟨4 * (gap + 2) + 5, windmillGraph (gap + 2), instDecidableWindmillGraphAdj (gap + 2),
      windmillGraph_connected (gap + 2), by omega, ?_⟩
    have hviol := windmillGraph_violates_402 (gap + 2) (by omega)
    simpa using hviol

end Solution.Main
