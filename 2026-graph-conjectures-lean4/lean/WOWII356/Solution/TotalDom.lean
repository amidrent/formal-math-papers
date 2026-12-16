import WOWII356.Challenge
import WOWII356.Solution.TreeGeometry
import Mathlib.Tactic.SplitIfs

/-!
# Diametral-Path Total Domination Lower Bound (Subtrack B — WOWII Conjecture 356)

Proves the Diametral-Path Total Domination Lemma:
For every finite tree `T` on `n > 2` vertices:
  `T.diam + 1 ≤ 2 * totalDominationNumber T`.

Proof:
  Take a diametral path `p` of length `D = T.diam` (`D + 1` vertices in `p.support.toFinset`).
  By `tree_proj`:
    - any vertex `w ∉ p.support` has at most 1 neighbor on `p` (namely its unique projection `m`);
    - any vertex `w = p.getVert i ∈ p.support` has at most 2 neighbors on `p` (namely `i - 1` and `i + 1`).
  Since every vertex on `p` must be adjacent to some vertex of any total dominating set `Dset`,
  double counting yields `D + 1 ≤ ∑ w ∈ Dset, |(p.support.toFinset).filter (T.Adj w)| ≤ 2 * Dset.card`.
-/

namespace Solution.TotalDom

open SimpleGraph Challenge Solution.TreeGeometry

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Every vertex `w : α` in a tree `T` has at most 2 neighbors on any path `p : T.Walk a b`. -/
lemma card_neighbors_on_path_le_two {T : SimpleGraph α} [DecidableRel T.Adj]
    (hT : T.IsTree) {a b : α} {p : T.Walk a b} (hp : p.IsPath) (w : α) :
    (p.support.toFinset.filter (fun y => T.Adj y w)).card ≤ 2 := by
  by_cases hw : w ∈ p.support
  · obtain ⟨i, hi, rfl⟩ := exists_getVert_of_mem_support p hw
    have hsub : p.support.toFinset.filter (fun y => T.Adj y (p.getVert i)) ⊆
        ({p.getVert (i - 1), p.getVert (i + 1)} : Finset α) := by
      intro y hy
      rw [Finset.mem_filter, List.mem_toFinset] at hy
      obtain ⟨j, hj, rfl⟩ := exists_getVert_of_mem_support p hy.1
      have hd1 : T.dist (p.getVert j) (p.getVert i) = 1 := by
        have hed : T.edist (p.getVert j) (p.getVert i) = 1 := edist_eq_one_iff_adj.mpr hy.2
        have hc : (T.dist (p.getVert j) (p.getVert i) : ℕ∞) = 1 := by
          rw [(hT.connected _ _).coe_dist_eq_edist, hed]
        exact_mod_cast hc
      have hdist : T.dist (p.getVert j) (p.getVert i) = if j ≤ i then i - j else j - i := by
        split_ifs with hji
        · exact dist_getVert_of_isPath hT p hp hji hi
        · rw [SimpleGraph.dist_comm]
          exact dist_getVert_of_isPath hT p hp (by omega) hj
      have hor : j = i - 1 ∨ j = i + 1 := by
        split_ifs at hdist with hji <;> omega
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hor with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  · obtain ⟨m, hm, -, hproj⟩ := tree_proj hT hp w
    have hmw_pos : 0 < T.dist m w := by
      apply (hT.connected m w).pos_dist_of_ne
      intro heq; rw [← heq] at hw; exact hw hm
    have hsub : p.support.toFinset.filter (fun y => T.Adj y w) ⊆ {m} := by
      intro y hy
      rw [Finset.mem_filter, List.mem_toFinset] at hy
      rw [Finset.mem_singleton]
      have hd1 : T.dist y w = 1 := by
        have hed : T.edist y w = 1 := edist_eq_one_iff_adj.mpr hy.2
        have hc : (T.dist y w : ℕ∞) = 1 := by
          rw [(hT.connected _ _).coe_dist_eq_edist, hed]
        exact_mod_cast hc
      have hp_eq := hproj y hy.1
      have hdy0 : T.dist y m = 0 := by omega
      exact (hT.connected.dist_eq_zero_iff).mp hdy0
    exact le_trans (Finset.card_le_card hsub) (by simp)

/-- In any nontrivial connected graph, `Finset.univ` is a total dominating set. -/
lemma univ_isTotalDominating {T : SimpleGraph α} (hconn : T.Connected) (hn : 2 < Fintype.card α) :
    IsTotalDominating T (Finset.univ : Finset α) := by
  intro v
  have hne : ∃ u : α, u ≠ v := by
    have herase : 0 < ((Finset.univ : Finset α).erase v).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp herase
    exact ⟨u, (Finset.mem_erase.mp hu).1⟩
  obtain ⟨u, huv⟩ := hne
  obtain ⟨p⟩ := hconn v u
  have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne huv.symm
  exact ⟨p.snd, Finset.mem_coe.mpr (Finset.mem_univ _), p.adj_snd hnotnil⟩

/-- Diametral-Path Total Domination Lower Bound:
    for every finite tree `T` with `2 < Fintype.card α`,
      `T.diam + 1 ≤ 2 * totalDominationNumber T`. -/
theorem diam_add_one_le_two_mul_totalDom {T : SimpleGraph α} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card α) :
    T.diam + 1 ≤ 2 * totalDominationNumber T := by
  have : Nonempty α := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := exists_diam_pair hT.connected
  set p := uniquePath hT a b
  have hp : p.IsPath := uniquePath_isPath hT a b
  have hplen : p.length = T.diam := by rw [uniquePath_length_eq_dist, hab]
  have hp_card : p.support.toFinset.card = T.diam + 1 := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hplen]
  have hnonempty : {n | ∃ D : Finset α, IsTotalNDominatingSet T n D}.Nonempty :=
    ⟨Fintype.card α, Finset.univ, univ_isTotalDominating hT.connected hn, Finset.card_univ⟩
  obtain ⟨D, hD⟩ := Nat.sInf_mem hnonempty
  change T.diam + 1 ≤ 2 * sInf {n | ∃ D : Finset α, IsTotalNDominatingSet T n D}
  rw [← hD.card_eq]
  have hcov : p.support.toFinset ⊆ D.biUnion (fun w => p.support.toFinset.filter (fun y => T.Adj y w)) := by
    intro y hy
    obtain ⟨w, hwD, hadj⟩ := hD.isTotalDominating y
    rw [Finset.mem_biUnion]
    exact ⟨w, Finset.mem_coe.mp hwD, Finset.mem_filter.mpr ⟨hy, hadj⟩⟩
  calc
    T.diam + 1 = p.support.toFinset.card := hp_card.symm
    _ ≤ (D.biUnion (fun w => p.support.toFinset.filter (fun y => T.Adj y w))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ w ∈ D, (p.support.toFinset.filter (fun y => T.Adj y w)).card := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ D, 2 := Finset.sum_le_sum (fun w _ => card_neighbors_on_path_le_two hT hp w)
    _ = 2 * D.card := by simp [mul_comm]

end Solution.TotalDom
