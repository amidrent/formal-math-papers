import WOWII402.Challenge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Infinite Windmill-Clique Counterexample Family for WOWII Conjecture 402

For every `m ≥ 2`, `windmillGraph m` is a connected graph on `n = 4m + 5` vertices:
- vertex `0`: central hub of degree `2m + 3`;
- vertices `1 .. 2m`: `m` disjoint triangles `(0, 2i+1, 2i+2)`, each outer vertex of degree `2`;
- vertices `2m+1 .. 4m+4`: a clique `K_{2m+4}` whose 3 attachment vertices `2m+1, 2m+2, 2m+3`
  connect to `0` (degree `2m + 4`, unique maximum degree) and whose remaining `2m + 1` vertices
  have degree `2m + 3`.

Exact invariants for all `m ≥ 2`:
- `δ = 2`, `A_δ = {1 .. 2m}`, every vertex in `A_δ` is paired with its triangle partner → `0` isolates;
- `Δ = 2m + 4`, `A_Δ = {2m+1, 2m+2, 2m+3}`, every vertex has `0`, `2`, or `3` neighbors in `A_Δ` → `0` vertices with `1` neighbor in `A_Δ`;
- `γ_t ≤ 2` witnessed by `{0, 2m+1}`;
- `γ_2 ≥ m + 3` for every 2-dominating set `D`.
-/

namespace Solution.Helper

open SimpleGraph Challenge

/-- Adjacency relation for the windmill-clique counterexample graph `G_m` on `4m + 5` vertices. -/
def windmillAdj (m : ℕ) (x y : Fin (4 * m + 5)) : Prop :=
  x ≠ y ∧ (
    (x.val = 0 ∧ 1 ≤ y.val ∧ y.val ≤ 2 * m + 3) ∨
    (y.val = 0 ∧ 1 ≤ x.val ∧ x.val ≤ 2 * m + 3) ∨
    (1 ≤ x.val ∧ x.val ≤ 2 * m ∧ 1 ≤ y.val ∧ y.val ≤ 2 * m ∧
      (x.val - 1) / 2 = (y.val - 1) / 2) ∨
    (2 * m + 1 ≤ x.val ∧ 2 * m + 1 ≤ y.val)
  )

instance instDecidableWindmillAdj (m : ℕ) : DecidableRel (windmillAdj m) := by
  intro x y
  unfold windmillAdj
  infer_instance

/-- The explicit windmill-clique simple graph `G_m` on `4m + 5` vertices. -/
def windmillGraph (m : ℕ) : SimpleGraph (Fin (4 * m + 5)) where
  Adj := windmillAdj m
  symm := ⟨by
    intro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl ⟨h3.2.2.1, h3.2.2.2.1, h3.1, h3.2.1, h3.2.2.2.2.symm⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h4.2, h4.1⟩))⟩
  loopless := ⟨by
    intro x ⟨hne, _⟩
    exact hne rfl⟩

instance instDecidableWindmillGraphAdj (m : ℕ) : DecidableRel (windmillGraph m).Adj :=
  instDecidableWindmillAdj m

/-- Hub vertex `0`. -/
def vHub (m : ℕ) : Fin (4 * m + 5) := ⟨0, by omega⟩

/-- First clique attachment vertex `2m + 1`. -/
def vAtt0 (m : ℕ) : Fin (4 * m + 5) := ⟨2 * m + 1, by omega⟩

/-- Second clique attachment vertex `2m + 2`. -/
def vAtt1 (m : ℕ) : Fin (4 * m + 5) := ⟨2 * m + 2, by omega⟩

/-- Third clique attachment vertex `2m + 3`. -/
def vAtt2 (m : ℕ) : Fin (4 * m + 5) := ⟨2 * m + 3, by omega⟩

/-- Left outer vertex `2i + 1` of triangle `i`. -/
def vTriL (m : ℕ) (i : Fin m) : Fin (4 * m + 5) := ⟨2 * i.val + 1, by omega⟩

/-- Right outer vertex `2i + 2` of triangle `i`. -/
def vTriR (m : ℕ) (i : Fin m) : Fin (4 * m + 5) := ⟨2 * i.val + 2, by omega⟩

/-- Every vertex of `windmillGraph m` is reachable from `vHub m`, so `windmillGraph m` is connected. -/
lemma windmillGraph_connected (m : ℕ) : (windmillGraph m).Connected := by
  refine ⟨fun u v => ?_⟩
  have hreach0 : ∀ x : Fin (4 * m + 5), (windmillGraph m).Reachable (vHub m) x := by
    intro x
    by_cases hx0 : x.val = 0
    · have : x = vHub m := Fin.ext hx0
      rw [this]
    · by_cases hxle : x.val ≤ 2 * m + 3
      · refine SimpleGraph.Adj.reachable ?_
        refine ⟨fun h => hx0 (by simpa [vHub] using congrArg Fin.val h.symm),
          Or.inl ⟨rfl, by omega, hxle⟩⟩
      · have h0a : (windmillGraph m).Adj (vHub m) (vAtt0 m) :=
          ⟨by simp [vHub, vAtt0, Fin.ext_iff], Or.inl ⟨rfl, by simp [vAtt0], by simp [vAtt0]⟩⟩
        have hax : (windmillGraph m).Adj (vAtt0 m) x :=
          ⟨fun h => by have := congrArg Fin.val h; simp [vAtt0] at this; omega,
           Or.inr (Or.inr (Or.inr ⟨by simp [vAtt0], by omega⟩))⟩
        exact (SimpleGraph.Adj.reachable h0a).trans (SimpleGraph.Adj.reachable hax)
  exact (hreach0 u).symm.trans (hreach0 v)

/-- Cardinality of the subinterval `{x : Fin N | a ≤ x.val ∧ x.val ≤ b}` when `b < N`. -/
lemma card_filter_Icc_fin {N : ℕ} (a b : ℕ) (_hab : a ≤ b) (hb : b < N) :
    (Finset.univ.filter fun x : Fin N => a ≤ x.val ∧ x.val ≤ b).card = b + 1 - a := by
  have himg : Finset.univ.filter (fun x : Fin N => a ≤ x.val ∧ x.val ≤ b) =
      (Finset.Icc a b).attach.image (fun k => ⟨k.1, by
        have := (Finset.mem_Icc.mp k.2).2; omega⟩) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Icc]
    constructor
    · intro hx
      exact ⟨x.val, hx, Fin.ext rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact hk
  rw [himg, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Nat.card_Icc]
  · intro x y hxy
    exact Subtype.ext (congrArg Fin.val hxy)

/-- Degree of the hub vertex `0` is `2m + 3`. -/
lemma degree_hub (m : ℕ) : (windmillGraph m).degree (vHub m) = 2 * m + 3 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_def]
  have hset : (windmillGraph m).neighborSet (vHub m) =
      {y : Fin (4 * m + 5) | 1 ≤ y.val ∧ y.val ≤ 2 * m + 3} := by
    ext y
    simp only [SimpleGraph.mem_neighborSet, windmillGraph, windmillAdj, vHub, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hne, h⟩
      rcases h with ⟨-, h1, h2⟩ | ⟨hy0, h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩
      · exact ⟨h1, h2⟩
      · omega
      · omega
      · omega
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => ?_, Or.inl ⟨trivial, h1, h2⟩⟩
      have hv : (0 : ℕ) = y.val := congrArg Fin.val h
      omega
  have hfin : ((windmillGraph m).neighborSet (vHub m)).toFinset =
      Finset.univ.filter (fun y : Fin (4 * m + 5) => 1 ≤ y.val ∧ y.val ≤ 2 * m + 3) := by
    ext y
    simp [hset]
  rw [hfin, card_filter_Icc_fin 1 (2 * m + 3) (by omega) (by omega)]
  omega

/-- Partner of an outer triangle vertex `x` with `1 ≤ x.val ≤ 2m`. -/
def triPartner (m : ℕ) (x : Fin (4 * m + 5)) (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 2 * m) :
    Fin (4 * m + 5) :=
  if x.val % 2 = 1 then ⟨x.val + 1, by omega⟩ else ⟨x.val - 1, by omega⟩

/-- Exact neighbor Finset of an outer triangle vertex `x` (`1 ≤ x.val ≤ 2m`). -/
lemma neighborFinset_tri (m : ℕ) (x : Fin (4 * m + 5)) (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 2 * m) :
    (windmillGraph m).neighborFinset x = {vHub m, triPartner m x hx1 hx2} := by
  ext y
  rw [SimpleGraph.mem_neighborFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton, windmillGraph, windmillAdj, vHub, triPartner]
  constructor
  · rintro ⟨hne, h⟩
    rcases h with ⟨hx0, -⟩ | ⟨hy0, -⟩ | ⟨-, -, hy1, hy2, hdiv⟩ | ⟨hxk, -⟩
    · omega
    · exact Or.inl (Fin.ext hy0)
    · right
      split_ifs with hodd
      · apply Fin.ext; simp only; have : x.val ≠ y.val := fun e => hne (Fin.ext e); omega
      · apply Fin.ext; simp only; have : x.val ≠ y.val := fun e => hne (Fin.ext e); omega
    · omega
  · rintro (rfl | rfl)
    · refine ⟨fun h => ?_, Or.inr (Or.inl ⟨rfl, hx1, by omega⟩)⟩
      have hv : x.val = 0 := congrArg Fin.val h
      omega
    · split_ifs with hodd
      · refine ⟨fun h => by have := congrArg Fin.val h; simp at this,
          Or.inr (Or.inr (Or.inl ⟨hx1, hx2, ?_, ?_, ?_⟩))⟩ <;> simp <;> omega
      · refine ⟨fun h => by have := congrArg Fin.val h; simp at this; omega,
          Or.inr (Or.inr (Or.inl ⟨hx1, hx2, ?_, ?_, ?_⟩))⟩ <;> simp <;> omega

/-- Every outer triangle vertex (`1 ≤ x.val ≤ 2m`) has exact degree `2`. -/
lemma degree_tri (m : ℕ) (x : Fin (4 * m + 5)) (hx1 : 1 ≤ x.val) (hx2 : x.val ≤ 2 * m) :
    (windmillGraph m).degree x = 2 := by
  rw [SimpleGraph.degree, neighborFinset_tri m x hx1 hx2, Finset.card_pair]
  intro h
  have hv := congrArg Fin.val h
  unfold vHub triPartner at hv
  by_cases hodd : x.val % 2 = 1
  · simp [hodd] at hv
  · simp [hodd] at hv; omega

/-- Every clique attachment vertex (`2m + 1 ≤ x.val ≤ 2m + 3`) has exact degree `2m + 4`. -/
lemma degree_attach (m : ℕ) (x : Fin (4 * m + 5))
    (hx1 : 2 * m + 1 ≤ x.val) (hx2 : x.val ≤ 2 * m + 3) :
    (windmillGraph m).degree x = 2 * m + 4 := by
  rw [SimpleGraph.degree]
  let clique : Finset (Fin (4 * m + 5)) :=
    Finset.univ.filter fun y => 2 * m + 1 ≤ y.val ∧ y.val ≤ 4 * m + 4
  have hnb : (windmillGraph m).neighborFinset x = insert (vHub m) (clique.erase x) := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, windmillGraph, windmillAdj, vHub]
    constructor
    · rintro ⟨hne, h⟩
      rcases h with ⟨hx0, -⟩ | ⟨hy0, -⟩ | ⟨-, hxm, -⟩ | ⟨-, hyk⟩
      · omega
      · exact Or.inl (Fin.ext hy0)
      · omega
      · exact Or.inr ⟨hne.symm, hyk, by omega⟩
    · rintro (rfl | ⟨hyx, hy1, _⟩)
      · refine ⟨fun h => ?_, Or.inr (Or.inl ⟨rfl, by omega, hx2⟩)⟩
        have hv : x.val = 0 := congrArg Fin.val h
        omega
      · exact ⟨hyx.symm, Or.inr (Or.inr (Or.inr ⟨hx1, hy1⟩))⟩
  have hx_mem : x ∈ clique := by
    simp only [clique, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have h0_nmem : vHub m ∉ clique.erase x := by
    simp only [Finset.mem_erase, clique, Finset.mem_filter, Finset.mem_univ, true_and, vHub]
    omega
  rw [hnb, Finset.card_insert_of_notMem h0_nmem, Finset.card_erase_of_mem hx_mem]
  have hcc : clique.card = 2 * m + 4 := by
    have h1 := card_filter_Icc_fin (N := 4 * m + 5) (2 * m + 1) (4 * m + 4) (by omega) (by omega)
    change (Finset.univ.filter fun y : Fin (4 * m + 5) => 2 * m + 1 ≤ y.val ∧ y.val ≤ 4 * m + 4).card = _
    omega
  omega

/-- Every non-attachment clique vertex (`2m + 4 ≤ x.val`) has exact degree `2m + 3`. -/
lemma degree_clique_inner (m : ℕ) (x : Fin (4 * m + 5)) (hx : 2 * m + 4 ≤ x.val) :
    (windmillGraph m).degree x = 2 * m + 3 := by
  rw [SimpleGraph.degree]
  let clique : Finset (Fin (4 * m + 5)) :=
    Finset.univ.filter fun y => 2 * m + 1 ≤ y.val ∧ y.val ≤ 4 * m + 4
  have hnb : (windmillGraph m).neighborFinset x = clique.erase x := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, windmillGraph, windmillAdj]
    constructor
    · rintro ⟨hne, h⟩
      rcases h with ⟨hx0, -⟩ | ⟨-, -, hx2⟩ | ⟨-, hxm, -⟩ | ⟨-, hyk⟩
      · omega
      · omega
      · omega
      · exact ⟨hne.symm, hyk, by omega⟩
    · rintro ⟨hyx, hy1, _⟩
      exact ⟨hyx.symm, Or.inr (Or.inr (Or.inr ⟨by omega, hy1⟩))⟩
  have hx_mem : x ∈ clique := by
    simp only [clique, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hnb, Finset.card_erase_of_mem hx_mem]
  have hcc : clique.card = 2 * m + 4 := by
    have h1 := card_filter_Icc_fin (N := 4 * m + 5) (2 * m + 1) (4 * m + 4) (by omega) (by omega)
    change (Finset.univ.filter fun y : Fin (4 * m + 5) => 2 * m + 1 ≤ y.val ∧ y.val ≤ 4 * m + 4).card = _
    omega
  omega

/-- Minimum degree of `windmillGraph m` is `2` for every `m ≥ 1`. -/
lemma minDegree_windmill (m : ℕ) (hm : 1 ≤ m) :
    (windmillGraph m).minDegree = 2 := by
  apply le_antisymm
  · let v1 : Fin (4 * m + 5) := ⟨1, by omega⟩
    have hv1 : v1.val = 1 := rfl
    calc (windmillGraph m).minDegree
        ≤ (windmillGraph m).degree v1 := SimpleGraph.minDegree_le_degree _ _
      _ = 2 := degree_tri m v1 (by omega) (by omega)
  · obtain ⟨v, hv⟩ := (windmillGraph m).exists_minimal_degree_vertex
    rw [hv]
    by_cases h0 : v.val = 0
    · have : v = vHub m := Fin.ext h0
      rw [this, degree_hub]; omega
    · by_cases h1 : v.val ≤ 2 * m
      · rw [degree_tri m v (by omega) h1]
      · by_cases h2 : v.val ≤ 2 * m + 3
        · rw [degree_attach m v (by omega) h2]; omega
        · rw [degree_clique_inner m v (by omega)]; omega

/-- Maximum degree of `windmillGraph m` is `2m + 4`. -/
lemma maxDegree_windmill (m : ℕ) :
    (windmillGraph m).maxDegree = 2 * m + 4 := by
  apply le_antisymm
  · obtain ⟨v, hv⟩ := (windmillGraph m).exists_maximal_degree_vertex
    rw [hv]
    by_cases h0 : v.val = 0
    · have : v = vHub m := Fin.ext h0
      rw [this, degree_hub]; omega
    · by_cases h1 : v.val ≤ 2 * m
      · rw [degree_tri m v (by omega) h1]; omega
      · by_cases h2 : v.val ≤ 2 * m + 3
        · rw [degree_attach m v (by omega) h2]
        · rw [degree_clique_inner m v (by omega)]; omega
  · calc 2 * m + 4
        = (windmillGraph m).degree (vAtt0 m) :=
          (degree_attach m (vAtt0 m) (by simp [vAtt0]) (by simp [vAtt0])).symm
      _ ≤ (windmillGraph m).maxDegree := SimpleGraph.degree_le_maxDegree _ _

/-- The minimum-degree vertex set `A_δ` has zero isolates because each triangle pairs its two outer vertices. -/
lemma isolates_Ad_eq_zero (m : ℕ) (hm : 1 ≤ m) :
    let G := windmillGraph m
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    (Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card = 0 := by
  intro G Ad
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv
  simp only [Ad, G, Finset.mem_filter, Finset.mem_univ, true_and, minDegree_windmill m hm] at hv
  have hv1 : 1 ≤ v.val := by
    by_contra h0
    have : v = vHub m := Fin.ext (by change v.val = 0; omega)
    rw [this, degree_hub] at hv; omega
  have hv2 : v.val ≤ 2 * m := by
    by_contra hbig
    by_cases h2 : v.val ≤ 2 * m + 3
    · rw [degree_attach m v (by omega) h2] at hv; omega
    · rw [degree_clique_inner m v (by omega)] at hv; omega
  let p := triPartner m v hv1 hv2
  have hp1 : 1 ≤ p.val := by
    dsimp [p, triPartner]; split_ifs <;> simp <;> omega
  have hp2 : p.val ≤ 2 * m := by
    dsimp [p, triPartner]; split_ifs <;> simp <;> omega
  have hp_mem : p ∈ Ad := by
    simp only [Ad, G, Finset.mem_filter, Finset.mem_univ, true_and, minDegree_windmill m hm]
    exact degree_tri m p hp1 hp2
  have hvp : G.Adj v p := by
    have : p ∈ G.neighborFinset v := by
      rw [neighborFinset_tri m v hv1 hv2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp this
  intro hall
  exact hall p hp_mem hvp

/-- Characterization of the maximum-degree vertex set `A_Δ = {2m+1, 2m+2, 2m+3}`. -/
lemma AD_eq_attaches (m : ℕ) (hm : 1 ≤ m) :
    Finset.univ.filter (fun v : Fin (4 * m + 5) =>
      (windmillGraph m).degree v = (windmillGraph m).maxDegree) =
    {vAtt0 m, vAtt1 m, vAtt2 m} := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, maxDegree_windmill m,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hdeg
    by_cases h0 : v.val = 0
    · have : v = vHub m := Fin.ext h0; rw [this, degree_hub] at hdeg; omega
    · by_cases h1 : v.val ≤ 2 * m
      · rw [degree_tri m v (by omega) h1] at hdeg; omega
      · by_cases h2 : v.val ≤ 2 * m + 3
        · have hv : v.val = 2 * m + 1 ∨ v.val = 2 * m + 2 ∨ v.val = 2 * m + 3 := by omega
          rcases hv with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        · rw [degree_clique_inner m v (by omega)] at hdeg; omega
  · rintro (rfl | rfl | rfl)
    · exact degree_attach m (vAtt0 m) (by simp [vAtt0]) (by simp [vAtt0])
    · exact degree_attach m (vAtt1 m) (by simp [vAtt1]) (by simp [vAtt1])
    · exact degree_attach m (vAtt2 m) (by simp [vAtt2]) (by simp [vAtt2])

/-- Zero vertices have exactly one neighbor in `A_Δ` (every vertex has `0`, `2`, or `3`). -/
lemma one_neighbor_AD_eq_zero (m : ℕ) (hm : 1 ≤ m) :
    let G := windmillGraph m
    let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
    (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card = 0 := by
  intro G AD
  have hAD : AD = {vAtt0 m, vAtt1 m, vAtt2 m} := AD_eq_attaches m hm
  have h01 : vAtt0 m ≠ vAtt1 m := by simp [vAtt0, vAtt1, Fin.ext_iff]
  have h02 : vAtt0 m ≠ vAtt2 m := by simp [vAtt0, vAtt2, Fin.ext_iff]
  have h12 : vAtt1 m ≠ vAtt2 m := by simp [vAtt1, vAtt2, Fin.ext_iff]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ hcard
  rw [hAD] at hcard
  by_cases htri : 1 ≤ v.val ∧ v.val ≤ 2 * m
  · have hemp : ({vAtt0 m, vAtt1 m, vAtt2 m} : Finset _).filter (G.Adj v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw ⟨_, hadj⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      have hw1 : 2 * m + 1 ≤ w.val := by
        rcases hw with rfl | rfl | rfl <;> simp [vAtt0, vAtt1, vAtt2]
      rcases hadj with ⟨hv0, -⟩ | ⟨hw0, -⟩ | ⟨-, -, -, hwm, -⟩ | ⟨hvk, -⟩ <;> omega
    rw [hemp] at hcard; simp at hcard
  · by_cases hv_att : v = vAtt0 m ∨ v = vAtt1 m ∨ v = vAtt2 m
    · rcases hv_att with rfl | rfl | rfl
      · have hpair : ({vAtt0 m, vAtt1 m, vAtt2 m} : Finset _).filter (G.Adj (vAtt0 m)) =
            {vAtt1 m, vAtt2 m} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hadj⟩
            · exact absurd hadj (G.loopless.irrefl _)
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), h01, Or.inr (Or.inr (Or.inr ⟨by simp [vAtt0], by simp [vAtt1]⟩))⟩
            · exact ⟨Or.inr (Or.inr rfl), h02, Or.inr (Or.inr (Or.inr ⟨by simp [vAtt0], by simp [vAtt2]⟩))⟩
        rw [hpair, Finset.card_pair h12] at hcard; omega
      · have hpair : ({vAtt0 m, vAtt1 m, vAtt2 m} : Finset _).filter (G.Adj (vAtt1 m)) =
            {vAtt0 m, vAtt2 m} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hadj⟩
            · exact Or.inl rfl
            · exact absurd hadj (G.loopless.irrefl _)
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, h01.symm, Or.inr (Or.inr (Or.inr ⟨by simp [vAtt1], by simp [vAtt0]⟩))⟩
            · exact ⟨Or.inr (Or.inr rfl), h12, Or.inr (Or.inr (Or.inr ⟨by simp [vAtt1], by simp [vAtt2]⟩))⟩
        rw [hpair, Finset.card_pair h02] at hcard; omega
      · have hpair : ({vAtt0 m, vAtt1 m, vAtt2 m} : Finset _).filter (G.Adj (vAtt2 m)) =
            {vAtt0 m, vAtt1 m} := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hadj⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hadj (G.loopless.irrefl _)
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, h02.symm, Or.inr (Or.inr (Or.inr ⟨by simp [vAtt2], by simp [vAtt0]⟩))⟩
            · exact ⟨Or.inr (Or.inl rfl), h12.symm, Or.inr (Or.inr (Or.inr ⟨by simp [vAtt2], by simp [vAtt1]⟩))⟩
        rw [hpair, Finset.card_pair h01] at hcard; omega
    · have hall3 : ({vAtt0 m, vAtt1 m, vAtt2 m} : Finset _).filter (G.Adj v) =
          {vAtt0 m, vAtt1 m, vAtt2 m} := by
        rw [Finset.filter_eq_self]
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        have hvw : v ≠ w := by
          rcases hw with rfl | rfl | rfl
          · exact fun h => hv_att (Or.inl h)
          · exact fun h => hv_att (Or.inr (Or.inl h))
          · exact fun h => hv_att (Or.inr (Or.inr h))
        by_cases hv0 : v.val = 0
        · refine ⟨hvw, Or.inl ⟨hv0, ?_, ?_⟩⟩
          · rcases hw with rfl | rfl | rfl <;> simp [vAtt0, vAtt1, vAtt2]
          · rcases hw with rfl | rfl | rfl <;> simp [vAtt0, vAtt1, vAtt2]
        · have hvk : 2 * m + 4 ≤ v.val := by
            have hne0 : v.val ≠ 2 * m + 1 := fun h => hv_att (Or.inl (Fin.ext h))
            have hne1 : v.val ≠ 2 * m + 2 := fun h => hv_att (Or.inr (Or.inl (Fin.ext h)))
            have hne2 : v.val ≠ 2 * m + 3 := fun h => hv_att (Or.inr (Or.inr (Fin.ext h)))
            omega
          refine ⟨hvw, Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))⟩
          rcases hw with rfl | rfl | rfl <;> simp [vAtt0, vAtt1, vAtt2]
      rw [hall3] at hcard
      have hc3 : ({vAtt0 m, vAtt1 m, vAtt2 m} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
        simp [h01, h02]
      omega

/-- `{0, 2m+1}` is a total dominating set of `windmillGraph m`, so `γ_t(G_m) ≤ 2`. -/
lemma totalDominationNumber_le_two (m : ℕ) :
    totalDominationNumber (windmillGraph m) ≤ 2 := by
  unfold totalDominationNumber
  have hne : vHub m ≠ vAtt0 m := by simp [vHub, vAtt0, Fin.ext_iff]
  refine Nat.sInf_le ⟨{vHub m, vAtt0 m}, ?_, Finset.card_pair hne⟩
  intro v
  by_cases hv0 : v.val = 0
  · refine ⟨vAtt0 m, by simp, ⟨fun h => by have := congrArg Fin.val h; simp [vAtt0] at this; omega,
      Or.inl ⟨hv0, by simp [vAtt0], by simp [vAtt0]⟩⟩⟩
  · by_cases hvle : v.val ≤ 2 * m + 3
    · refine ⟨vHub m, by simp, ⟨fun h => hv0 (by simpa [vHub] using congrArg Fin.val h),
        Or.inr (Or.inl ⟨rfl, by omega, hvle⟩)⟩⟩
    · refine ⟨vAtt0 m, by simp, ⟨fun h => by have := congrArg Fin.val h; simp [vAtt0] at this; omega,
        Or.inr (Or.inr (Or.inr ⟨by omega, by simp [vAtt0]⟩))⟩⟩

/-- Every 2-dominating set `D` of `windmillGraph m` (`m ≥ 1`) contains at least 2 clique vertices. -/
lemma two_le_card_inter_clique (m : ℕ) (hm : 1 ≤ m) (D : Finset (Fin (4 * m + 5)))
    (hD : IsKDominating (windmillGraph m) 2 D) :
    2 ≤ (D.filter fun v => 2 * m + 1 ≤ v.val).card := by
  by_contra hlt
  have hle1 : (D.filter fun v => 2 * m + 1 ≤ v.val).card ≤ 1 := by omega
  let inner : Finset (Fin (4 * m + 5)) :=
    Finset.univ.filter fun v => 2 * m + 4 ≤ v.val ∧ v.val ≤ 4 * m + 4
  have hinner_card : inner.card = 2 * m + 1 := by
    have h1 := card_filter_Icc_fin (N := 4 * m + 5) (2 * m + 4) (4 * m + 4) (by omega) (by omega)
    change (Finset.univ.filter fun v : Fin (4 * m + 5) => 2 * m + 4 ≤ v.val ∧ v.val ≤ 4 * m + 4).card = _
    omega
  have hdiff_pos : 0 < (inner \ (D.filter fun v => 2 * m + 1 ≤ v.val)).card := by
    have hsub_le := Finset.card_le_card (Finset.inter_subset_right (s₁ := inner)
      (s₂ := D.filter fun v => 2 * m + 1 ≤ v.val))
    have hsdiff := Finset.card_sdiff_add_card_inter inner (D.filter fun v => 2 * m + 1 ≤ v.val)
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff] at hz
  have hz_inner : 2 * m + 4 ≤ z.val := (Finset.mem_filter.mp hz.1).2.1
  have hz_notD : z ∉ D := fun hzD => hz.2 (Finset.mem_filter.mpr ⟨hzD, by omega⟩)
  have hdom := hD z hz_notD
  have hsub : D.filter ((windmillGraph m).Adj z) ⊆ D.filter (fun v => 2 * m + 1 ≤ v.val) := by
    intro w hw
    rw [Finset.mem_filter] at hw ⊢
    refine ⟨hw.1, ?_⟩
    rcases hw.2.2 with ⟨hz0, -⟩ | ⟨-, -, hzle⟩ | ⟨-, hzm, -⟩ | ⟨-, hwk⟩ <;> omega
  have hle := Finset.card_le_card hsub
  omega

/-- Every 2-dominating set `D` of `windmillGraph m` (`m ≥ 2`) has cardinality at least `m + 3`. -/
lemma card_ge_of_isKDominating2 (m : ℕ) (hm : 2 ≤ m) (D : Finset (Fin (4 * m + 5)))
    (hD : IsKDominating (windmillGraph m) 2 D) :
    m + 3 ≤ D.card := by
  let Dtri : Finset (Fin (4 * m + 5)) := D.filter fun v => 1 ≤ v.val ∧ v.val ≤ 2 * m
  let Dclq : Finset (Fin (4 * m + 5)) := D.filter fun v => 2 * m + 1 ≤ v.val
  have hclq : 2 ≤ Dclq.card := two_le_card_inter_clique m (by omega) D hD
  have htri_each : ∀ i : Fin m, vTriL m i ∈ D ∨ vTriR m i ∈ D := by
    intro i
    by_contra hnone
    push Not at hnone
    have hdom := hD (vTriL m i) hnone.1
    have hsub : D.filter ((windmillGraph m).Adj (vTriL m i)) ⊆ {vHub m} := by
      intro w hw
      rw [Finset.mem_filter] at hw
      have hnb : w ∈ (windmillGraph m).neighborFinset (vTriL m i) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2
      rw [neighborFinset_tri m (vTriL m i) (by dsimp [vTriL]; omega) (by dsimp [vTriL]; omega)] at hnb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
      rcases hnb with rfl | rfl
      · exact Finset.mem_singleton_self _
      · exfalso
        have hp_eq : triPartner m (vTriL m i) (by dsimp [vTriL]; omega) (by dsimp [vTriL]; omega) =
            vTriR m i := by
          apply Fin.ext
          simp [triPartner, vTriL, vTriR]
        rw [hp_eq] at hw
        exact hnone.2 hw.1
    have hle := Finset.card_le_card hsub
    simp at hle
    omega
  by_cases h0 : vHub m ∈ D
  · -- Each triangle contributes ≥ 1 vertex to Dtri via injective choice f : Fin m → Dtri
    have htri_ge : m ≤ Dtri.card := by
      let f : Fin m → Fin (4 * m + 5) := fun i =>
        if vTriL m i ∈ D then vTriL m i else vTriR m i
      have hf_mem : ∀ i : Fin m, f i ∈ Dtri := by
        intro i
        dsimp [f, Dtri]
        rw [Finset.mem_filter]
        split_ifs with hL
        · exact ⟨hL, by dsimp [vTriL]; omega, by dsimp [vTriL]; omega⟩
        · have hR := (htri_each i).resolve_left hL
          exact ⟨hR, by dsimp [vTriR]; omega, by dsimp [vTriR]; omega⟩
      have hf_inj : Function.Injective f := by
        intro i j hij
        have hval := congrArg Fin.val hij
        dsimp [f] at hval
        split_ifs at hval <;> simp [vTriL, vTriR] at hval <;> exact Fin.ext (by omega)
      calc m = (Finset.univ : Finset (Fin m)).card := by simp
        _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
        _ ≤ Dtri.card := Finset.card_le_card (fun x hx => by
            rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
            exact hf_mem i)
    have hdisj1 : Disjoint Dtri Dclq := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      have h1 := (Finset.mem_filter.mp hx1).2.2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have h0_nmem : vHub m ∉ Dtri ∪ Dclq := by
      simp only [Finset.mem_union, Dtri, Dclq, Finset.mem_filter, vHub]
      omega
    have hsub : insert (vHub m) (Dtri ∪ Dclq) ⊆ D := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union] at hx
      rcases hx with rfl | hx | hx
      · exact h0
      · exact (Finset.mem_filter.mp hx).1
      · exact (Finset.mem_filter.mp hx).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem h0_nmem, Finset.card_union_of_disjoint hdisj1] at hcard
    omega
  · -- If 0 ∉ D, then BOTH outer vertices of every triangle must lie in D!
    have hboth : ∀ x : Fin (4 * m + 5), 1 ≤ x.val → x.val ≤ 2 * m → x ∈ D := by
      intro x hx1 hx2
      by_contra hxD
      have hdom := hD x hxD
      have hsub : D.filter ((windmillGraph m).Adj x) ⊆ {triPartner m x hx1 hx2} := by
        intro w hw
        rw [Finset.mem_filter] at hw
        have hnb : w ∈ (windmillGraph m).neighborFinset x :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.2
        rw [neighborFinset_tri m x hx1 hx2] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hnb with rfl | rfl
        · exact absurd hw.1 h0
        · exact Finset.mem_singleton_self _
      have hle := Finset.card_le_card hsub
      simp at hle
      omega
    have htri_eq : Dtri = Finset.univ.filter fun v : Fin (4 * m + 5) => 1 ≤ v.val ∧ v.val ≤ 2 * m := by
      ext x
      simp only [Dtri, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hboth x h.1 h.2, h⟩⟩
    have htri_card : Dtri.card = 2 * m := by
      rw [htri_eq, card_filter_Icc_fin 1 (2 * m) (by omega) (by omega)]
      omega
    have hdisj : Disjoint Dtri Dclq := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      have h1 := (Finset.mem_filter.mp hx1).2.2
      have h2 := (Finset.mem_filter.mp hx2).2
      omega
    have hsub : Dtri ∪ Dclq ⊆ D := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_filter.mp hx).1
      · exact (Finset.mem_filter.mp hx).1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, htri_card] at hcard
    omega

/-- The 2-domination number of `windmillGraph m` (`m ≥ 2`) is at least `m + 3`. -/
lemma kDominationNumber_ge (m : ℕ) (hm : 2 ≤ m) :
    m + 3 ≤ kDominationNumber (windmillGraph m) 2 := by
  unfold kDominationNumber
  have hne : {n | ∃ D : Finset (Fin (4 * m + 5)),
      IsKDominating (windmillGraph m) 2 D ∧ D.card = n}.Nonempty :=
    ⟨4 * m + 5, Finset.univ, fun v hv => absurd (Finset.mem_univ v) hv, by simp⟩
  refine le_csInf hne ?_
  rintro n ⟨D, hD, rfl⟩
  exact card_ge_of_isKDominating2 m hm D hD

end Solution.Helper
