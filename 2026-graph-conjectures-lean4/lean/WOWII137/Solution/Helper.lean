import WOWII137.Challenge
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Modular Proof Infrastructure for WOWII Conjecture 137

Contains:
1. Induced-path lower bounds (`length_le_path_of_isInducedPath`, `two_le_path_of_connected`,
   `four_le_path_of_hasInducedP4`).
2. Path-cover existence and lower bounds (`singleton_pathCover`, `one_le_pathCoverNumber`,
   `two_le_pathCoverNumber_of_not_connected`).
3. Seinsche's Theorem (1974) on `P₄`-free cographs (`seinsche_cograph_disconnected`):
   every finite `P₄`-free graph on at least two vertices is either disconnected or has a
   disconnected complement.
-/

namespace Solution.Helper

open SimpleGraph Challenge

/-- An explicit induced path witnesses a lower bound for `Challenge.path`. -/
lemma length_le_path_of_isInducedPath {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (l : List α) (hl : isInducedPath G l) :
    l.length ≤ path G := by
  classical
  unfold path
  let inducedPaths := Finset.univ.filter (fun s : Finset α =>
    ∃ vertices : List α, vertices.toFinset = s ∧ isInducedPath G vertices)
  have hmem : l.toFinset ∈ inducedPaths := by
    simp only [inducedPaths, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨l, rfl, hl⟩
  have hcard : l.toFinset.card ∈ inducedPaths.image Finset.card :=
    Finset.mem_image.mpr ⟨l.toFinset, hmem, rfl⟩
  change l.length ≤ (inducedPaths.image Finset.card).max.getD 0
  rw [← List.toFinset_card_of_nodup hl.1]
  have hle := Finset.le_max hcard
  cases hmax : (inducedPaths.image Finset.card).max with
  | bot => simp [hmax] at hle
  | coe m =>
    rw [hmax] at hle
    exact WithBot.coe_le_coe.mp hle

/-- A connected graph on a nontrivial vertex set has an edge, hence `path G ≥ 2`. -/
lemma two_le_path_of_connected {α : Type} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) (hG : G.Connected) :
    2 ≤ path G := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w _ hadj _ =>
    have huw : u ≠ w := G.ne_of_adj hadj
    have hind : isInducedPath G [u, w] := by
      refine ⟨?_, ?_⟩
      · simp [huw]
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [hadj, hadj.symm]
    simpa using length_le_path_of_isInducedPath G [u, w] hind

/-- Every finite graph admits a trivial path cover by singleton vertex paths. -/
lemma singleton_pathCover {α : Type} [Fintype α] [DecidableEq α] (H : SimpleGraph α) :
    IsPathCover H (Finset.univ.image fun v : α => ({v} : Finset α)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s1 hs1 s2 hs2 hne
    rcases Finset.mem_image.mp hs1 with ⟨u, -, rfl⟩
    rcases Finset.mem_image.mp hs2 with ⟨v, -, rfl⟩
    have huv : u ≠ v := fun h => hne (by rw [h])
    exact Finset.disjoint_singleton.mpr huv
  · intro v _
    refine Finset.mem_biUnion.mpr ⟨{v}, Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩, ?_⟩
    simp
  · intro s hs
    rcases Finset.mem_image.mp hs with ⟨u, -, rfl⟩
    refine ⟨u, u, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, ?_⟩
    simp

/-- The set of achievable path-cover sizes is nonempty. -/
lemma pathCover_set_nonempty {α : Type} [Fintype α] [DecidableEq α] (H : SimpleGraph α) :
    { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover H P }.Nonempty :=
  ⟨(Finset.univ.image fun v : α => ({v} : Finset α)).card,
    Finset.univ.image fun v : α => ({v} : Finset α), rfl, singleton_pathCover H⟩

/-- Any path cover of a nonempty graph uses at least one path. -/
lemma one_le_pathCoverNumber {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    (H : SimpleGraph α) : 1 ≤ pathCoverNumber H := by
  unfold pathCoverNumber
  refine le_csInf (pathCover_set_nonempty H) ?_
  rintro k ⟨P, rfl, -, hcov, -⟩
  obtain ⟨v⟩ := ‹Nonempty α›
  have hv : v ∈ P.biUnion id := hcov (Finset.mem_univ v)
  rcases Finset.mem_biUnion.mp hv with ⟨s, hs, -⟩
  exact Finset.card_pos.mpr ⟨s, hs⟩

/-- Two vertices lying on the support of the same walk are reachable from each other. -/
lemma reachable_of_mem_walk_support {α : Type} {H : SimpleGraph α} {u v a b : α}
    (p : H.Walk u v) (ha : a ∈ p.support) (hb : b ∈ p.support) :
    H.Reachable a b := by
  classical
  have hua : H.Reachable u a := ⟨p.takeUntil a ha⟩
  have hub : H.Reachable u b := ⟨p.takeUntil b hb⟩
  exact hua.symm.trans hub

/-- A disconnected graph on a nontrivial vertex set requires at least two covering paths. -/
lemma two_le_pathCoverNumber_of_not_connected {α : Type} [Fintype α] [DecidableEq α]
    [Nontrivial α] (H : SimpleGraph α) (hnot : ¬ H.Connected) :
    2 ≤ pathCoverNumber H := by
  have hpre : ¬ H.Preconnected := fun hp => hnot ⟨hp⟩
  unfold SimpleGraph.Preconnected at hpre
  push Not at hpre
  obtain ⟨a, b, hab⟩ := hpre
  unfold pathCoverNumber
  refine le_csInf (pathCover_set_nonempty H) ?_
  rintro k ⟨P, rfl, -, hcov, hpaths⟩
  have ha_cov : a ∈ P.biUnion id := hcov (Finset.mem_univ a)
  have hb_cov : b ∈ P.biUnion id := hcov (Finset.mem_univ b)
  rcases Finset.mem_biUnion.mp ha_cov with ⟨sa, hsa, ha_in⟩
  rcases Finset.mem_biUnion.mp hb_cov with ⟨sb, hsb, hb_in⟩
  have hne : sa ≠ sb := by
    intro heq
    subst heq
    rcases hpaths sa hsa with ⟨u, v, p, -, hsupp⟩
    have ha' : a ∈ p.support := by
      have : a ∈ p.support.toFinset := hsupp ▸ ha_in
      exact List.mem_toFinset.mp this
    have hb' : b ∈ p.support := by
      have : b ∈ p.support.toFinset := hsupp ▸ hb_in
      exact List.mem_toFinset.mp this
    exact hab (reachable_of_mem_walk_support p ha' hb')
  have hsub : ({sa, sb} : Finset (Finset α)) ⊆ P := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl <;> assumption
  calc
    2 = ({sa, sb} : Finset (Finset α)).card := (Finset.card_pair hne).symm
    _ ≤ P.card := Finset.card_le_card hsub

/-- Existence of an induced four-vertex path `a - b - c - d` in `G`. -/
def HasInducedP4 {α : Type} (G : SimpleGraph α) : Prop :=
  ∃ a b c d : α,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧
    ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d

/-- An induced `P₄` forces `path G ≥ 4`. -/
lemma four_le_path_of_hasInducedP4 {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (h : HasInducedP4 G) :
    4 ≤ path G := by
  rcases h with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, nac, nad, nbd⟩
  have hind : isInducedPath G [a, b, c, d] := by
    refine ⟨?_, ?_⟩
    · simp [hab, hac, had, hbc, hbd, hcd]
    · intro i j
      have nca : ¬ G.Adj c a := fun h => nac h.symm
      have nda : ¬ G.Adj d a := fun h => nad h.symm
      have ndb : ¬ G.Adj d b := fun h => nbd h.symm
      fin_cases i <;> fin_cases j <;>
        simp [eab, ebc, ecd, eab.symm, ebc.symm, ecd.symm, nac, nad, nbd, nca, nda, ndb]
  simpa using length_le_path_of_isInducedPath G [a, b, c, d] hind

/-- Self-complementary property of `P₄`: `c - a - d - b` in `Gᶜ` iff `a - b - c - d` in `G`. -/
lemma hasInducedP4_compl {α : Type} {G : SimpleGraph α} (h : HasInducedP4 G) :
    HasInducedP4 Gᶜ := by
  rcases h with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, nac, nad, nbd⟩
  refine ⟨c, a, d, b, hac.symm, hcd, hbc.symm, had, hab, hbd.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hac.symm, fun h => nac h.symm⟩
  · exact ⟨had, nad⟩
  · exact ⟨hbd.symm, fun h => nbd h.symm⟩
  · intro h; exact h.2 ecd
  · intro h; exact h.2 ebc.symm
  · intro h; exact h.2 eab

/-- Induced `P₄` lifts from any induced subgraph back to the ambient graph. -/
lemma hasInducedP4_of_induce {α : Type} {G : SimpleGraph α} {S : Set α}
    (h : HasInducedP4 (G.induce S)) : HasInducedP4 G := by
  rcases h with ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, eab, ebc, ecd, nac, nad, nbd⟩
  exact ⟨a.1, b.1, c.1, d.1,
    Subtype.coe_ne_coe.mpr hab, Subtype.coe_ne_coe.mpr hac, Subtype.coe_ne_coe.mpr had,
    Subtype.coe_ne_coe.mpr hbc, Subtype.coe_ne_coe.mpr hbd, Subtype.coe_ne_coe.mpr hcd,
    eab, ebc, ecd, nac, nad, nbd⟩

/-- Along any walk whose start satisfies `P` and whose end fails `P`, some edge crosses from `P` to `¬ P`. -/
lemma exists_crossing_edge_of_walk {β : Type} {H : SimpleGraph β} (P : β → Prop)
    {u w : β} (p : H.Walk u w) (hu : P u) (hw : ¬ P w) :
    ∃ x y : β, H.Adj x y ∧ P x ∧ ¬ P y ∧ H.Reachable x w ∧ H.Reachable y w := by
  induction p with
  | nil => exact absurd hu hw
  | @cons a b c hab q ih =>
    by_cases hb : P b
    · exact ih hb hw
    · exact ⟨a, b, hab, hu, hb, ⟨SimpleGraph.Walk.cons hab q⟩, ⟨q⟩⟩

/-- Every walk from `v` to `w ≠ v` yields a neighbor `z` of `v` reaching `w` without revisiting `v`. -/
lemma exists_neighbor_avoiding_root {α : Type} {G : SimpleGraph α} {v w : α}
    (hvw : v ≠ w) (hreach : G.Reachable v w) :
    ∃ z : {x : α // x ≠ v}, G.Adj v z.1 ∧ (G.induce {x : α | x ≠ v}).Reachable z ⟨w, hvw.symm⟩ := by
  classical
  obtain ⟨p⟩ := hreach
  let q := p.toPath
  have hpath : q.1.IsPath := q.2
  cases hq : q.1 with
  | nil =>
    exact absurd rfl hvw
  | @cons _ u _ hvu r =>
    have hnodup : (v :: r.support).Nodup := by
      have := hpath.support_nodup
      rw [hq, SimpleGraph.Walk.support_cons] at this
      exact this
    have hv_not_mem : v ∉ r.support := (List.nodup_cons.mp hnodup).1
    have hu_ne : u ≠ v := fun h => hv_not_mem (h ▸ SimpleGraph.Walk.start_mem_support r)
    have hr_ind : (G.induce {x : α | x ≠ v}).Reachable ⟨u, hu_ne⟩ ⟨w, hvw.symm⟩ := by
      have lift : ∀ {a b : α} (s : G.Walk a b),
          (∀ x ∈ s.support, x ≠ v) →
          ∀ (ha : a ≠ v) (hb : b ≠ v),
            (G.induce {x : α | x ≠ v}).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b s
        induction s with
        | nil =>
          intro _ ha hb
          exact SimpleGraph.Reachable.refl _
        | @cons a1 a2 a3 h12 s' ihs =>
          intro hmem ha1 ha3
          have ha2 : a2 ≠ v := hmem a2 (by simp)
          have hmem' : ∀ x ∈ s'.support, x ≠ v := fun x hx => hmem x (by simp [hx])
          have step : (G.induce {x : α | x ≠ v}).Adj ⟨a1, ha1⟩ ⟨a2, ha2⟩ := h12
          exact (SimpleGraph.Adj.reachable step).trans (ihs hmem' ha2 ha3)
      exact lift r (fun x hx hxv => hv_not_mem (hxv ▸ hx)) hu_ne hvw.symm
    exact ⟨⟨u, hu_ne⟩, hvu, hr_ind⟩

/-- Key step of Seinsche's Theorem: if `G` is `P₄`-free and connected, and deleting `v`
disconnects `G`, then `v` is universal in `G` and therefore isolated in `Gᶜ`, so `¬ Gᶜ.Connected`. -/
lemma not_compl_connected_of_delete_disconnected {α : Type} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) (hnoP4 : ¬ HasInducedP4 G) (hconn : G.Connected)
    (v : α) (hne : Nonempty {x : α // x ≠ v})
    (hdisc : ¬ (G.induce {x : α | x ≠ v}).Connected) :
    ¬ Gᶜ.Connected := by
  let S : Set α := {x : α | x ≠ v}
  let H : SimpleGraph {x : α // x ∈ S} := G.induce S
  have : Nonempty {x : α // x ∈ S} := hne
  have hpre : ¬ H.Preconnected := fun hp => hdisc ⟨hp⟩
  unfold SimpleGraph.Preconnected at hpre
  push Not at hpre
  obtain ⟨a, b, hab⟩ := hpre
  by_cases hall : ∀ w : α, w ≠ v → G.Adj v w
  · intro hc
    obtain ⟨p⟩ := hc v a.1
    generalize hav : a.1 = av at p
    have hav_ne : av ≠ v := hav ▸ a.2
    cases p with
    | nil => exact hav_ne rfl
    | @cons _ u _ hvu _ =>
      exact hvu.2 (hall u hvu.1.symm)
  · push Not at hall
    obtain ⟨y, hy_ne, hy_nadj⟩ := hall
    obtain ⟨u0, hvu0, hu0_reach⟩ := exists_neighbor_avoiding_root hy_ne.symm (hconn v y)
    obtain ⟨q⟩ := hu0_reach
    obtain ⟨x, y1, hxy1, hvx, hvny1, hrx, hry1⟩ :=
      exists_crossing_edge_of_walk (H := H) (fun t => G.Adj v t.1) q hvu0 hy_nadj
    have hother : ∃ w0 : {x : α // x ∈ S}, ¬ H.Reachable w0 ⟨y, hy_ne⟩ := by
      by_cases hay : H.Reachable a ⟨y, hy_ne⟩
      · exact ⟨b, fun hby => hab (hay.trans hby.symm)⟩
      · exact ⟨a, hay⟩
    obtain ⟨w0, hw0⟩ := hother
    obtain ⟨z, hvz, hzw0⟩ := exists_neighbor_avoiding_root w0.2.symm (hconn v w0.1)
    have hzn_y : ¬ H.Reachable z ⟨y, hy_ne⟩ := fun hzy => hw0 (hzw0.symm.trans hzy)
    have hzx_nadj : ¬ G.Adj z.1 x.1 := fun h => hzn_y ((SimpleGraph.Adj.reachable (G := H) h).trans hrx)
    have hzy1_nadj : ¬ G.Adj z.1 y1.1 := fun h => hzn_y ((SimpleGraph.Adj.reachable (G := H) h).trans hry1)
    have hzx_ne : z.1 ≠ x.1 := fun h =>
      hzn_y ((by rw [Subtype.ext h] : H.Reachable z x).trans hrx)
    have hzy1_ne : z.1 ≠ y1.1 := fun h =>
      hzn_y ((by rw [Subtype.ext h] : H.Reachable z y1).trans hry1)
    exfalso
    apply hnoP4
    refine ⟨z.1, v, x.1, y1.1, z.2, hzx_ne, hzy1_ne, x.2.symm, y1.2.symm, G.ne_of_adj hxy1,
      hvz.symm, hvx, hxy1, hzx_nadj, hzy1_nadj, hvny1⟩

/-- Complement commutes with taking the induced subgraph on a vertex subset. -/
lemma compl_induce_eq {α : Type} (G : SimpleGraph α) (S : Set α) :
    (G.induce S)ᶜ = Gᶜ.induce S := by
  ext x y
  simp [SimpleGraph.compl_adj, Subtype.ext_iff]

/-- **Seinsche's Theorem (1974):** Every finite `P₄`-free graph on `n ≥ 2` vertices is
either disconnected or has a disconnected complement. -/
theorem seinsche_cograph_disconnected :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ {α : Type} [Fintype α] [DecidableEq α], Fintype.card α = n →
    ∀ (G : SimpleGraph α), ¬ HasInducedP4 G →
    ¬ G.Connected ∨ ¬ Gᶜ.Connected := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro α _ _ hcard G hnoP4
    by_cases h2 : n = 2
    · subst h2
      have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨u, v, huv⟩ := exists_pair_ne α
      have hall2 : ∀ w : α, w = u ∨ w = v := by
        have hpair : ({u, v} : Finset α) = Finset.univ := by
          apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
          rw [Finset.card_univ, hcard, Finset.card_pair huv]
        intro w
        have hw : w ∈ ({u, v} : Finset α) := hpair ▸ Finset.mem_univ w
        simpa using hw
      by_cases hadj : G.Adj u v
      · right
        intro hc
        obtain ⟨p⟩ := hc u v
        cases p with
        | nil => exact huv rfl
        | @cons _ w _ huw _ =>
          rcases hall2 w with rfl | rfl
          · exact huw.1 rfl
          · exact huw.2 hadj
      · left
        intro hc
        obtain ⟨p⟩ := hc u v
        cases p with
        | nil => exact huv rfl
        | @cons _ w _ huw _ =>
          rcases hall2 w with rfl | rfl
          · exact G.loopless.irrefl w huw
          · exact hadj huw
    · have hge3 : 3 ≤ n := by omega
      have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v⟩ := ‹Nonempty α›
      let S : Set α := {x : α | x ≠ v}
      have hcardS : Fintype.card {x : α // x ∈ S} = n - 1 := by
        have hsub : Fintype.card {x : α // x ≠ v} = Fintype.card α - 1 :=
          Fintype.card_subtype_compl (fun x => x = v)
        simp [S, hcard, hsub]
      have hneS : Nonempty {x : α // x ≠ v} :=
        Fintype.card_pos_iff.mp (by change 0 < Fintype.card {x : α // x ∈ S}; omega)
      have hnoP4_S : ¬ HasInducedP4 (G.induce S) := fun h => hnoP4 (hasInducedP4_of_induce h)
      have hrec := ih (n - 1) (by omega) (by omega) hcardS (G.induce S) hnoP4_S
      rcases hrec with hdisc | hdisc_c
      · by_cases hconn : G.Connected
        · exact Or.inr (not_compl_connected_of_delete_disconnected G hnoP4 hconn v hneS hdisc)
        · exact Or.inl hconn
      · rw [compl_induce_eq] at hdisc_c
        have hnoP4_c : ¬ HasInducedP4 Gᶜ := fun hc => by
          have := hasInducedP4_compl hc
          rw [compl_compl] at this
          exact hnoP4 this
        by_cases hconn_c : Gᶜ.Connected
        · have hnot_cc :=
            not_compl_connected_of_delete_disconnected Gᶜ hnoP4_c hconn_c v hneS hdisc_c
          rw [compl_compl] at hnot_cc
          exact Or.inl hnot_cc
        · exact Or.inr hconn_c

end Solution.Helper
