import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.SplitIfs

/-!
# Tree Path Geometry & Bicenter Theorem (Subtrack B — WOWII Conjecture 356)

Establishes the self-contained tree distance & center toolkit inside a fixed finite tree `T`:
  1. `uniquePath`: unique path between any `u, v : α`, with `(uniquePath hT u v).length = T.dist u v`.
  2. `dist_getVert_of_isPath`: along any path `p`, `T.dist (p.getVert i) (p.getVert j) = j - i`.
  3. `tree_proj`: for any path `p : T.Walk a b` and any `x : α`, there is a projection `m ∈ p.support`
     such that `∀ w ∈ p.support, T.dist w x = T.dist w m + T.dist m x`.
  4. `tree_bicenter`: for any finite tree `T` with `2 < Fintype.card α`, there is a diametral path
     `p` of length `D = T.diam ≥ 2` such that:
       - if `D = 2 * r`, `T.center.ncard = 1` and `∃ c, ∀ v, T.dist c v ≤ r`;
       - if `D = 2 * r - 1` (`2 ≤ r`), `T.center.ncard = 2` and `∃ c₁ c₂, T.Adj c₁ c₂ ∧ ...`
         partitioning `Finset.univ` into two path-closed rooted subtrees `S₁, S₂` of depth `≤ r - 1`
         with `2 ≤ S₁.card` and `2 ≤ S₂.card`.
-/

namespace Solution.TreeGeometry

open SimpleGraph

set_option linter.unusedSectionVars false

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The unique path between `u` and `v` in a tree `T`. -/
noncomputable def uniquePath {T : SimpleGraph α} (hT : T.IsTree) (u v : α) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

lemma uniquePath_isPath {T : SimpleGraph α} (hT : T.IsTree) (u v : α) :
    (uniquePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

lemma eq_uniquePath {T : SimpleGraph α} (hT : T.IsTree) {u v : α} {p : T.Walk u v}
    (hp : p.IsPath) : p = uniquePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

lemma uniquePath_self {T : SimpleGraph α} (hT : T.IsTree) (u : α) :
    uniquePath hT u u = Walk.nil :=
  (eq_uniquePath hT Walk.IsPath.nil).symm

lemma uniquePath_reverse {T : SimpleGraph α} (hT : T.IsTree) (u v : α) :
    (uniquePath hT u v).reverse = uniquePath hT v u :=
  eq_uniquePath hT (uniquePath_isPath hT u v).reverse

lemma uniquePath_length_eq_dist {T : SimpleGraph α} (hT : T.IsTree) (u v : α) :
    (uniquePath hT u v).length = T.dist u v := by
  obtain ⟨q, hq_len⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hpath : q.bypass = uniquePath hT u v := eq_uniquePath hT q.bypass_isPath
  have hle1 : (uniquePath hT u v).length ≤ q.length := by
    rw [← hpath]; exact Walk.length_bypass_le_length q
  have hle2 : T.dist u v ≤ (uniquePath hT u v).length := T.dist_le (uniquePath hT u v)
  omega

lemma isPath_length_eq_dist {T : SimpleGraph α} (hT : T.IsTree) {u v : α} {p : T.Walk u v}
    (hp : p.IsPath) : p.length = T.dist u v := by
  rw [eq_uniquePath hT hp, uniquePath_length_eq_dist]

lemma mem_support_uniquePath_symm {T : SimpleGraph α} (hT : T.IsTree) {u v w : α}
    (hw : w ∈ (uniquePath hT u v).support) : w ∈ (uniquePath hT v u).support := by
  rw [← uniquePath_reverse hT u v, Walk.support_reverse, List.mem_reverse]
  exact hw

/-- If `w ∈ p.support` for a path `p : T.Walk u v`, then `T.dist u w + T.dist w v = T.dist u v`,
    and the subpaths `uniquePath u w` and `uniquePath w v` have supports inside `p.support`. -/
lemma split_path_at_mem {T : SimpleGraph α} (hT : T.IsTree) {u v w : α} {p : T.Walk u v}
    (hp : p.IsPath) (hw : w ∈ p.support) :
    T.dist u w + T.dist w v = T.dist u v ∧
    (∀ x ∈ (uniquePath hT u w).support, x ∈ p.support) ∧
    (∀ x ∈ (uniquePath hT w v).support, x ∈ p.support) := by
  have hp1 : (p.takeUntil w hw).IsPath := hp.takeUntil hw
  have hp2 : (p.dropUntil w hw).IsPath := hp.dropUntil hw
  have heq1 : p.takeUntil w hw = uniquePath hT u w := eq_uniquePath hT hp1
  have heq2 : p.dropUntil w hw = uniquePath hT w v := eq_uniquePath hT hp2
  have happ : (p.takeUntil w hw).append (p.dropUntil w hw) = p := Walk.take_spec p hw
  refine ⟨?_, ?_, ?_⟩
  · rw [← isPath_length_eq_dist hT hp1, ← isPath_length_eq_dist hT hp2, ← isPath_length_eq_dist hT hp]
    rw [← Walk.length_append, happ]
  · intro x hx
    rw [← heq1] at hx
    exact Walk.support_takeUntil_subset_support p hw hx
  · intro x hx
    rw [← heq2] at hx
    exact Walk.support_dropUntil_subset_support p hw hx

/-- If `u, v ∈ p.support` for a path `p`, then `(uniquePath hT u v).support ⊆ p.support`. -/
lemma uniquePath_support_subset_of_mem {T : SimpleGraph α} (hT : T.IsTree) {a b u v : α}
    {p : T.Walk a b} (hp : p.IsPath) (hu : u ∈ p.support) (hv : v ∈ p.support) :
    ∀ x ∈ (uniquePath hT u v).support, x ∈ p.support := by
  have hp1 := split_path_at_mem hT hp hu
  have hp2 : (p.dropUntil u hu).IsPath := hp.dropUntil hu
  have hp0 : (p.takeUntil u hu).IsPath := hp.takeUntil hu
  have hcov : v ∈ (p.takeUntil u hu).support ∨ v ∈ (p.dropUntil u hu).support := by
    have hsp := congrArg Walk.support (Walk.take_spec p hu)
    rw [Walk.support_append] at hsp
    have hv' : v ∈ (p.takeUntil u hu).support ++ (p.dropUntil u hu).support.tail := by
      rw [hsp]; exact hv
    rcases List.mem_append.mp hv' with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  rcases hcov with hv_left | hv_right
  · intro x hx
    have hsub := (split_path_at_mem hT hp0 hv_left).2.2 x (mem_support_uniquePath_symm hT hx)
    exact Walk.support_takeUntil_subset_support p hu hsub
  · intro x hx
    have hsub := (split_path_at_mem hT hp2 hv_right).2.1 x hx
    exact Walk.support_dropUntil_subset_support p hu hsub

/-- Concatenating two paths `p : T.Walk u m` and `q : T.Walk m v` whose supports meet only at `m`
    yields a path. -/
lemma append_isPath_of_inter_eq_mid {T : SimpleGraph α} {u m v : α}
    {p : T.Walk u m} {q : T.Walk m v} (hp : p.IsPath) (hq : q.IsPath)
    (hinter : ∀ x, x ∈ p.support → x ∈ q.support → x = m) :
    (p.append q).IsPath := by
  rw [Walk.isPath_def, Walk.support_append]
  refine List.Nodup.append hp.support_nodup (hq.support_nodup.tail) ?_
  intro x hxp hxq
  have hx_in_q : x ∈ q.support := List.mem_of_mem_tail hxq
  have hxm : x = m := hinter x hxp hx_in_q
  subst hxm
  have hqnodup := hq.support_nodup
  rw [← Walk.cons_tail_support q] at hqnodup
  simp only [List.nodup_cons] at hqnodup
  exact hqnodup.1 hxq

/-- Tree projection theorem: for any path `p : T.Walk a b` and any vertex `x : α`,
    there exists `m ∈ p.support` such that for EVERY `w ∈ p.support`,
    `T.dist w x = T.dist w m + T.dist m x` and `(uniquePath hT w x).support ⊆ p.support ∪ (uniquePath hT m x).support`. -/
theorem tree_proj {T : SimpleGraph α} (hT : T.IsTree) {a b : α} {p : T.Walk a b}
    (hp : p.IsPath) (x : α) :
    ∃ m ∈ p.support,
      (∀ y ∈ (uniquePath hT m x).support, y ∈ p.support → y = m) ∧
      (∀ w ∈ p.support, T.dist w x = T.dist w m + T.dist m x) := by
  have hne : p.support.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr p.start_mem_support⟩
  obtain ⟨m, hm_fin, hm_min⟩ := Finset.exists_min_image p.support.toFinset (fun v => T.dist v x) hne
  have hm : m ∈ p.support := List.mem_toFinset.mp hm_fin
  have hinter : ∀ y ∈ (uniquePath hT m x).support, y ∈ p.support → y = m := by
    intro y hy_r hy_p
    have hsplit := (split_path_at_mem hT (uniquePath_isPath hT m x) hy_r).1
    have hle := hm_min y (List.mem_toFinset.mpr hy_p)
    have hd0 : T.dist m y = 0 := by omega
    exact (hT.connected.dist_eq_zero_iff).mp hd0 |>.symm
  refine ⟨m, hm, hinter, ?_⟩
  intro w hw
  have hwm_sub := uniquePath_support_subset_of_mem hT hp hw hm
  have happ_path : ((uniquePath hT w m).append (uniquePath hT m x)).IsPath := by
    refine append_isPath_of_inter_eq_mid (uniquePath_isPath hT w m) (uniquePath_isPath hT m x) ?_
    intro y hy1 hy2
    exact hinter y hy2 (hwm_sub y hy1)
  have hlen := isPath_length_eq_dist hT happ_path
  rw [Walk.length_append, uniquePath_length_eq_dist, uniquePath_length_eq_dist] at hlen
  exact hlen.symm

/-- Distance along any path `p : T.Walk a b` between vertices at positions `i ≤ j ≤ p.length`. -/
lemma dist_getVert_of_isPath {T : SimpleGraph α} (hT : T.IsTree) :
    ∀ {a b : α} (p : T.Walk a b), p.IsPath → ∀ {i j : ℕ}, i ≤ j → j ≤ p.length →
      T.dist (p.getVert i) (p.getVert j) = j - i := by
  intro a b p
  induction p with
  | nil =>
    intro _ i j hij hj
    simp only [Walk.length_nil] at hj
    have hi : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi; subst hj0; simp
  | @cons u v w hadj q ih =>
    intro hp i j hij hj
    have hq : q.IsPath := (Walk.cons_isPath_iff hadj q).mp hp |>.1
    have hu_not_mem : u ∉ q.support := (Walk.cons_isPath_iff hadj q).mp hp |>.2
    cases i with
    | zero =>
      cases j with
      | zero => simp
      | succ k =>
        simp only [Walk.getVert_zero, Walk.getVert_cons_succ, Nat.sub_zero]
        have hk : k ≤ q.length := by simp only [Walk.length_cons] at hj; omega
        have hsub : ∀ x ∈ (uniquePath hT v (q.getVert k)).support, x ∈ q.support :=
          uniquePath_support_subset_of_mem hT hq q.start_mem_support (q.getVert_mem_support k)
        have hcons_path : (Walk.cons hadj (uniquePath hT v (q.getVert k))).IsPath := by
          rw [Walk.cons_isPath_iff]
          exact ⟨uniquePath_isPath hT v (q.getVert k), fun hmem => hu_not_mem (hsub u hmem)⟩
        have hlen := isPath_length_eq_dist hT hcons_path
        rw [Walk.length_cons, uniquePath_length_eq_dist] at hlen
        have hqk := ih hq (Nat.zero_le k) hk
        simp only [Walk.getVert_zero, Nat.sub_zero] at hqk
        omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [Walk.getVert_cons_succ, Nat.add_sub_add_right]
        have hj' : j' ≤ q.length := by simp only [Walk.length_cons] at hj; omega
        exact ih hq (by omega) hj'

/-- Every vertex in `p.support` equals `p.getVert i` for some `i ≤ p.length`. -/
lemma exists_getVert_of_mem_support {T : SimpleGraph α} {a b x : α} (p : T.Walk a b)
    (hx : x ∈ p.support) : ∃ i ≤ p.length, p.getVert i = x := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hx
    exact ⟨0, le_rfl, hx.symm⟩
  | @cons u v w hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hxq
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := ih hxq
      exact ⟨i + 1, Nat.succ_le_succ hi, rfl⟩

/-- `T.dist u v` is bounded by `T.diam` for a connected finite graph `T`. -/
lemma dist_le_diam_of_connected {T : SimpleGraph α} (hconn : T.Connected) (u v : α) :
    T.dist u v ≤ T.diam := by
  have : Nonempty α := hconn.nonempty
  exact T.dist_le_diam (T.connected_iff_ediam_ne_top.mp hconn)

/-- In a finite connected nonempty graph `T`, there exist vertices `a, b` with `T.dist a b = T.diam`. -/
lemma exists_diam_pair {T : SimpleGraph α} [Nonempty α] (_hconn : T.Connected) :
    ∃ a b : α, T.dist a b = T.diam :=
  T.exists_dist_eq_diam

/-- Eccentricity as a finite natural number bound: `T.eccent u ≤ k ↔ ∀ v, T.dist u v ≤ k`. -/
lemma eccent_eq_sup_dist {T : SimpleGraph α} [Nonempty α] (hconn : T.Connected) (u : α) :
    T.eccent u = ((Finset.univ.sup (fun v => T.dist u v) : ℕ) : ℕ∞) := by
  apply le_antisymm
  · rw [eccent_le_iff]
    intro v
    rw [← (hconn u v).coe_dist_eq_edist]
    exact_mod_cast Finset.le_sup (f := fun v => T.dist u v) (Finset.mem_univ v)
  · obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun v => T.dist u v)
    rw [hv, (hconn u v).coe_dist_eq_edist]
    exact edist_le_eccent

/-- On a diametral path `p` of length `D = T.diam`, `T.eccent (p.getVert i) = max i (D - i)` for `i ≤ D`,
    and every `x ∉ p.support` has `T.eccent x > (D + 1) / 2`. -/
lemma eccent_on_and_off_diam_path {T : SimpleGraph α} (hT : T.IsTree) {a b : α}
    (hab : T.dist a b = T.diam) :
    let p := uniquePath hT a b
    let D := T.diam
    (p.length = D) ∧
    (∀ i ≤ D, T.eccent (p.getVert i) = ((max i (D - i) : ℕ) : ℕ∞)) ∧
    (∀ x, x ∉ p.support → (((D + 1) / 2 : ℕ) : ℕ∞) < T.eccent x) := by
  have : Nonempty α := hT.connected.nonempty
  set p := uniquePath hT a b
  set D := T.diam
  have hp : p.IsPath := uniquePath_isPath hT a b
  have hplen : p.length = D := by rw [uniquePath_length_eq_dist, hab]
  refine ⟨hplen, ?_, ?_⟩
  · intro i hi
    rw [eccent_eq_sup_dist hT.connected]
    congr 1
    apply le_antisymm
    · apply Finset.sup_le
      intro x _
      obtain ⟨m, hm, -, hproj⟩ := tree_proj hT hp x
      obtain ⟨k, hk, rfl⟩ := exists_getVert_of_mem_support p hm
      have hkx := hproj (p.getVert i) (p.getVert_mem_support i)
      have hax := hproj a p.start_mem_support
      have hbx := hproj b p.end_mem_support
      have hda : T.dist a (p.getVert k) = k := by
        have := dist_getVert_of_isPath hT p hp (Nat.zero_le k) hk
        simpa [Walk.getVert_zero] using this
      have hdb : T.dist b (p.getVert k) = D - k := by
        rw [SimpleGraph.dist_comm]
        have := dist_getVert_of_isPath hT p hp hk le_rfl
        rw [Walk.getVert_length, hplen] at this
        exact this
      have hdi : T.dist (p.getVert i) (p.getVert k) = if i ≤ k then k - i else i - k := by
        split_ifs with hik
        · exact dist_getVert_of_isPath hT p hp hik hk
        · rw [SimpleGraph.dist_comm]
          exact dist_getVert_of_isPath hT p hp (by omega) (by omega)
      have hax_le : T.dist a x ≤ D := dist_le_diam_of_connected hT.connected a x
      have hbx_le : T.dist b x ≤ D := dist_le_diam_of_connected hT.connected b x
      rw [hda] at hax
      rw [hdb] at hbx
      rw [hdi] at hkx
      have hkD : k ≤ D := by omega
      split_ifs at hkx <;> omega
    · have h1 : i ≤ Finset.univ.sup (fun v => T.dist (p.getVert i) v) := by
        have hda : T.dist (p.getVert i) a = i := by
          rw [SimpleGraph.dist_comm]
          have := dist_getVert_of_isPath hT p hp (Nat.zero_le i) (by omega)
          simpa [Walk.getVert_zero] using this
        calc i = T.dist (p.getVert i) a := hda.symm
          _ ≤ Finset.univ.sup (fun v => T.dist (p.getVert i) v) :=
              Finset.le_sup (f := fun v => T.dist (p.getVert i) v) (Finset.mem_univ a)
      have h2 : D - i ≤ Finset.univ.sup (fun v => T.dist (p.getVert i) v) := by
        have hdb : T.dist (p.getVert i) b = D - i := by
          have := dist_getVert_of_isPath hT p hp (by omega : i ≤ p.length) le_rfl
          rw [Walk.getVert_length, hplen] at this
          exact this
        calc D - i = T.dist (p.getVert i) b := hdb.symm
          _ ≤ Finset.univ.sup (fun v => T.dist (p.getVert i) v) :=
              Finset.le_sup (f := fun v => T.dist (p.getVert i) v) (Finset.mem_univ b)
      exact max_le h1 h2
  · intro x hx
    rw [eccent_eq_sup_dist hT.connected]
    norm_cast
    obtain ⟨m, hm, -, hproj⟩ := tree_proj hT hp x
    obtain ⟨k, hk, rfl⟩ := exists_getVert_of_mem_support p hm
    have hmx_pos : 0 < T.dist (p.getVert k) x := by
      apply (hT.connected (p.getVert k) x).pos_dist_of_ne
      intro heq; rw [← heq] at hx; exact hx hm
    have hax := hproj a p.start_mem_support
    have hbx := hproj b p.end_mem_support
    have hda : T.dist a (p.getVert k) = k := by
      have := dist_getVert_of_isPath hT p hp (Nat.zero_le k) hk
      simpa [Walk.getVert_zero] using this
    have hdb : T.dist b (p.getVert k) = D - k := by
      rw [SimpleGraph.dist_comm]
      have := dist_getVert_of_isPath hT p hp hk le_rfl
      rw [Walk.getVert_length, hplen] at this
      exact this
    have h1 : T.dist x a ≤ Finset.univ.sup (fun v => T.dist x v) :=
      Finset.le_sup (f := fun v => T.dist x v) (Finset.mem_univ a)
    have h2 : T.dist x b ≤ Finset.univ.sup (fun v => T.dist x v) :=
      Finset.le_sup (f := fun v => T.dist x v) (Finset.mem_univ b)
    rw [SimpleGraph.dist_comm] at h1 h2
    have hkD : k ≤ D := by omega
    omega

/-- In a tree with `2 < Fintype.card α`, the diameter is at least `2`. -/
lemma two_le_diam_of_tree {T : SimpleGraph α} (hT : T.IsTree) (hn : 2 < Fintype.card α) :
    2 ≤ T.diam := by
  by_contra hlt
  push Not at hlt
  have h1 : ∀ u v : α, T.dist u v ≤ 1 := fun u v =>
    le_trans (dist_le_diam_of_connected hT.connected u v) (by omega)
  -- Then any three distinct vertices form a triangle, contradicting acyclicity!
  have hcard : 3 ≤ Fintype.card α := hn
  obtain ⟨u, v, w, huv, huw, hvw⟩ : ∃ u v w : α, u ≠ v ∧ u ≠ w ∧ v ≠ w := by
    have h3 : 2 < (Finset.univ : Finset α).card := by simpa using hn
    obtain ⟨u, -⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ : Finset α).card)
    have h2 : 1 < (Finset.univ.erase u).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u)]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase u).card)
    have h1' : 0 < ((Finset.univ.erase u).erase v).card := by
      rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp h1'
    exact ⟨u, v, w, (Finset.mem_erase.mp hv).1.symm,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1.symm, (Finset.mem_erase.mp hw).1.symm⟩
  have hadj_of_ne : ∀ x y : α, x ≠ y → T.Adj x y := by
    intro x y hxy
    have hd : T.dist x y ≤ 1 := h1 x y
    have hpos : 0 < T.dist x y := (hT.connected x y).pos_dist_of_ne hxy
    have heq1 : T.dist x y = 1 := by omega
    have hed1 : T.edist x y = 1 := by
      rw [← (hT.connected x y).coe_dist_eq_edist, heq1]; rfl
    exact edist_eq_one_iff_adj.mp hed1
  let c : T.Walk u u := Walk.cons (hadj_of_ne u v huv)
    (Walk.cons (hadj_of_ne v w hvw) (Walk.cons (hadj_of_ne w u huw.symm) Walk.nil))
  have hc : c.IsCycle := by
    rw [Walk.isCycle_def]
    refine ⟨(Walk.isTrail_def c).2 (by simp [c, Sym2.eq_iff, huv, huw, hvw, huv.symm, huw.symm, hvw.symm]),
      by simp [c], by simp [c, hvw, huw.symm, huv.symm]⟩
  exact hT.isAcyclic c hc

/-- Exact Tree Bicenter Characterization:
    For any finite tree `T` with `2 < Fintype.card α` and `D = T.diam ≥ 2`:
    - Even `D = 2 * r`: `T.center.ncard = 1` and `∃ c, ∀ v, T.dist c v ≤ r`.
    - Odd `D = 2 * r - 1` (`2 ≤ r`): `T.center.ncard = 2` and `∃ c₁ c₂, T.Adj c₁ c₂`
      such that `S₁ = {v | T.dist c₁ v < T.dist c₂ v}` and `S₂ = {v | T.dist c₂ v < T.dist c₁ v}`
      partition `Finset.univ`, satisfy `cᵢ ∈ Sᵢ`, `2 ≤ Sᵢ.card`, are path-closed from `cᵢ`,
      and satisfy `∀ v ∈ Sᵢ, T.dist cᵢ v ≤ r - 1`. -/
theorem tree_bicenter {T : SimpleGraph α} (hT : T.IsTree) (hn : 2 < Fintype.card α) :
    (Even T.diam ∧ T.center.ncard = 1 ∧ ∃ c : α, ∀ v : α, T.dist c v ≤ T.diam / 2) ∨
    (Odd T.diam ∧ T.center.ncard = 2 ∧
      ∃ c₁ c₂ : α, T.Adj c₁ c₂ ∧
        let S₁ := Finset.univ.filter fun v => T.dist c₁ v < T.dist c₂ v
        let S₂ := Finset.univ.filter fun v => T.dist c₂ v < T.dist c₁ v
        Disjoint S₁ S₂ ∧ S₁ ∪ S₂ = Finset.univ ∧
        c₁ ∈ S₁ ∧ c₂ ∈ S₂ ∧
        2 ≤ S₁.card ∧ 2 ≤ S₂.card ∧
        (∀ v ∈ S₁, ∀ u ∈ (uniquePath hT c₁ v).support, u ∈ S₁) ∧
        (∀ v ∈ S₂, ∀ u ∈ (uniquePath hT c₂ v).support, u ∈ S₂) ∧
        (∀ v ∈ S₁, T.dist c₁ v ≤ T.diam / 2) ∧
        (∀ v ∈ S₂, T.dist c₂ v ≤ T.diam / 2)) := by
  have : Nonempty α := hT.connected.nonempty
  have hD2 : 2 ≤ T.diam := two_le_diam_of_tree hT hn
  obtain ⟨a, b, hab⟩ := exists_diam_pair hT.connected
  obtain ⟨hplen, hecc_on, hecc_off⟩ := eccent_on_and_off_diam_path hT hab
  set p := uniquePath hT a b
  set D := T.diam
  have hp : p.IsPath := uniquePath_isPath hT a b
  -- First compute T.radius = ((D + 1) / 2 : ℕ)
  have hrad : T.radius = (((D + 1) / 2 : ℕ) : ℕ∞) := by
    apply le_antisymm
    · have hle : (D + 1) / 2 ≤ D := by omega
      have h1 := T.radius_le_eccent (u := p.getVert ((D + 1) / 2))
      rw [hecc_on ((D + 1) / 2) hle] at h1
      have hmax : max ((D + 1) / 2) (D - (D + 1) / 2) = (D + 1) / 2 := by omega
      rw [hmax] at h1
      exact h1
    · rw [radius]
      apply le_iInf
      intro v
      by_cases hv : v ∈ p.support
      · obtain ⟨i, hi, rfl⟩ := exists_getVert_of_mem_support p hv
        rw [hecc_on i (by omega)]
        norm_cast; omega
      · exact (hecc_off v hv).le
  rcases Nat.even_or_odd D with ⟨r, hr⟩ | ⟨r, hr⟩
  · -- Case 1: D = r + r (even)
    left
    have hD_half : D / 2 = r := by omega
    have hD1_half : (D + 1) / 2 = r := by omega
    have hcenter_eq : T.center = {p.getVert r} := by
      ext x
      rw [mem_center_iff, Set.mem_singleton_iff, hrad, hD1_half]
      constructor
      · intro hx
        by_cases hxp : x ∈ p.support
        · obtain ⟨i, hi, rfl⟩ := exists_getVert_of_mem_support p hxp
          rw [hecc_on i (by omega)] at hx
          have hmax : max i (D - i) = r := by exact_mod_cast hx
          have hir : i = r := by omega
          rw [hir]
        · exfalso
          have hgt := hecc_off x hxp
          rw [hD1_half] at hgt
          exact (lt_irrefl _ (hx ▸ hgt))
      · rintro rfl
        rw [hecc_on r (by omega)]
        congr 1; omega
    refine ⟨⟨r, hr⟩, ?_, p.getVert r, ?_⟩
    · rw [hcenter_eq, Set.ncard_singleton]
    · intro v
      have hecc_r : T.eccent (p.getVert r) = (r : ℕ∞) := by
        rw [hecc_on r (by omega)]; congr 1; omega
      have h1 : (T.dist (p.getVert r) v : ℕ∞) ≤ (r : ℕ∞) := by
        rw [(hT.connected (p.getVert r) v).coe_dist_eq_edist, ← hecc_r]
        exact edist_le_eccent
      rw [hD_half]
      exact_mod_cast h1
  · -- Case 2: D = 2 * r + 1 (odd, with r ≥ 1 since D ≥ 2)
    right
    have hr1 : 1 ≤ r := by omega
    have hD_half : D / 2 = r := by omega
    have hD1_half : (D + 1) / 2 = r + 1 := by omega
    set c₁ := p.getVert r
    set c₂ := p.getVert (r + 1)
    have hc_adj : T.Adj c₁ c₂ := by
      have hd1 : T.dist c₁ c₂ = 1 := by
        have := dist_getVert_of_isPath hT p hp (by omega : r ≤ r + 1) (by omega)
        simpa [c₁, c₂] using this
      have hed1 : T.edist c₁ c₂ = 1 := by
        rw [← (hT.connected c₁ c₂).coe_dist_eq_edist, hd1]; rfl
      exact edist_eq_one_iff_adj.mp hed1
    have hcenter_eq : T.center = {c₁, c₂} := by
      ext x
      rw [mem_center_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hrad, hD1_half]
      constructor
      · intro hx
        by_cases hxp : x ∈ p.support
        · obtain ⟨i, hi, rfl⟩ := exists_getVert_of_mem_support p hxp
          rw [hecc_on i (by omega)] at hx
          have hmax : max i (D - i) = r + 1 := by exact_mod_cast hx
          have hor : i = r ∨ i = r + 1 := by omega
          rcases hor with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exfalso
          have hgt := hecc_off x hxp
          rw [hD1_half] at hgt
          exact lt_irrefl _ (hx ▸ hgt)
      · rintro (rfl | rfl)
        · rw [hecc_on r (by omega)]; congr 1; omega
        · rw [hecc_on (r + 1) (by omega)]; congr 1; omega
    have hncard : T.center.ncard = 2 := by
      rw [hcenter_eq, Set.ncard_pair hc_adj.ne]
    refine ⟨⟨r, hr⟩, hncard, c₁, c₂, hc_adj, ?_⟩
    set S₁ := Finset.univ.filter fun v => T.dist c₁ v < T.dist c₂ v
    set S₂ := Finset.univ.filter fun v => T.dist c₂ v < T.dist c₁ v
    have hstep_adj : ∀ v : α, T.dist c₁ v = T.dist c₂ v + 1 ∨ T.dist c₂ v = T.dist c₁ v + 1 := by
      intro v
      have h := hT.dist_eq_dist_add_one_of_adj v hc_adj
      simpa [SimpleGraph.dist_comm] using h
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      omega
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext v
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases hstep_adj v with h | h <;> omega
    have hc1_mem : c₁ ∈ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.dist_self]
      exact (hT.connected c₂ c₁).pos_dist_of_ne hc_adj.ne.symm
    have hc2_mem : c₂ ∈ S₂ := by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.dist_self]
      exact (hT.connected c₁ c₂).pos_dist_of_ne hc_adj.ne
    have ha_mem : a ∈ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : T.dist c₁ a = r := by
        rw [SimpleGraph.dist_comm]; simpa [Walk.getVert_zero] using dist_getVert_of_isPath hT p hp (Nat.zero_le r) (by omega)
      have h2 : T.dist c₂ a = r + 1 := by
        rw [SimpleGraph.dist_comm]; simpa [Walk.getVert_zero] using dist_getVert_of_isPath hT p hp (Nat.zero_le (r + 1)) (by omega)
      omega
    have hb_mem : b ∈ S₂ := by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : T.dist c₂ b = r := by
        have h := dist_getVert_of_isPath hT p hp (by omega : r + 1 ≤ p.length) le_rfl
        rw [Walk.getVert_length, hplen] at h
        change T.dist c₂ b = D - (r + 1) at h; omega
      have h2 : T.dist c₁ b = r + 1 := by
        have h := dist_getVert_of_isPath hT p hp (by omega : r ≤ p.length) le_rfl
        rw [Walk.getVert_length, hplen] at h
        change T.dist c₁ b = D - r at h; omega
      omega
    have hca_ne : c₁ ≠ a := by
      intro heq
      have h1 : T.dist c₁ a = r := by
        rw [SimpleGraph.dist_comm]; simpa [Walk.getVert_zero] using dist_getVert_of_isPath hT p hp (Nat.zero_le r) (by omega)
      rw [heq, SimpleGraph.dist_self] at h1; omega
    have hcb_ne : c₂ ≠ b := by
      intro heq
      have h1 : T.dist c₂ b = r := by
        have h := dist_getVert_of_isPath hT p hp (by omega : r + 1 ≤ p.length) le_rfl
        rw [Walk.getVert_length, hplen] at h
        change T.dist c₂ b = D - (r + 1) at h; omega
      rw [heq, SimpleGraph.dist_self] at h1; omega
    have hS1_card : 2 ≤ S₁.card := by
      have hsub : ({c₁, a} : Finset α) ⊆ S₁ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({c₁, a} : Finset α).card := (Finset.card_pair hca_ne).symm
        _ ≤ S₁.card := Finset.card_le_card hsub
    have hS2_card : 2 ≤ S₂.card := by
      have hsub : ({c₂, b} : Finset α) ⊆ S₂ := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      calc 2 = ({c₂, b} : Finset α).card := (Finset.card_pair hcb_ne).symm
        _ ≤ S₂.card := Finset.card_le_card hsub
    have hclosed1 : ∀ v ∈ S₁, ∀ u ∈ (uniquePath hT c₁ v).support, u ∈ S₁ := by
      intro v hv u hu
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hsplit := (split_path_at_mem hT (uniquePath_isPath hT c₁ v) hu).1
      have htri := hT.connected.dist_triangle (u := c₂) (v := u) (w := v)
      rcases hstep_adj u with h | h <;> omega
    have hclosed2 : ∀ v ∈ S₂, ∀ u ∈ (uniquePath hT c₂ v).support, u ∈ S₂ := by
      intro v hv u hu
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have hsplit := (split_path_at_mem hT (uniquePath_isPath hT c₂ v) hu).1
      have htri := hT.connected.dist_triangle (u := c₁) (v := u) (w := v)
      rcases hstep_adj u with h | h <;> omega
    have hdepth1 : ∀ v ∈ S₁, T.dist c₁ v ≤ D / 2 := by
      intro v hv
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hecc2 : T.eccent c₂ = ((r + 1 : ℕ) : ℕ∞) := by
        rw [hecc_on (r + 1) (by omega)]; congr 1; omega
      have hle2 : T.dist c₂ v ≤ r + 1 := by
        have : (T.dist c₂ v : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := by
          rw [(hT.connected c₂ v).coe_dist_eq_edist, ← hecc2]; exact edist_le_eccent
        exact_mod_cast this
      rw [hD_half]; omega
    have hdepth2 : ∀ v ∈ S₂, T.dist c₂ v ≤ D / 2 := by
      intro v hv
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have hecc1 : T.eccent c₁ = ((r + 1 : ℕ) : ℕ∞) := by
        rw [hecc_on r (by omega)]; congr 1; omega
      have hle1 : T.dist c₁ v ≤ r + 1 := by
        have : (T.dist c₁ v : ℕ∞) ≤ ((r + 1 : ℕ) : ℕ∞) := by
          rw [(hT.connected c₁ v).coe_dist_eq_edist, ← hecc1]; exact edist_le_eccent
        exact_mod_cast this
      rw [hD_half]; omega
    exact ⟨hdisj, hunion, hc1_mem, hc2_mem, hS1_card, hS2_card, hclosed1, hclosed2, hdepth1, hdepth2⟩

end Solution.TreeGeometry
