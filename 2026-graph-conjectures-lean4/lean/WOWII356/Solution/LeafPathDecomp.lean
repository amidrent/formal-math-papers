import WOWII356.Challenge
import WOWII356.Solution.TreeGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Rooted Tree Leaf-Path Decomposition Lemma (Subtrack B — WOWII Conjecture 356)

Proves the Rooted Leaf-Path Decomposition Average-Depth Lemma inside a fixed finite tree `T`:
For any nonempty `S : Finset α`, root `ρ ∈ S`, and depth bound `d : ℕ` satisfying:
  - `2 ≤ S.card`,
  - `hconn : ∀ v ∈ S, ∀ u ∈ (uniquePath hT ρ v).support, u ∈ S`,
  - `hdepth : ∀ v ∈ S, T.dist ρ v ≤ d`,
let `L_S := S.filter (fun v => v ≠ ρ ∧ ∀ w ∈ S, T.Adj v w → T.dist ρ w < T.dist ρ v)`
and `I_S := S \ L_S`. Then:
  `2 * ∑ v ∈ I_S, distToSet T v (L_S : Set α) ≤ (d + 1) * I_S.card`.
-/

namespace Solution.LeafPathDecomp

open SimpleGraph Challenge Solution.TreeGeometry

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Non-root leaves of a rooted subtree `(S, ρ)` inside `T`: vertices `v ∈ S \ {ρ}`
    with no child (neighbor at strictly greater distance from `ρ`) in `S`. -/
noncomputable def nonRootLeaves {T : SimpleGraph α} (S : Finset α) (ρ : α) : Finset α :=
  open scoped Classical in
  S.filter fun v => v ≠ ρ ∧ ∀ w ∈ S, T.Adj v w → T.dist ρ w < T.dist ρ v

/-- Internal vertices of a rooted subtree `(S, ρ)` inside `T`: `S \ nonRootLeaves S ρ`. -/
noncomputable def internalVerts {T : SimpleGraph α} (S : Finset α) (ρ : α) : Finset α :=
  S \ nonRootLeaves (T := T) S ρ

lemma distToSet_le_dist_of_mem {T : SimpleGraph α} {v x : α} {A : Set α} (hx : x ∈ A) :
    distToSet T v A ≤ T.dist v x := by
  classical
  unfold distToSet
  have hx' : x ∈ A.toFinset := Set.mem_toFinset.mpr hx
  have hne : A.toFinset.Nonempty := ⟨x, hx'⟩
  simp only [hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hx')

lemma distToSet_anti_set {T : SimpleGraph α} {v : α} {A B : Set α}
    (hA : A.Nonempty) (hsub : A ⊆ B) :
    distToSet T v B ≤ distToSet T v A := by
  classical
  unfold distToSet
  obtain ⟨x, hx⟩ := hA
  have hA' : A.toFinset.Nonempty := ⟨x, Set.mem_toFinset.mpr hx⟩
  have hB' : B.toFinset.Nonempty := ⟨x, Set.mem_toFinset.mpr (hsub hx)⟩
  simp only [hB', hA', ↓reduceDIte]
  apply Finset.le_min'
  intro d hd
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Set.mem_toFinset.mpr (hsub (Set.mem_toFinset.mp hy))))

lemma pos_distToSet_of_not_mem {T : SimpleGraph α} (hT : T.IsTree) {v : α} {A : Set α}
    (hA : A.Nonempty) (hv : v ∉ A) :
    0 < distToSet T v A := by
  classical
  unfold distToSet
  obtain ⟨x, hx⟩ := hA
  have hA' : A.toFinset.Nonempty := ⟨x, Set.mem_toFinset.mpr hx⟩
  simp only [hA', ↓reduceDIte]
  rw [Finset.lt_min'_iff]
  intro d hd
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hd
  have huA : u ∈ A := Set.mem_toFinset.mp hu
  have hvu : v ≠ u := fun h => hv (h ▸ huA)
  exact (hT.connected v u).pos_dist_of_ne hvu

/-- If `T.Adj u v` and `T.dist ρ v = T.dist ρ u + 1`, then `u ∈ (uniquePath hT ρ v).support`
    and `uniquePath hT ρ v = (uniquePath hT ρ u).concat hadj`. -/
lemma mem_support_of_adj_dist_succ {T : SimpleGraph α} (hT : T.IsTree) {ρ u v : α}
    (hadj : T.Adj u v) (hdist : T.dist ρ v = T.dist ρ u + 1) :
    u ∈ (uniquePath hT ρ v).support ∧
    v ∉ (uniquePath hT ρ u).support := by
  have hv_not : v ∉ (uniquePath hT ρ u).support := by
    intro hv
    have hsp := (split_path_at_mem hT (uniquePath_isPath hT ρ u) hv).1
    omega
  have hconc : ((uniquePath hT ρ u).concat hadj).IsPath :=
    (uniquePath_isPath hT ρ u).concat hv_not hadj
  have heq : uniquePath hT ρ v = (uniquePath hT ρ u).concat hadj :=
    (eq_uniquePath hT hconc).symm
  refine ⟨?_, hv_not⟩
  rw [heq]
  exact Walk.support_subset_support_concat _ _ (Walk.end_mem_support _)

/-- In any rooted path-closed `S` with `ρ ∈ S` and `2 ≤ S.card`, there exists a non-root leaf `ℓ`. -/
lemma exists_nonRootLeaf {T : SimpleGraph α} (hT : T.IsTree) {S : Finset α} {ρ : α}
    (hρ : ρ ∈ S) (hcard : 2 ≤ S.card) :
    (nonRootLeaves (T := T) S ρ).Nonempty := by
  classical
  have hne : S.Nonempty := ⟨ρ, hρ⟩
  obtain ⟨ℓ, hℓS, hℓmax⟩ := Finset.exists_max_image S (fun v => T.dist ρ v) hne
  have hℓne : ℓ ≠ ρ := by
    intro heq
    have herase : 0 < (S.erase ρ).card := by rw [Finset.card_erase_of_mem hρ]; omega
    obtain ⟨w, hwE⟩ := Finset.card_pos.mp herase
    have hwS : w ∈ S := (Finset.mem_erase.mp hwE).2
    have hwne : w ≠ ρ := (Finset.mem_erase.mp hwE).1
    have hpos : 0 < T.dist ρ w := (hT.connected ρ w).pos_dist_of_ne hwne.symm
    have hle := hℓmax w hwS
    rw [heq, SimpleGraph.dist_self] at hle
    omega
  refine ⟨ℓ, Finset.mem_filter.mpr ⟨hℓS, hℓne, ?_⟩⟩
  intro w hwS hadj
  have hle := hℓmax w hwS
  rcases hT.dist_eq_dist_add_one_of_adj ρ hadj with h | h <;> omega

/-- Every non-root leaf of a rooted subtree `(S_c, c)` (inside `S`) is also a non-root leaf of `(S, ρ)`! -/
lemma subtree_leaves_and_internals {T : SimpleGraph α} (hT : T.IsTree)
    {S : Finset α} {ρ c : α} (_hρ : ρ ∈ S)
    (hconn : ∀ v ∈ S, ∀ u ∈ (uniquePath hT ρ v).support, u ∈ S)
    (hcS : c ∈ S) (hc_ne : c ≠ ρ) :
    let Sc := S.filter fun w => c ∈ (uniquePath hT ρ w).support
    c ∈ Sc ∧
    (∀ w ∈ Sc, T.dist ρ w = T.dist ρ c + T.dist c w) ∧
    (∀ w ∈ Sc, ∀ u ∈ (uniquePath hT c w).support, u ∈ Sc) ∧
    (∀ v ∈ Sc, ∀ w ∈ S, T.Adj v w → T.dist ρ v < T.dist ρ w → w ∈ Sc) ∧
    (nonRootLeaves (T := T) Sc c ⊆ nonRootLeaves (T := T) S ρ) ∧
    (2 ≤ Sc.card → internalVerts (T := T) S ρ ∩ Sc = internalVerts (T := T) Sc c) ∧
    (Sc.card = 1 → Disjoint (internalVerts (T := T) S ρ) Sc) := by
  classical
  set Sc := S.filter fun w => c ∈ (uniquePath hT ρ w).support
  have hc_mem : c ∈ Sc := Finset.mem_filter.mpr ⟨hcS, Walk.end_mem_support _⟩
  have hdist_add : ∀ w ∈ Sc, T.dist ρ w = T.dist ρ c + T.dist c w := by
    intro w hw
    exact ((split_path_at_mem hT (uniquePath_isPath hT ρ w) (Finset.mem_filter.mp hw).2).1).symm
  have hsub_conn : ∀ w ∈ Sc, ∀ u ∈ (uniquePath hT c w).support, u ∈ Sc := by
    intro w hw u hu
    have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
    have hcw : c ∈ (uniquePath hT ρ w).support := (Finset.mem_filter.mp hw).2
    have hu_in_rw : u ∈ (uniquePath hT ρ w).support :=
      (split_path_at_mem hT (uniquePath_isPath hT ρ w) hcw).2.2 u hu
    have huS : u ∈ S := hconn w hwS u hu_in_rw
    -- Show c ∈ (uniquePath hT ρ u).support!
    have hcu_dist : T.dist ρ c + T.dist c u = T.dist ρ u := by
      have h1 := (split_path_at_mem hT (uniquePath_isPath hT ρ w) hcw).1
      have h2 := (split_path_at_mem hT (uniquePath_isPath hT ρ w) hu_in_rw).1
      have h3 := (split_path_at_mem hT (uniquePath_isPath hT c w) hu).1
      omega
    have hdu : (uniquePath hT ρ c).length + (uniquePath hT c u).length = (uniquePath hT ρ u).length := by
      simp only [uniquePath_length_eq_dist]; exact hcu_dist
    -- Since c is in uniquePath ρ w and u is in uniquePath c w, uniquePath ρ c and uniquePath c u meet only at c
    have hinter : ∀ x, x ∈ (uniquePath hT ρ c).support → x ∈ (uniquePath hT c u).support → x = c := by
      intro x hx1 hx2
      have hsp1 := (split_path_at_mem hT (uniquePath_isPath hT ρ c) hx1).1
      have hsp2 := (split_path_at_mem hT (uniquePath_isPath hT c u) hx2).1
      have htri := hT.connected.dist_triangle (u := ρ) (v := x) (w := u)
      have hd0 : T.dist x c = 0 := by rw [SimpleGraph.dist_comm] at hsp2; omega
      exact (hT.connected.dist_eq_zero_iff).mp hd0
    have happ_path : ((uniquePath hT ρ c).append (uniquePath hT c u)).IsPath :=
      append_isPath_of_inter_eq_mid (uniquePath_isPath hT ρ c) (uniquePath_isPath hT c u) hinter
    have heq := (eq_uniquePath hT happ_path).symm
    refine Finset.mem_filter.mpr ⟨huS, ?_⟩
    rw [heq, Walk.support_append]
    exact List.mem_append_left _ (Walk.end_mem_support _)
  have hchild_in_Sc : ∀ v ∈ Sc, ∀ w ∈ S, T.Adj v w → T.dist ρ v < T.dist ρ w → w ∈ Sc := by
    intro v hv w hwS hadj hlt
    have hdist : T.dist ρ w = T.dist ρ v + 1 := by
      rcases hT.dist_eq_dist_add_one_of_adj ρ hadj with h | h <;> omega
    have ⟨hv_in_rw, _⟩ := mem_support_of_adj_dist_succ hT hadj hdist
    have hc_in_rv : c ∈ (uniquePath hT ρ v).support := (Finset.mem_filter.mp hv).2
    have hc_in_rw : c ∈ (uniquePath hT ρ w).support :=
      (split_path_at_mem hT (uniquePath_isPath hT ρ w) hv_in_rw).2.1 c hc_in_rv
    exact Finset.mem_filter.mpr ⟨hwS, hc_in_rw⟩
  have hleaves_sub : nonRootLeaves (T := T) Sc c ⊆ nonRootLeaves (T := T) S ρ := by
    intro v hv
    rw [nonRootLeaves, Finset.mem_filter] at hv ⊢
    rcases hv with ⟨hvSc, hvc, hnochild⟩
    have hvS : v ∈ S := (Finset.mem_filter.mp hvSc).1
    have hv_ne_ρ : v ≠ ρ := by
      intro heq
      have h1 := hdist_add v hvSc
      rw [heq, SimpleGraph.dist_self] at h1
      have hc_pos : 0 < T.dist ρ c := (hT.connected ρ c).pos_dist_of_ne hc_ne.symm
      omega
    refine ⟨hvS, hv_ne_ρ, ?_⟩
    intro w hwS hadj
    by_contra hnotlt
    push Not at hnotlt
    have hlt : T.dist ρ v < T.dist ρ w := by
      rcases hT.dist_eq_dist_add_one_of_adj ρ hadj with h | h <;> omega
    have hwSc : w ∈ Sc := hchild_in_Sc v hvSc w hwS hadj hlt
    have hlt_c := hnochild w hwSc hadj
    have hd1 := hdist_add v hvSc
    have hd2 := hdist_add w hwSc
    omega
  have hI_ge2 : 2 ≤ Sc.card → internalVerts (T := T) S ρ ∩ Sc = internalVerts (T := T) Sc c := by
    intro hcard
    ext v
    simp only [internalVerts, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨_, hv_notL⟩, hvSc⟩
      exact ⟨hvSc, fun h => hv_notL (hleaves_sub h)⟩
    · rintro ⟨hvSc, hv_notLc⟩
      have hvS : v ∈ S := (Finset.mem_filter.mp hvSc).1
      refine ⟨⟨hvS, ?_⟩, hvSc⟩
      intro hvL
      rw [nonRootLeaves, Finset.mem_filter] at hvL
      by_cases hvc : v = c
      · -- Since 2 ≤ Sc.card, c has a child in Sc, contradicting v ∈ nonRootLeaves S ρ!
        subst hvc
        have herase : 0 < (Sc.erase v).card := by rw [Finset.card_erase_of_mem hc_mem]; omega
        obtain ⟨u, huE⟩ := Finset.card_pos.mp herase
        have huSc : u ∈ Sc := (Finset.mem_erase.mp huE).2
        have hune : u ≠ v := (Finset.mem_erase.mp huE).1
        set q := uniquePath hT v u
        have hnotnil : ¬ q.Nil := Walk.not_nil_of_ne hune.symm
        set w := q.snd
        have hadj : T.Adj v w := q.adj_snd hnotnil
        have hwSc : w ∈ Sc := hsub_conn u huSc w (List.mem_of_mem_tail (q.snd_mem_tail_support hnotnil))
        have hwS : w ∈ S := (Finset.mem_filter.mp hwSc).1
        have hlt := hvL.2.2 w hwS hadj
        have hd_w := hdist_add w hwSc
        have hw_pos : 0 < T.dist v w := (hT.connected v w).pos_dist_of_ne hadj.ne
        omega
      · apply hv_notLc
        rw [nonRootLeaves, Finset.mem_filter]
        refine ⟨hvSc, hvc, ?_⟩
        intro w hwSc hadj
        have hlt := hvL.2.2 w (Finset.mem_filter.mp hwSc).1 hadj
        have hd1 := hdist_add v hvSc
        have hd2 := hdist_add w hwSc
        omega
  have hI_eq1 : Sc.card = 1 → Disjoint (internalVerts (T := T) S ρ) Sc := by
    intro hcard1
    rw [Finset.disjoint_right]
    intro v hvSc hvI
    have hveq : v = c := by
      have hsc_eq : Sc = {c} := Finset.card_eq_one.mp hcard1 |> fun ⟨x, hx⟩ => by
        have hcx : c = x := Finset.mem_singleton.mp (hx ▸ hc_mem)
        rw [hcx]; exact hx
      exact Finset.mem_singleton.mp (hsc_eq ▸ hvSc)
    subst hveq
    rw [internalVerts, Finset.mem_sdiff] at hvI
    apply hvI.2
    rw [nonRootLeaves, Finset.mem_filter]
    refine ⟨hcS, hc_ne, ?_⟩
    intro w hwS hadj
    by_contra hnotlt
    push Not at hnotlt
    have hlt : T.dist ρ v < T.dist ρ w := by
      rcases hT.dist_eq_dist_add_one_of_adj ρ hadj with h | h <;> omega
    have hwSc : w ∈ Sc := hchild_in_Sc v hc_mem w hwS hadj hlt
    have hsc_eq : Sc = {v} := Finset.card_eq_one.mp hcard1 |> fun ⟨x, hx⟩ => by
      have hcx : v = x := Finset.mem_singleton.mp (hx ▸ hc_mem)
      rw [hcx]; exact hx
    have hwv : w = v := Finset.mem_singleton.mp (hsc_eq ▸ hwSc)
    exact hadj.ne hwv.symm
  exact ⟨hc_mem, hdist_add, hsub_conn, hchild_in_Sc, hleaves_sub, hI_ge2, hI_eq1⟩

/-- Main Rooted Leaf-Path Decomposition Lemma (strong induction on `S.card`):
    for any path-closed rooted subtree `(S, ρ)` of depth `≤ d` with `2 ≤ S.card`,
      `2 * ∑ v ∈ internalVerts S ρ, distToSet T v (nonRootLeaves S ρ) ≤ (d + 1) * (internalVerts S ρ).card`. -/
theorem leaf_path_decomp {T : SimpleGraph α} (hT : T.IsTree) :
    ∀ n : ℕ, ∀ (S : Finset α) (ρ : α) (d : ℕ),
      S.card = n →
      ρ ∈ S →
      2 ≤ S.card →
      (∀ v ∈ S, ∀ u ∈ (uniquePath hT ρ v).support, u ∈ S) →
      (∀ v ∈ S, T.dist ρ v ≤ d) →
      2 * ∑ v ∈ internalVerts (T := T) S ρ, distToSet T v (nonRootLeaves (T := T) S ρ : Set α) ≤
        (d + 1) * (internalVerts (T := T) S ρ).card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S ρ d hScard hρ hcard hconn hdepth
    -- Pick a non-root leaf ℓ ∈ nonRootLeaves S ρ
    obtain ⟨ℓ, hℓL⟩ := exists_nonRootLeaf hT hρ hcard
    have hℓ_spec := Finset.mem_filter.mp hℓL
    have hℓS : ℓ ∈ S := hℓ_spec.1
    have hℓne : ℓ ≠ ρ := hℓ_spec.2.1
    set p := uniquePath hT ρ ℓ
    have hp : p.IsPath := uniquePath_isPath hT ρ ℓ
    set k := p.length
    have hk_eq : k = T.dist ρ ℓ := uniquePath_length_eq_dist hT ρ ℓ
    have hk_pos : 1 ≤ k := by
      have : 0 < T.dist ρ ℓ := (hT.connected ρ ℓ).pos_dist_of_ne hℓne.symm
      omega
    have hk_le_d : k ≤ d := by rw [hk_eq]; exact hdepth ℓ hℓS
    set Q := p.support.toFinset
    have hQ_sub_S : Q ⊆ S := fun u hu => hconn ℓ hℓS u (List.mem_toFinset.mp hu)
    have hQ_card : Q.card = k + 1 := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support]
    have hℓ_mem_Q : ℓ ∈ Q := List.mem_toFinset.mpr p.end_mem_support
    set Q0 := Q.erase ℓ
    have hQ0_card : Q0.card = k := by
      rw [Finset.card_erase_of_mem hℓ_mem_Q, hQ_card]; omega
    -- Every vertex of Q0 is internal (has a child along p in Q ⊆ S!)
    have hQ0_sub_I : Q0 ⊆ internalVerts (T := T) S ρ := by
      intro u hu
      have huQ : u ∈ Q := (Finset.mem_erase.mp hu).2
      have hune : u ≠ ℓ := (Finset.mem_erase.mp hu).1
      have huS : u ∈ S := hQ_sub_S huQ
      rw [internalVerts, Finset.mem_sdiff]
      refine ⟨huS, ?_⟩
      intro huL
      have huL_spec := Finset.mem_filter.mp huL
      obtain ⟨i, hi, rfl⟩ := exists_getVert_of_mem_support p (List.mem_toFinset.mp huQ)
      have hi_lt : i < k := by
        by_contra hge
        have hik : i = k := by omega
        subst hik; rw [Walk.getVert_length] at hune; exact hune rfl
      set w := p.getVert (i + 1)
      have hwS : w ∈ S := hQ_sub_S (List.mem_toFinset.mpr (p.getVert_mem_support (i + 1)))
      have hd1 : T.dist (p.getVert i) w = 1 := by
        have := dist_getVert_of_isPath hT p hp (Nat.le_succ i) (by omega)
        simpa [w] using this
      have hadj : T.Adj (p.getVert i) w := by
        have hed : T.edist (p.getVert i) w = 1 := by
          rw [← (hT.connected _ _).coe_dist_eq_edist, hd1]; rfl
        exact edist_eq_one_iff_adj.mp hed
      have hlt := huL_spec.2.2 w hwS hadj
      have hdi : T.dist ρ (p.getVert i) = i := by
        simpa [Walk.getVert_zero] using dist_getVert_of_isPath hT p hp (Nat.zero_le i) hi
      have hdw : T.dist ρ w = i + 1 := by
        simpa [Walk.getVert_zero] using dist_getVert_of_isPath hT p hp (Nat.zero_le (i + 1)) (by omega)
      omega
    -- Step 1: Bound the sum over Q0 by (d + 1) * Q0.card
    have hQ0_sum : 2 * ∑ v ∈ Q0, distToSet T v (nonRootLeaves (T := T) S ρ : Set α) ≤
        (d + 1) * Q0.card := by
      have hbij : Q0 = (Finset.range k).image (fun i => p.getVert i) := by
        ext x
        simp only [Q0, Q, Finset.mem_erase, List.mem_toFinset, Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨hxne, hxp⟩
          obtain ⟨i, hi, rfl⟩ := exists_getVert_of_mem_support p hxp
          have hilt : i < k := by
            by_contra hge; have hik : i = k := by omega
            subst hik; rw [Walk.getVert_length] at hxne; exact hxne rfl
          exact ⟨i, hilt, rfl⟩
        · rintro ⟨i, hilt, rfl⟩
          refine ⟨?_, p.getVert_mem_support i⟩
          intro heq
          have hd1 : T.dist ρ (p.getVert i) = i := by
            simpa [Walk.getVert_zero] using dist_getVert_of_isPath hT p hp (Nat.zero_le i) hilt.le
          rw [heq, ← hk_eq] at hd1; omega
      have hinj : Set.InjOn (fun i => p.getVert i) (Finset.range k : Set ℕ) := by
        intro i hi j hj heq
        simp only [Finset.coe_range, Set.mem_Iio] at hi hj
        have hdi : T.dist ρ (p.getVert i) = i := by
          simpa [Walk.getVert_zero] using dist_getVert_of_isPath hT p hp (Nat.zero_le i) hi.le
        have hdj : T.dist ρ (p.getVert j) = j := by
          simpa [Walk.getVert_zero] using dist_getVert_of_isPath hT p hp (Nat.zero_le j) hj.le
        dsimp only at heq
        rw [heq] at hdi; omega
      have hle_sum : ∑ v ∈ Q0, distToSet T v (nonRootLeaves (T := T) S ρ : Set α) ≤
          ∑ i ∈ Finset.range k, (k - i) := by
        rw [hbij, Finset.sum_image hinj]
        apply Finset.sum_le_sum
        intro i hi
        have hilt : i < k := Finset.mem_range.mp hi
        have hdist_ℓ : T.dist (p.getVert i) ℓ = k - i := by
          have := dist_getVert_of_isPath hT p hp hilt.le le_rfl
          rw [Walk.getVert_length] at this; exact this
        rw [← hdist_ℓ]
        exact distToSet_le_dist_of_mem (Finset.mem_coe.mpr hℓL)
      have harith : 2 * ∑ i ∈ Finset.range k, (k - i) = k * (k + 1) := by
        clear hle_sum hbij hinj
        induction k with
        | zero => simp
        | succ m ihm =>
          rw [Finset.sum_range_succ']
          simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
          nlinarith
      rw [hQ0_card]
      calc
        2 * ∑ v ∈ Q0, distToSet T v (nonRootLeaves (T := T) S ρ : Set α)
            ≤ 2 * ∑ i ∈ Finset.range k, (k - i) := Nat.mul_le_mul_left 2 hle_sum
        _ = k * (k + 1) := harith
        _ ≤ (d + 1) * k := by nlinarith
    -- Step 2: Partition S \ Q into descendant subtrees Sc for frontier children c ∈ C
    set C := (S \ Q).filter fun c => ∃ u ∈ Q, T.Adj u c
    let sub : α → Finset α := fun c => S.filter fun w => c ∈ (uniquePath hT ρ w).support
    -- Key characterization of frontier children c ∈ C: uniquePath ρ c stays inside Q until c!
    have hC_path : ∀ c ∈ C, ∀ x ∈ (uniquePath hT ρ c).support, x ≠ c → x ∈ Q := by
      intro c hc x hx hxne
      have hc_spec := Finset.mem_filter.mp hc
      have hc_notQ : c ∉ Q := (Finset.mem_sdiff.mp hc_spec.1).2
      obtain ⟨u, huQ, hadj⟩ := hc_spec.2
      have hc_not_ru : c ∉ (uniquePath hT ρ u).support := by
        intro hc_in
        have hsub := uniquePath_support_subset_of_mem hT hp p.start_mem_support (List.mem_toFinset.mp huQ)
        exact hc_notQ (List.mem_toFinset.mpr (hsub c hc_in))
      have hconc_path : ((uniquePath hT ρ u).concat hadj).IsPath :=
        (uniquePath_isPath hT ρ u).concat hc_not_ru hadj
      have heq : uniquePath hT ρ c = (uniquePath hT ρ u).concat hadj :=
        (eq_uniquePath hT hconc_path).symm
      rw [heq, Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx_ru | rfl
      · have hsub := uniquePath_support_subset_of_mem hT hp p.start_mem_support (List.mem_toFinset.mp huQ)
        exact List.mem_toFinset.mpr (hsub x hx_ru)
      · exact absurd rfl hxne
    have hsub_disj_Q : ∀ c ∈ C, Disjoint (sub c) Q := by
      intro c hc
      have hc_notQ : c ∉ Q := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc).1).2
      rw [Finset.disjoint_left]
      intro w hw hwQ
      have hc_in := (Finset.mem_filter.mp hw).2
      have hsub := uniquePath_support_subset_of_mem hT hp p.start_mem_support (List.mem_toFinset.mp hwQ)
      exact hc_notQ (List.mem_toFinset.mpr (hsub c hc_in))
    have hsub_pairwise : (C : Set α).PairwiseDisjoint sub := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro w hw₁ hw₂
      have hc1_in : c₁ ∈ (uniquePath hT ρ w).support := (Finset.mem_filter.mp hw₁).2
      have hc2_in : c₂ ∈ (uniquePath hT ρ w).support := (Finset.mem_filter.mp hw₂).2
      have hc1_notQ : c₁ ∉ Q := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc₁).1).2
      have hc2_notQ : c₂ ∉ Q := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hc₂).1).2
      obtain ⟨i₁, hi₁, hget1⟩ := exists_getVert_of_mem_support (uniquePath hT ρ w) hc1_in
      obtain ⟨i₂, hi₂, hget2⟩ := exists_getVert_of_mem_support (uniquePath hT ρ w) hc2_in
      have hd1 : T.dist ρ c₁ = i₁ := by
        rw [← hget1]; simpa [Walk.getVert_zero] using
          dist_getVert_of_isPath hT (uniquePath hT ρ w) (uniquePath_isPath hT ρ w) (Nat.zero_le i₁) hi₁
      have hd2 : T.dist ρ c₂ = i₂ := by
        rw [← hget2]; simpa [Walk.getVert_zero] using
          dist_getVert_of_isPath hT (uniquePath hT ρ w) (uniquePath_isPath hT ρ w) (Nat.zero_le i₂) hi₂
      rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · -- c₁ lies strictly before c₂ on uniquePath ρ w, hence c₁ ∈ (uniquePath ρ c₂).support!
        have hc1_in_rc2 : c₁ ∈ (uniquePath hT ρ c₂).support := by
          set htake := (uniquePath hT ρ w).takeUntil c₂ hc2_in
          have htake_eq : htake = uniquePath hT ρ c₂ :=
            eq_uniquePath hT ((uniquePath_isPath hT ρ w).takeUntil hc2_in)
          have htake_len : htake.length = i₂ := by
            rw [htake_eq, uniquePath_length_eq_dist, hd2]
          rw [← htake_eq]
          have hg := Walk.getVert_takeUntil hc2_in (by omega : i₁ ≤ htake.length)
          rw [hget1] at hg
          rw [← hg]
          exact htake.getVert_mem_support i₁
        exact hc1_notQ (hC_path c₂ hc₂ c₁ hc1_in_rc2 hne)
      · rw [← hget1, heq, hget2] at hne; exact hne rfl
      · have hc2_in_rc1 : c₂ ∈ (uniquePath hT ρ c₁).support := by
          set htake := (uniquePath hT ρ w).takeUntil c₁ hc1_in
          have htake_eq : htake = uniquePath hT ρ c₁ :=
            eq_uniquePath hT ((uniquePath_isPath hT ρ w).takeUntil hc1_in)
          have htake_len : htake.length = i₁ := by
            rw [htake_eq, uniquePath_length_eq_dist, hd1]
          rw [← htake_eq]
          have hg := Walk.getVert_takeUntil hc1_in (by omega : i₂ ≤ htake.length)
          rw [hget2] at hg
          rw [← hg]
          exact htake.getVert_mem_support i₂
        exact hc2_notQ (hC_path c₁ hc₁ c₂ hc2_in_rc1 hne.symm)
    have hcov_rem : S \ Q = C.biUnion sub := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_biUnion]
      constructor
      · rintro ⟨hwS, hw_notQ⟩
        obtain ⟨m, hm_p, hinter, _⟩ := tree_proj hT hp w
        have hmw_ne : m ≠ w := fun heq => hw_notQ (List.mem_toFinset.mpr (heq ▸ hm_p))
        set r := uniquePath hT m w
        have hr_notnil : ¬ r.Nil := Walk.not_nil_of_ne hmw_ne
        set c := r.snd
        have hmc_adj : T.Adj m c := r.adj_snd hr_notnil
        have hc_in_r : c ∈ r.support := List.mem_of_mem_tail (r.snd_mem_tail_support hr_notnil)
        have hc_ne_m : c ≠ m := hmc_adj.ne.symm
        have hc_notQ : c ∉ Q := fun hcQ => hc_ne_m (hinter c hc_in_r (List.mem_toFinset.mp hcQ))
        -- uniquePath ρ w = (uniquePath ρ m).append r
        have happ_path : ((uniquePath hT ρ m).append r).IsPath := by
          refine append_isPath_of_inter_eq_mid (uniquePath_isPath hT ρ m) (uniquePath_isPath hT m w) ?_
          intro y hy1 hy2
          exact hinter y hy2 (uniquePath_support_subset_of_mem hT hp p.start_mem_support hm_p y hy1)
        have heq_rw : uniquePath hT ρ w = (uniquePath hT ρ m).append r :=
          (eq_uniquePath hT happ_path).symm
        have hc_in_rw : c ∈ (uniquePath hT ρ w).support := by
          rw [heq_rw, Walk.support_append]
          exact List.mem_append_right _ (r.snd_mem_tail_support hr_notnil)
        have hcS : c ∈ S := hconn w hwS c hc_in_rw
        have hcC : c ∈ C := Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hcS, hc_notQ⟩, m, List.mem_toFinset.mpr hm_p, hmc_adj⟩
        exact ⟨c, hcC, Finset.mem_filter.mpr ⟨hwS, hc_in_rw⟩⟩
      · rintro ⟨c, hcC, hw_sub⟩
        have hwS : w ∈ S := (Finset.mem_filter.mp hw_sub).1
        have hw_notQ : w ∉ Q := Finset.disjoint_left.mp (hsub_disj_Q c hcC) hw_sub
        exact ⟨hwS, hw_notQ⟩
    -- Step 3: Partition internalVerts S ρ = Q0 ⊔ ⋃_{c ∈ C} (internalVerts S ρ ∩ sub c)
    have hI_part : internalVerts (T := T) S ρ =
        Q0 ∪ C.biUnion (fun c => internalVerts (T := T) S ρ ∩ sub c) := by
      ext v
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hvI
        have hvS : v ∈ S := (Finset.mem_sdiff.mp hvI).1
        by_cases hvQ : v ∈ Q
        · left
          refine Finset.mem_erase.mpr ⟨?_, hvQ⟩
          intro heq; subst heq
          exact (Finset.mem_sdiff.mp hvI).2 hℓL
        · right
          have hv_rem : v ∈ S \ Q := Finset.mem_sdiff.mpr ⟨hvS, hvQ⟩
          rw [hcov_rem, Finset.mem_biUnion] at hv_rem
          obtain ⟨c, hcC, hvc⟩ := hv_rem
          exact ⟨c, hcC, hvI, hvc⟩
      · rintro (hvQ0 | ⟨c, _, hvI, _⟩)
        · exact hQ0_sub_I hvQ0
        · exact hvI
    have hdisj_Q0_biU : Disjoint Q0 (C.biUnion (fun c => internalVerts (T := T) S ρ ∩ sub c)) := by
      rw [Finset.disjoint_right]
      intro v hv hvQ0
      rw [Finset.mem_biUnion] at hv
      obtain ⟨c, hcC, hv_inter⟩ := hv
      exact Finset.disjoint_left.mp (hsub_disj_Q c hcC) (Finset.mem_inter.mp hv_inter).2 (Finset.mem_erase.mp hvQ0).2
    have hpair_I : (C : Set α).PairwiseDisjoint (fun c => internalVerts (T := T) S ρ ∩ sub c) := by
      intro c₁ hc₁ c₂ hc₂ hne
      exact (hsub_pairwise hc₁ hc₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
    -- Step 4: Apply IH to each subtree `sub c` (c ∈ C)!
    have hsub_bound : ∀ c ∈ C,
        2 * ∑ v ∈ (internalVerts (T := T) S ρ ∩ sub c),
              distToSet T v (nonRootLeaves (T := T) S ρ : Set α) ≤
          (d + 1) * (internalVerts (T := T) S ρ ∩ sub c).card := by
      intro c hcC
      have hcS : c ∈ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hcC).1).1
      have hc_notQ : c ∉ Q := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hcC).1).2
      have hc_ne_ρ : c ≠ ρ := fun heq => hc_notQ (List.mem_toFinset.mpr (heq ▸ p.start_mem_support))
      obtain ⟨hc_mem, hdist_add, hsub_conn, _, hleaves_sub, hI_ge2, hI_eq1⟩ :=
        subtree_leaves_and_internals hT hρ hconn hcS hc_ne_ρ
      have hsc_pos : 1 ≤ (sub c).card := Finset.one_le_card.mpr ⟨c, hc_mem⟩
      by_cases hcard1 : (sub c).card = 1
      · have hdisj := hI_eq1 hcard1
        have hempty : internalVerts (T := T) S ρ ∩ sub c = ∅ :=
          Finset.disjoint_iff_inter_eq_empty.mp hdisj
        rw [hempty]; simp
      · have hcard2 : 2 ≤ (sub c).card := by omega
        have hlt_n : (sub c).card < n := by
          rw [← hScard]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have hρ_in : ρ ∈ sub c := heq ▸ hρ
          exact Finset.disjoint_left.mp (hsub_disj_Q c hcC) hρ_in
            (List.mem_toFinset.mpr p.start_mem_support)
        have hdepth_c : ∀ w ∈ sub c, T.dist c w ≤ d - 1 := by
          intro w hw
          have h1 := hdist_add w hw
          have h2 := hdepth w (Finset.mem_filter.mp hw).1
          have h3 : 1 ≤ T.dist ρ c := (hT.connected ρ c).pos_dist_of_ne hc_ne_ρ.symm
          omega
        have hIH := ih (sub c).card hlt_n (sub c) c (d - 1) rfl hc_mem hcard2 hsub_conn hdepth_c
        rw [hI_ge2 hcard2]
        have hLc_ne : (nonRootLeaves (T := T) (sub c) c : Set α).Nonempty := by
          obtain ⟨z, hz⟩ := exists_nonRootLeaf hT hc_mem hcard2
          exact ⟨z, Finset.mem_coe.mpr hz⟩
        have hsum_le :
            ∑ v ∈ internalVerts (T := T) (sub c) c, distToSet T v (nonRootLeaves (T := T) S ρ : Set α) ≤
            ∑ v ∈ internalVerts (T := T) (sub c) c, distToSet T v (nonRootLeaves (T := T) (sub c) c : Set α) := by
          apply Finset.sum_le_sum
          intro v _
          exact distToSet_anti_set hLc_ne (Finset.coe_subset.mpr hleaves_sub)
        have hd_le : (d - 1) + 1 ≤ d + 1 := by omega
        calc
          2 * ∑ v ∈ internalVerts (T := T) (sub c) c, distToSet T v (nonRootLeaves (T := T) S ρ : Set α)
              ≤ 2 * ∑ v ∈ internalVerts (T := T) (sub c) c,
                  distToSet T v (nonRootLeaves (T := T) (sub c) c : Set α) := Nat.mul_le_mul_left 2 hsum_le
          _ ≤ ((d - 1) + 1) * (internalVerts (T := T) (sub c) c).card := hIH
          _ ≤ (d + 1) * (internalVerts (T := T) (sub c) c).card := Nat.mul_le_mul_right _ hd_le
    -- Step 5: Combine Q0 and all subtrees sub c!
    rw [hI_part, Finset.sum_union hdisj_Q0_biU, Finset.card_union_of_disjoint hdisj_Q0_biU,
        Finset.sum_biUnion hpair_I, Finset.card_biUnion hpair_I, mul_add, mul_add]
    have hbiU_lhs :
        2 * ∑ c ∈ C, ∑ v ∈ (internalVerts (T := T) S ρ ∩ sub c),
              distToSet T v (nonRootLeaves (T := T) S ρ : Set α) =
        ∑ c ∈ C, 2 * ∑ v ∈ (internalVerts (T := T) S ρ ∩ sub c),
              distToSet T v (nonRootLeaves (T := T) S ρ : Set α) := Finset.mul_sum _ _ _
    have hbiU_rhs :
        (d + 1) * ∑ c ∈ C, (internalVerts (T := T) S ρ ∩ sub c).card =
        ∑ c ∈ C, (d + 1) * (internalVerts (T := T) S ρ ∩ sub c).card := Finset.mul_sum _ _ _
    have hbiU_sum :
        ∑ c ∈ C, 2 * ∑ v ∈ (internalVerts (T := T) S ρ ∩ sub c),
          distToSet T v (nonRootLeaves (T := T) S ρ : Set α) ≤
        ∑ c ∈ C, (d + 1) * (internalVerts (T := T) S ρ ∩ sub c).card :=
      Finset.sum_le_sum hsub_bound
    linarith

end Solution.LeafPathDecomp
