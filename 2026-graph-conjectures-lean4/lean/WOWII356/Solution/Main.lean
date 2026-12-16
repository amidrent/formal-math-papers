import WOWII356.Challenge
import WOWII356.Solution.TreeGeometry
import WOWII356.Solution.TotalDom
import WOWII356.Solution.LeafPathDecomp
import Mathlib.Tactic.Linarith

/-!
# Complete Resolution of WOWII Conjecture 356 (Subtrack B Main Assembly)

Combines:
  1. `Solution.TreeGeometry.tree_bicenter` (exact center size & subtree decomposition),
  2. `Solution.TotalDom.diam_add_one_le_two_mul_totalDom` (`T.diam + 1 ≤ 2 * γ_t(T)`),
  3. `Solution.LeafPathDecomp.leaf_path_decomp` (`2 * ∑_{v ∈ I_S} dist(v, L_S) ≤ (d + 1) * |I_S|`),
to prove `Challenge.wowii_conj356` unconditionally for every finite tree `T` on `n > 2` vertices.
-/

namespace Solution.Main

open SimpleGraph Challenge Solution.TreeGeometry Solution.TotalDom Solution.LeafPathDecomp

variable {α : Type} [Fintype α] [DecidableEq α]

/-- In a tree `T` with `2 < Fintype.card α`, `0 < distToSet T v L ↔ T.degree v ≠ 1`
    (equivalently `v ∉ L`), where `L = {v | T.degree v = 1}`. -/
lemma mem_P_iff_not_leaf {T : SimpleGraph α} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card α) (v : α) :
    let L : Set α := {u | T.degree u = 1}
    0 < distToSet T v L ↔ T.degree v ≠ 1 := by
  classical
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨ℓ, hℓ⟩ := hT.exists_vert_degree_one_of_nontrivial
  set L : Set α := {u | T.degree u = 1}
  have hLne : L.toFinset.Nonempty := ⟨ℓ, Set.mem_toFinset.mpr hℓ⟩
  constructor
  · intro hpos hdeg
    have hle : distToSet T v L ≤ T.dist v v := distToSet_le_dist_of_mem hdeg
    rw [SimpleGraph.dist_self] at hle
    omega
  · intro hne
    exact pos_distToSet_of_not_mem hT ⟨ℓ, hℓ⟩ hne

/-- In a tree `T` rooted at `ρ` with `2 ≤ T.degree ρ`, `nonRootLeaves Finset.univ ρ` equals
    the set of all degree-1 vertices `L = {u | T.degree u = 1}`. -/
lemma nonRootLeaves_univ_eq_leaves {T : SimpleGraph α} [DecidableRel T.Adj]
    (hT : T.IsTree) {ρ : α} (hdegρ : T.degree ρ ≠ 1) (_hn : 2 < Fintype.card α) :
    (nonRootLeaves (T := T) Finset.univ ρ : Set α) = {u | T.degree u = 1} := by
  classical
  ext v
  simp only [Finset.mem_coe, nonRootLeaves, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hvρ, hnochild⟩
    -- v ≠ ρ has a unique parent along uniquePath ρ v, and no children, hence degree = 1!
    set p := uniquePath hT ρ v
    have hp := uniquePath_isPath hT ρ v
    have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne hvρ.symm
    set par := p.penultimate
    have hadj_par : T.Adj par v := p.adj_penultimate hnotnil
    have hnf : T.neighborFinset v = {par} := by
      ext w
      rw [mem_neighborFinset, Finset.mem_singleton]
      constructor
      · intro hadj_vw
        have hlt : T.dist ρ w < T.dist ρ v := hnochild w trivial hadj_vw
        have hdist_eq : T.dist ρ v = T.dist ρ w + 1 := by
          rcases hT.dist_eq_dist_add_one_of_adj ρ hadj_vw with h | h <;> omega
        have ⟨hw_in_p, _⟩ := mem_support_of_adj_dist_succ hT hadj_vw.symm hdist_eq
        obtain ⟨i, hi, hget⟩ := exists_getVert_of_mem_support p hw_in_p
        have hdi : T.dist ρ w = i := by
          rw [← hget]; simpa [Walk.getVert_zero] using dist_getVert_of_isPath hT p hp (Nat.zero_le i) hi
        have hplen : p.length = T.dist ρ v := uniquePath_length_eq_dist hT ρ v
        have hi_eq : i = p.length - 1 := by omega
        rw [← hget, hi_eq]
      · rintro rfl; exact hadj_par.symm
    rw [SimpleGraph.degree, hnf, Finset.card_singleton]
  · intro hdeg1
    have hvρ : v ≠ ρ := fun h => hdegρ (h ▸ hdeg1)
    refine ⟨hvρ, ?_⟩
    intro w _ hadj_vw
    -- v has degree 1, so its unique neighbor must be its parent on uniquePath ρ v!
    set p := uniquePath hT ρ v
    have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne hvρ.symm
    set par := p.penultimate
    have hadj_par : T.Adj v par := (p.adj_penultimate hnotnil).symm
    have hw_eq_par : w = par := by
      have h1 : w ∈ T.neighborFinset v := (mem_neighborFinset T v w).mpr hadj_vw
      have h2 : par ∈ T.neighborFinset v := (mem_neighborFinset T v par).mpr hadj_par
      have hcard1 : (T.neighborFinset v).card = 1 := hdeg1
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard1
      have hw1 : w = x := Finset.mem_singleton.mp (hx ▸ h1)
      have hp1 : par = x := Finset.mem_singleton.mp (hx ▸ h2)
      rw [hw1, hp1]
    rw [hw_eq_par]
    have hpar_mem : par ∈ p.support := Walk.getVert_mem_support p (p.length - 1)
    have hsp := (split_path_at_mem hT (uniquePath_isPath hT ρ v) hpar_mem).1
    have hd_pos : 0 < T.dist par v := (hT.connected par v).pos_dist_of_ne hadj_par.ne.symm
    omega

/-- In a tree with `2 < Fintype.card α`, any center vertex has degree `≠ 1` (at least 2). -/
lemma center_degree_ne_one {T : SimpleGraph α} [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 2 < Fintype.card α) {c : α} (hc : ∀ v : α, T.dist c v ≤ T.diam / 2) :
    T.degree c ≠ 1 := by
  intro hdeg1
  have hD2 : 2 ≤ T.diam := two_le_diam_of_tree hT hn
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hdeg1 : (T.neighborFinset c).card = 1)
  have hcu : T.Adj c u := (mem_neighborFinset T c u).mp (hu.symm ▸ Finset.mem_singleton_self u)
  have hu_le : ∀ v : α, T.dist u v ≤ T.diam / 2 := by
    intro v
    by_cases hvc : v = c
    · rw [hvc]
      have hd1 : T.dist u c = 1 := by
        have hed : T.edist u c = 1 := edist_eq_one_iff_adj.mpr hcu.symm
        have hc' : (T.dist u c : ℕ∞) = 1 := by rw [(hT.connected u c).coe_dist_eq_edist, hed]
        exact_mod_cast hc'
      omega
    · set p := uniquePath hT c v
      have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hvc)
      have hsnd_adj : T.Adj c p.snd := p.adj_snd hnotnil
      have hsnd_eq : p.snd = u :=
        Finset.mem_singleton.mp (hu ▸ (mem_neighborFinset T c p.snd).mpr hsnd_adj)
      have hu_in : u ∈ p.support := hsnd_eq ▸ List.mem_of_mem_tail (p.snd_mem_tail_support hnotnil)
      have hsp := (split_path_at_mem hT (uniquePath_isPath hT c v) hu_in).1
      have hdu : 1 ≤ T.dist c u := (hT.connected c u).pos_dist_of_ne hcu.ne
      have hcv := hc v
      omega
  have : Nonempty α := hT.connected.nonempty
  obtain ⟨a, b, hab⟩ := exists_diam_pair hT.connected
  have ha_le : T.dist u a ≤ T.diam / 2 - 1 ∨ a = c := by
    by_cases hac : a = c
    · exact Or.inr hac
    · left
      set p := uniquePath hT c a
      have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hac)
      have hsnd_eq : p.snd = u :=
        Finset.mem_singleton.mp (hu ▸ (mem_neighborFinset T c p.snd).mpr (p.adj_snd hnotnil))
      have hu_in : u ∈ p.support := hsnd_eq ▸ List.mem_of_mem_tail (p.snd_mem_tail_support hnotnil)
      have hsp := (split_path_at_mem hT (uniquePath_isPath hT c a) hu_in).1
      have hdu : 1 ≤ T.dist c u := (hT.connected c u).pos_dist_of_ne hcu.ne
      have hca := hc a
      omega
  have hb_le : T.dist u b ≤ T.diam / 2 - 1 ∨ b = c := by
    by_cases hbc : b = c
    · exact Or.inr hbc
    · left
      set p := uniquePath hT c b
      have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hbc)
      have hsnd_eq : p.snd = u :=
        Finset.mem_singleton.mp (hu ▸ (mem_neighborFinset T c p.snd).mpr (p.adj_snd hnotnil))
      have hu_in : u ∈ p.support := hsnd_eq ▸ List.mem_of_mem_tail (p.snd_mem_tail_support hnotnil)
      have hsp := (split_path_at_mem hT (uniquePath_isPath hT c b) hu_in).1
      have hdu : 1 ≤ T.dist c u := (hT.connected c u).pos_dist_of_ne hcu.ne
      have hcb := hc b
      omega
  rcases ha_le with ha1 | rfl
  · rcases hb_le with hb1 | rfl
    · have htri := hT.connected.dist_triangle (u := a) (v := u) (w := b)
      rw [SimpleGraph.dist_comm (u := a) (v := u)] at htri
      omega
    · have hca := hc a; rw [SimpleGraph.dist_comm] at hca; omega
  · have hcb := hc b; omega

/-- Main theorem matching `Challenge.wowii_conj356` with zero statement drift and zero `sorry`. -/
theorem wowii_conj356 : Challenge.wowii_conj356 := by
  classical
  intro α _ _ T _ hT hn
  set L : Set α := {v | T.degree v = 1}
  set P := Finset.univ.filter fun v => 0 < distToSet T v L
  have hP_eq : P = Finset.univ.filter fun v => T.degree v ≠ 1 := by
    ext v
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_P_iff_not_leaf hT hn v
  have hgt_lb : T.diam + 1 ≤ 2 * totalDominationNumber T :=
    diam_add_one_le_two_mul_totalDom hT hn
  rcases tree_bicenter hT hn with ⟨⟨r, hr⟩, hC1, c, hc_dist⟩ |
      ⟨⟨r, hr⟩, hC2, c₁, c₂, hc_adj, hdisj, hunion, hc1_mem, hc2_mem, hS1_card, hS2_card,
        hclosed1, hclosed2, hdepth1, hdepth2⟩
  · -- Case 1: Even diameter D = 2 * r, |C| = 1
    have hD_half : T.diam / 2 = r := by omega
    have hdeg_c : T.degree c ≠ 1 := center_degree_ne_one hT hn hc_dist
    have hL_eq : (nonRootLeaves (T := T) Finset.univ c : Set α) = L :=
      nonRootLeaves_univ_eq_leaves hT hdeg_c hn
    have hI_eq : internalVerts (T := T) Finset.univ c = P := by
      ext v
      rw [hP_eq, internalVerts, Finset.mem_sdiff, Finset.mem_filter]
      have hmemL : v ∈ nonRootLeaves (T := T) Finset.univ c ↔ T.degree v = 1 := by
        have := Set.ext_iff.mp hL_eq v
        simpa [L] using this
      simp [hmemL]
    have hP_pos : 0 < P.card := Finset.card_pos.mpr ⟨c, by rw [hP_eq, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hdeg_c⟩⟩
    have hdecomp := leaf_path_decomp hT (Fintype.card α) Finset.univ c r Finset.card_univ
      (Finset.mem_univ c) (by simpa using (by omega : 2 ≤ Fintype.card α))
      (fun _ _ _ _ => Finset.mem_univ _) (fun v _ => by rw [← hD_half]; exact hc_dist v)
    rw [hL_eq, hI_eq] at hdecomp
    have hgt_ge : r + 1 ≤ totalDominationNumber T := by omega
    rw [hC1]
    have hP_posR : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP_pos
    rw [div_le_iff₀ hP_posR]
    change ((1 : ℕ) : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) ≤
      (totalDominationNumber T : ℝ) * (P.card : ℝ)
    rw [Nat.cast_one]
    have h1 : (2 : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (P.card : ℝ) := by
      exact_mod_cast hdecomp
    have h2 : ((r + 1 : ℕ) : ℝ) ≤ (totalDominationNumber T : ℝ) := by exact_mod_cast hgt_ge
    nlinarith
  · -- Case 2: Odd diameter D = 2 * r + 1 (r ≥ 1), |C| = 2, split into S₁ and S₂ of depth ≤ r
    set S₁ := Finset.univ.filter fun v => T.dist c₁ v < T.dist c₂ v
    set S₂ := Finset.univ.filter fun v => T.dist c₂ v < T.dist c₁ v
    have hD_half : T.diam / 2 = r := by omega
    have hgt_ge : r + 1 ≤ totalDominationNumber T := by omega
    -- Show nonRootLeaves Sᵢ cᵢ ⊆ L and internalVerts Sᵢ cᵢ = P ∩ Sᵢ!
    have hS_leaves : ∀ (S : Finset α) (ρ opt : α),
        T.Adj ρ opt →
        S = Finset.univ.filter (fun v => T.dist ρ v < T.dist opt v) →
        ρ ∈ S → 2 ≤ S.card →
        (nonRootLeaves (T := T) S ρ : Set α) ⊆ L ∧
        internalVerts (T := T) S ρ = P ∩ S := by
      intro S ρ opt hadj_ro hS_eq hρS hScard
      have hstep : ∀ v : α, T.dist ρ v = T.dist opt v + 1 ∨ T.dist opt v = T.dist ρ v + 1 := by
        intro v; simpa [SimpleGraph.dist_comm] using hT.dist_eq_dist_add_one_of_adj v hadj_ro
      have hdeg_ρ : T.degree ρ ≠ 1 := by
        have herase : 0 < (S.erase ρ).card := by rw [Finset.card_erase_of_mem hρS]; omega
        obtain ⟨u, huE⟩ := Finset.card_pos.mp herase
        have huS : u ∈ S := (Finset.mem_erase.mp huE).2
        have hune : u ≠ ρ := (Finset.mem_erase.mp huE).1
        set q := uniquePath hT ρ u
        have hnotnil : ¬ q.Nil := Walk.not_nil_of_ne hune.symm
        set w := q.snd
        have hadj_rw : T.Adj ρ w := q.adj_snd hnotnil
        have hw_ne_opt : w ≠ opt := by
          intro heq
          have huS' : T.dist ρ u < T.dist opt u := by
            rw [hS_eq, Finset.mem_filter] at huS; exact huS.2
          have hopt_in : opt ∈ q.support := heq ▸ List.mem_of_mem_tail (q.snd_mem_tail_support hnotnil)
          have hsp := (split_path_at_mem hT (uniquePath_isPath hT ρ u) hopt_in).1
          have hdo : 1 ≤ T.dist ρ opt := (hT.connected ρ opt).pos_dist_of_ne hadj_ro.ne
          omega
        have hsub : ({opt, w} : Finset α) ⊆ T.neighborFinset ρ := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with hxo | hxw
          · rw [hxo]; exact (mem_neighborFinset T ρ opt).mpr hadj_ro
          · rw [hxw]; exact (mem_neighborFinset T ρ w).mpr hadj_rw
        have h2 : 2 ≤ T.degree ρ := by
          rw [SimpleGraph.degree]
          calc 2 = ({opt, w} : Finset α).card := (Finset.card_pair hw_ne_opt.symm).symm
            _ ≤ (T.neighborFinset ρ).card := Finset.card_le_card hsub
        omega
      -- Every neighbor of v ∈ S \ {ρ} in T lies in S!
      have hnbr_in_S : ∀ v ∈ S, v ≠ ρ → ∀ w : α, T.Adj v w → w ∈ S := by
        intro v hvS hvne w hadj_vw
        rw [hS_eq, Finset.mem_filter] at hvS ⊢
        refine ⟨Finset.mem_univ w, ?_⟩
        by_contra hnotlt
        have hvo : T.dist ρ v < T.dist opt v := hvS.2
        have hv_eq : T.dist opt v = T.dist ρ v + 1 := by rcases hstep v with h | h <;> omega
        have hw_eq : T.dist ρ w = T.dist opt w + 1 := by rcases hstep w with h | h <;> omega
        have hr_step := hT.dist_eq_dist_add_one_of_adj ρ hadj_vw
        have ho_step := hT.dist_eq_dist_add_one_of_adj opt hadj_vw
        have hrw_succ : T.dist ρ w = T.dist ρ v + 1 := by
          rcases hr_step with h | h <;> rcases ho_step with h' | h' <;> omega
        -- uniquePath ρ w = (uniquePath ρ v).concat hadj_vw, AND also starts with hadj_ro via opt!
        have hopt_not_ow : ρ ∉ (uniquePath hT opt w).support := by
          intro hρin
          have hsp := (split_path_at_mem hT (uniquePath_isPath hT opt w) hρin).1
          have hdo : 1 ≤ T.dist opt ρ := (hT.connected opt ρ).pos_dist_of_ne hadj_ro.ne.symm
          omega
        have hcons_path : (Walk.cons hadj_ro (uniquePath hT opt w)).IsPath :=
          (Walk.cons_isPath_iff hadj_ro _).mpr ⟨uniquePath_isPath hT opt w, hopt_not_ow⟩
        have hopt_in_rw : opt ∈ (uniquePath hT ρ w).support := by
          rw [← eq_uniquePath hT hcons_path]
          exact List.mem_cons_of_mem _ (Walk.start_mem_support _)
        have ⟨_, hw_not_rv⟩ := mem_support_of_adj_dist_succ hT hadj_vw hrw_succ
        have hconc_path : ((uniquePath hT ρ v).concat hadj_vw).IsPath :=
          (uniquePath_isPath hT ρ v).concat hw_not_rv hadj_vw
        rw [← eq_uniquePath hT hconc_path, Walk.support_concat, List.mem_append, List.mem_singleton] at hopt_in_rw
        rcases hopt_in_rw with hopt_in_rv | hopt_eq_w
        · have hsp := (split_path_at_mem hT (uniquePath_isPath hT ρ v) hopt_in_rv).1
          have hdo : 1 ≤ T.dist ρ opt := (hT.connected ρ opt).pos_dist_of_ne hadj_ro.ne
          omega
        · have hd1 : T.dist ρ opt = 1 := by
            have hed : T.edist ρ opt = 1 := edist_eq_one_iff_adj.mpr hadj_ro
            have hc' : (T.dist ρ opt : ℕ∞) = 1 := by rw [(hT.connected ρ opt).coe_dist_eq_edist, hed]
            exact_mod_cast hc'
          rw [← hopt_eq_w] at hrw_succ
          have hrv0 : T.dist ρ v = 0 := by omega
          exact hvne ((hT.connected.dist_eq_zero_iff).mp hrv0).symm
      have hleaf_iff : ∀ v ∈ S, v ∈ nonRootLeaves (T := T) S ρ ↔ T.degree v = 1 := by
        intro v hvS
        simp only [nonRootLeaves, Finset.mem_filter]
        constructor
        · rintro ⟨_, hvne, hnochild⟩
          set p := uniquePath hT ρ v
          have hp := uniquePath_isPath hT ρ v
          have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne hvne.symm
          set par := p.penultimate
          have hadj_par : T.Adj par v := p.adj_penultimate hnotnil
          have hnf : T.neighborFinset v = {par} := by
            ext w; rw [mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hadj_vw
              have hwS := hnbr_in_S v hvS hvne w hadj_vw
              have hlt := hnochild w hwS hadj_vw
              have hdist_eq : T.dist ρ v = T.dist ρ w + 1 := by
                rcases hT.dist_eq_dist_add_one_of_adj ρ hadj_vw with h | h <;> omega
              have ⟨hw_in_p, _⟩ := mem_support_of_adj_dist_succ hT hadj_vw.symm hdist_eq
              obtain ⟨i, hi, hget⟩ := exists_getVert_of_mem_support p hw_in_p
              have hdi : T.dist ρ w = i := by
                rw [← hget]; simpa [Walk.getVert_zero] using dist_getVert_of_isPath hT p hp (Nat.zero_le i) hi
              have hplen : p.length = T.dist ρ v := uniquePath_length_eq_dist hT ρ v
              have hi_eq : i = p.length - 1 := by omega
              rw [← hget, hi_eq]
            · rintro rfl; exact hadj_par.symm
          rw [SimpleGraph.degree, hnf, Finset.card_singleton]
        · intro hdeg1
          have hvne : v ≠ ρ := fun h => hdeg_ρ (h ▸ hdeg1)
          refine ⟨hvS, hvne, ?_⟩
          intro w _ hadj_vw
          set p := uniquePath hT ρ v
          have hnotnil : ¬ p.Nil := Walk.not_nil_of_ne hvne.symm
          set par := p.penultimate
          have hadj_par : T.Adj v par := (p.adj_penultimate hnotnil).symm
          have hw_eq_par : w = par := by
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hdeg1 : (T.neighborFinset v).card = 1)
            have h1 : w = x := Finset.mem_singleton.mp (hx ▸ (mem_neighborFinset T v w).mpr hadj_vw)
            have h2 : par = x := Finset.mem_singleton.mp (hx ▸ (mem_neighborFinset T v par).mpr hadj_par)
            rw [h1, h2]
          rw [hw_eq_par]
          have hpar_mem : par ∈ p.support := Walk.getVert_mem_support p (p.length - 1)
          have hsp := (split_path_at_mem hT (uniquePath_isPath hT ρ v) hpar_mem).1
          have hd_pos : 0 < T.dist par v := (hT.connected par v).pos_dist_of_ne hadj_par.ne.symm
          omega
      refine ⟨?_, ?_⟩
      · intro v hv
        have hv' : v ∈ nonRootLeaves (T := T) S ρ := Finset.mem_coe.mp hv
        have hvS : v ∈ S := by
          simp only [nonRootLeaves, Finset.mem_filter] at hv'
          exact hv'.1
        exact (hleaf_iff v hvS).mp hv'
      · ext v
        rw [internalVerts, Finset.mem_sdiff, Finset.mem_inter, hP_eq, Finset.mem_filter]
        constructor
        · rintro ⟨hvS, hvnotL⟩
          exact ⟨⟨Finset.mem_univ v, fun hdeg1 => hvnotL ((hleaf_iff v hvS).mpr hdeg1)⟩, hvS⟩
        · rintro ⟨⟨_, hdegne⟩, hvS⟩
          exact ⟨hvS, fun hvL => hdegne ((hleaf_iff v hvS).mp hvL)⟩
    obtain ⟨hL1_sub, hI1_eq⟩ := hS_leaves S₁ c₁ c₂ hc_adj rfl hc1_mem hS1_card
    obtain ⟨hL2_sub, hI2_eq⟩ := hS_leaves S₂ c₂ c₁ hc_adj.symm rfl hc2_mem hS2_card
    have hdecomp1 := leaf_path_decomp hT S₁.card S₁ c₁ r rfl hc1_mem hS1_card hclosed1
      (fun v hv => by rw [← hD_half]; exact hdepth1 v hv)
    have hdecomp2 := leaf_path_decomp hT S₂.card S₂ c₂ r rfl hc2_mem hS2_card hclosed2
      (fun v hv => by rw [← hD_half]; exact hdepth2 v hv)
    have hL1_ne : (nonRootLeaves (T := T) S₁ c₁ : Set α).Nonempty := by
      obtain ⟨z, hz⟩ := exists_nonRootLeaf hT hc1_mem hS1_card
      exact ⟨z, Finset.mem_coe.mpr hz⟩
    have hL2_ne : (nonRootLeaves (T := T) S₂ c₂ : Set α).Nonempty := by
      obtain ⟨z, hz⟩ := exists_nonRootLeaf hT hc2_mem hS2_card
      exact ⟨z, Finset.mem_coe.mpr hz⟩
    have hsum1 : 2 * ∑ v ∈ P ∩ S₁, distToSet T v L ≤ (r + 1) * (P ∩ S₁).card := by
      rw [← hI1_eq]
      calc
        2 * ∑ v ∈ internalVerts (T := T) S₁ c₁, distToSet T v L
            ≤ 2 * ∑ v ∈ internalVerts (T := T) S₁ c₁,
                distToSet T v (nonRootLeaves (T := T) S₁ c₁ : Set α) := by
              apply Nat.mul_le_mul_left 2
              exact Finset.sum_le_sum fun v _ => distToSet_anti_set hL1_ne hL1_sub
        _ ≤ (r + 1) * (internalVerts (T := T) S₁ c₁).card := hdecomp1
    have hsum2 : 2 * ∑ v ∈ P ∩ S₂, distToSet T v L ≤ (r + 1) * (P ∩ S₂).card := by
      rw [← hI2_eq]
      calc
        2 * ∑ v ∈ internalVerts (T := T) S₂ c₂, distToSet T v L
            ≤ 2 * ∑ v ∈ internalVerts (T := T) S₂ c₂,
                distToSet T v (nonRootLeaves (T := T) S₂ c₂ : Set α) := by
              apply Nat.mul_le_mul_left 2
              exact Finset.sum_le_sum fun v _ => distToSet_anti_set hL2_ne hL2_sub
        _ ≤ (r + 1) * (internalVerts (T := T) S₂ c₂).card := hdecomp2
    have hP_union : P = (P ∩ S₁) ∪ (P ∩ S₂) := by
      rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ]
    have hP_disj : Disjoint (P ∩ S₁) (P ∩ S₂) :=
      hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hsum_all : 2 * ∑ v ∈ P, distToSet T v L ≤ (r + 1) * P.card := by
      rw [hP_union, Finset.sum_union hP_disj, Finset.card_union_of_disjoint hP_disj, mul_add, mul_add]
      linarith
    have hP_pos : 0 < P.card := by
      have hc1_in_I1 : c₁ ∈ internalVerts (T := T) S₁ c₁ := by
        rw [internalVerts, Finset.mem_sdiff]
        refine ⟨hc1_mem, ?_⟩
        intro hmem
        simp only [nonRootLeaves, Finset.mem_filter] at hmem
        exact hmem.2.1 rfl
      rw [hI1_eq] at hc1_in_I1
      exact Finset.card_pos.mpr ⟨c₁, (Finset.mem_inter.mp hc1_in_I1).1⟩
    rw [hC2]
    have hP_posR : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP_pos
    rw [div_le_iff₀ hP_posR]
    change ((2 : ℕ) : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) ≤
      (totalDominationNumber T : ℝ) * (P.card : ℝ)
    rw [Nat.cast_ofNat]
    have h1 : (2 : ℝ) * ((∑ v ∈ P, distToSet T v L : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (P.card : ℝ) := by
      exact_mod_cast hsum_all
    have h2 : ((r + 1 : ℕ) : ℝ) ≤ (totalDominationNumber T : ℝ) := by exact_mod_cast hgt_ge
    nlinarith

end Solution.Main
