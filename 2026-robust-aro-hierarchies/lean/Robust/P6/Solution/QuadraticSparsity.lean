import Robust.P6.Solution.DualCertificate

/-!
# Part III: Quadratic Sparsity Breakdown (`|support T A| ≥ minOptimalSupport T`)

Proves via complementary slackness of `dual_exact_identity_ge4` (and direct pinning at `T = 3`)
that EVERY feasible LDR `(a, A)` achieving `denseLdrValue T c h` must satisfy:
  - At `T = 3`: all 3 entries `(1,0), (2,0), (2,1)` are nonzero (`card = 3`).
  - At `T = 4`: all 6 entries are uniquely pinned and nonzero (`card = 6`).
  - At `T ≥ 5`: every strictly lower-triangular entry EXCEPT possibly `(3, 0)` and `(3, 1)`
    is strictly nonzero, forcing `(support T A).card ≥ T * (T - 1) / 2 - 2 = Θ(T²)`.
-/

noncomputable section

open scoped BigOperators
open Finset AroProofs.P6 Challenge Solution.PrimalPolicy Solution.DualCertificate

namespace Solution.QuadraticSparsity

/-- Helper: if a sum of nonnegative terms over a `Finset` is `0`, every term is `0`. -/
private lemma eq_zero_of_sum_nonneg_eq_zero {α : Type*} [DecidableEq α] {s : Finset α} {f : α → ℝ}
    (hnn : ∀ x ∈ s, 0 ≤ f x) (hsum : ∑ x ∈ s, f x = 0) {x : α} (hx : x ∈ s) :
    f x = 0 := by
  by_contra hne
  have hpos : 0 < f x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
  have hrest : 0 ≤ ∑ y ∈ s.erase x, f y := sum_nonneg fun y hy => hnn y (mem_of_mem_erase hy)
  have htot := add_sum_erase s f hx
  linarith

/-- Complementary slackness extraction from `dual_exact_identity_ge4` for ANY choice of
`costG` and `nnG` whenever `(a, A)` attains `denseLdrValue T c h`. -/
lemma comp_slackness_ge4 {T : ℕ} {c h : ℝ} (hT : 4 ≤ T) (hh : 0 < h) (hc : h < c)
    {a : ℕ → ℝ} {A : ℕ → ℕ → ℝ} (hf : Feasible T 2 (affine a A))
    (hopt : ∀ z, Adm T 2 z → J T c h (affine a A) z ≤ denseLdrValue T c h)
    (costG : DegreeOneTwoGraph (T - 3))
    (nnG : (i : ℕ) → 3 ≤ i → i < T → DegreeOneTwoGraph (i - 2)) :
    a 0 = 1 ∧ a 1 = 0 ∧ A 1 0 = 1 ∧
    A 2 0 = -a 2 ∧ A 2 1 = 1 - a 2 ∧
    (∀ i, 3 ≤ i → i < T → (∑ r ∈ range (i + 1), a r) + A i (i - 1) = 2) ∧
    (∀ (i : ℕ) (hi3 : 3 ≤ i) (hiT : i < T) (e : Fin (i - 2)),
      uAt a A i (pairPath ((nnG i hi3 hiT).u e) ((nnG i hi3 hiT).v e)) = 0) ∧
    (∀ e : Fin (T - 3), J T c h (affine a A) (pairPath (costG.u e) (costG.v e)) = denseLdrValue T c h) ∧
    J T c h (affine a A) (unitPath (T - 2)) = denseLdrValue T c h := by
  have hid := dual_exact_identity_ge4 hT hh hc a A costG nnG
  dsimp only at hid
  set D_s : ℝ := c + ((T : ℝ) - 1) * h
  have hT4R : (4 : ℝ) ≤ T := by exact_mod_cast hT
  have hDpos : 0 < D_s := by dsimp [D_s]; nlinarith
  have hDne : D_s ≠ 0 := ne_of_gt hDpos
  -- Nonnegativity of cost gaps (V* - J(z) ≥ 0)
  have hcg_e : ∀ e : Fin (T - 3),
      0 ≤ denseLdrValue T c h - J T c h (affine a A) (pairPath (costG.u e) (costG.v e)) := fun e =>
    sub_nonneg.mpr (hopt _ (pairPath_adm (costG.edge_lt e).ne
      ((costG.edge_lt e).trans (by have := costG.edge_le e; omega))
      (by have := costG.edge_le e; omega)))
  have hcg_last : 0 ≤ denseLdrValue T c h - J T c h (affine a A) (unitPath (T - 2)) :=
    sub_nonneg.mpr (hopt _ (unitPath_adm (by omega)))
  have hmass : (h / D_s) * ((T - 3 : ℕ) : ℝ) + (c + 2 * h) / D_s = 1 := by
    rw [Nat.cast_sub (by omega : 3 ≤ T)]; push_cast; field_simp [hDne]; dsimp [D_s]; ring
  -- Nonnegativity of all 7 slack blocks
  have h0_ge : 0 ≤ a 0 - 1 := sub_nonneg.mpr (affine_cover_zero hf (by omega))
  have h1_ge : 0 ≤ a 1 := by
    simpa [uAt_zero] using feasible_uAt_nonneg hf (z := 0) (by simp [Adm, D]) (i := 1) (by omega)
  have h2_ge : 0 ≤ a 0 + a 1 + A 1 0 - 2 := by
    have hcov := affine_pair_cover_ge hf (i := 1) (k := 0) (by omega) (by omega)
    simp only [sum_range_succ, sum_range_zero, zero_add, show Ico 1 2 = {1} from rfl, sum_singleton] at hcov
    linarith
  have h3_ge : 0 ≤ a 0 + a 1 + a 2 + A 1 0 + A 2 0 - 2 := by
    have hcov := affine_pair_cover_ge hf (i := 2) (k := 0) (by omega) (by omega)
    simp only [sum_range_succ, sum_range_zero, zero_add, show Ico 1 3 = {1, 2} from rfl,
      sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), sum_singleton] at hcov
    linarith
  have h4_ge : 0 ≤ a 0 + a 1 + a 2 + A 2 1 - 2 := by
    have hcov := affine_pair_cover_ge hf (i := 2) (k := 1) (by omega) (by omega)
    simp only [sum_range_succ, sum_range_zero, zero_add, show Ico 2 3 = {2} from rfl, sum_singleton] at hcov
    linarith
  have hc0_pos : 0 < c := hh.trans hc
  have hW_pos : ∀ i < T, 0 < orderWeight T c h i := fun i _ => by unfold orderWeight; positivity
  have hm_pos : ∀ k < T - 1, 0 < dualMarg T c h k := fun k _ => by
    unfold dualMarg; split_ifs <;> exact div_pos (by linarith) hDpos
  have h5_term : ∀ i ∈ Ico 3 T, 0 ≤ (orderWeight T c h i * dualMarg T c h (i - 1)) *
      ((∑ r ∈ range (i + 1), a r) + A i (i - 1) - 2) := by
    intro i hi; simp only [mem_Ico] at hi
    have hcov := affine_pair_cover_ge hf (i := i) (k := i - 1) (by omega) hi.2
    rw [show i - 1 + 1 = i by omega, show Ico i (i + 1) = {i} from by ext x; simp only [mem_Ico, mem_singleton]; omega, sum_singleton] at hcov
    exact mul_nonneg (mul_nonneg (hW_pos i hi.2).le (hm_pos (i - 1) (by omega)).le) (by linarith)
  have h6_term : ∀ i ∈ (Ico 3 T).attach, 0 ≤ (orderWeight T c h i.1 * (h / D_s)) *
      ∑ e : Fin (i.1 - 2),
        uAt a A i.1 (pairPath ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).u e)
                              ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).v e)) := by
    rintro ⟨i, hi⟩ _
    have hi3 : 3 ≤ i := (mem_Ico.mp hi).1
    have hiT : i < T := (mem_Ico.mp hi).2
    refine mul_nonneg (mul_nonneg (hW_pos i hiT).le (div_nonneg hh.le hDpos.le)) (sum_nonneg fun e _ => ?_)
    let Gi := nnG i hi3 hiT
    exact feasible_uAt_nonneg hf
      (pairPath_adm (Gi.edge_lt e).ne
        ((Gi.edge_lt e).trans (by have := Gi.edge_le e; omega))
        (by have := Gi.edge_le e; omega)) hiT
  have h5_ge : 0 ≤ ∑ i ∈ Ico 3 T, (orderWeight T c h i * dualMarg T c h (i - 1)) *
      ((∑ r ∈ range (i + 1), a r) + A i (i - 1) - 2) := sum_nonneg h5_term
  have h6_ge : 0 ≤ ∑ i ∈ (Ico 3 T).attach, (orderWeight T c h i.1 * (h / D_s)) *
      ∑ e : Fin (i.1 - 2),
        uAt a A i.1 (pairPath ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).u e)
                              ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).v e)) := sum_nonneg h6_term
  -- Cost-gap sum ≥ 0
  have hcg_sum_ge : 0 ≤ (h / D_s) * (∑ e : Fin (T - 3),
      (denseLdrValue T c h - J T c h (affine a A) (pairPath (costG.u e) (costG.v e)))) :=
    mul_nonneg (div_nonneg hh.le hDpos.le) (sum_nonneg fun e _ => hcg_e e)
  have hcg_last_ge : 0 ≤ ((c + 2 * h) / D_s) * (denseLdrValue T c h - J T c h (affine a A) (unitPath (T - 2))) :=
    mul_nonneg (div_nonneg (by linarith) hDpos.le) hcg_last
  -- Express (V* - LHS) = cost-gap sum + cost-gap last
  have hgap_id :
      (h / D_s) * (∑ e : Fin (T - 3),
        (denseLdrValue T c h - J T c h (affine a A) (pairPath (costG.u e) (costG.v e)))) +
      ((c + 2 * h) / D_s) * (denseLdrValue T c h - J T c h (affine a A) (unitPath (T - 2))) =
      denseLdrValue T c h -
        ((h / D_s) * (∑ e : Fin (T - 3), J T c h (affine a A) (pairPath (costG.u e) (costG.v e))) +
         ((c + 2 * h) / D_s) * J T c h (affine a A) (unitPath (T - 2))) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc _ = ((h / D_s) * ((T - 3 : ℕ) : ℝ) + (c + 2 * h) / D_s) * denseLdrValue T c h -
              ((h / D_s) * (∑ e : Fin (T - 3), J T c h (affine a A) (pairPath (costG.u e) (costG.v e))) +
               ((c + 2 * h) / D_s) * J T c h (affine a A) (unitPath (T - 2))) := by ring
      _ = _ := by rw [hmass, one_mul]
  -- Positive coefficients on blocks 0..4
  have hT2pos : 0 < c + ((T : ℝ) - 2) * h := by nlinarith
  have hc0 : 0 < h + h * (c + ((T : ℝ) - 2) * h) / D_s := by positivity
  have hc1 : 0 < h * (c + ((T : ℝ) - 2) * h) / D_s := by positivity
  have hc2 : 0 < h * (h / D_s) := by positivity
  have hc3 : 0 < orderWeight T c h 2 * (h / D_s) := mul_pos (hW_pos 2 (by omega)) (div_pos hh hDpos)
  -- Since sum of all 9 nonnegative blocks = 0, EVERY block equals 0 via pure linear arithmetic!
  have hn0 : 0 ≤ (h + h * (c + ((T : ℝ) - 2) * h) / D_s) * (a 0 - 1) := mul_nonneg hc0.le h0_ge
  have hn1 : 0 ≤ (h * (c + ((T : ℝ) - 2) * h) / D_s) * a 1 := mul_nonneg hc1.le h1_ge
  have hn2 : 0 ≤ (h * (h / D_s)) * (a 0 + a 1 + A 1 0 - 2) := mul_nonneg hc2.le h2_ge
  have hn3 : 0 ≤ (orderWeight T c h 2 * (h / D_s)) * (a 0 + a 1 + a 2 + A 1 0 + A 2 0 - 2) := mul_nonneg hc3.le h3_ge
  have hn4 : 0 ≤ (orderWeight T c h 2 * (h / D_s)) * (a 0 + a 1 + a 2 + A 2 1 - 2) := mul_nonneg hc3.le h4_ge
  have hb0 : a 0 - 1 = 0 := (mul_eq_zero.mp (by linarith [hid, hgap_id])).resolve_left (ne_of_gt hc0)
  have hb1 : a 1 = 0 := (mul_eq_zero.mp (by linarith [hid, hgap_id])).resolve_left (ne_of_gt hc1)
  have hb2 : a 0 + a 1 + A 1 0 - 2 = 0 := (mul_eq_zero.mp (by linarith [hid, hgap_id])).resolve_left (ne_of_gt hc2)
  have hb3 : a 0 + a 1 + a 2 + A 1 0 + A 2 0 - 2 = 0 := (mul_eq_zero.mp (by linarith [hid, hgap_id])).resolve_left (ne_of_gt hc3)
  have hb4 : a 0 + a 1 + a 2 + A 2 1 - 2 = 0 := (mul_eq_zero.mp (by linarith [hid, hgap_id])).resolve_left (ne_of_gt hc3)
  have hb5 : ∑ i ∈ Ico 3 T, (orderWeight T c h i * dualMarg T c h (i - 1)) *
      ((∑ r ∈ range (i + 1), a r) + A i (i - 1) - 2) = 0 := by linarith [hid, hgap_id]
  have hb6 : ∑ i ∈ (Ico 3 T).attach, (orderWeight T c h i.1 * (h / D_s)) *
      ∑ e : Fin (i.1 - 2),
        uAt a A i.1 (pairPath ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).u e)
                              ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).v e)) = 0 := by linarith [hid, hgap_id]
  have hb_ce : ∑ e : Fin (T - 3),
      (denseLdrValue T c h - J T c h (affine a A) (pairPath (costG.u e) (costG.v e))) = 0 := by
    have hpos : 0 < h / D_s := div_pos hh hDpos
    have hprod : (h / D_s) * ∑ e : Fin (T - 3),
        (denseLdrValue T c h - J T c h (affine a A) (pairPath (costG.u e) (costG.v e))) = 0 := by linarith [hid, hgap_id]
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hpos)
  have hb_cl : denseLdrValue T c h - J T c h (affine a A) (unitPath (T - 2)) = 0 := by
    have hpos : 0 < (c + 2 * h) / D_s := div_pos (by linarith) hDpos
    have hprod : ((c + 2 * h) / D_s) * (denseLdrValue T c h - J T c h (affine a A) (unitPath (T - 2))) = 0 := by
      linarith [hid, hgap_id]
    exact (mul_eq_zero.mp hprod).resolve_left (ne_of_gt hpos)
  refine ⟨by linarith, hb1, by linarith, by linarith, by linarith, ?_, ?_, ?_, by linarith⟩
  · intro i hi3 hiT
    have hzero := eq_zero_of_sum_nonneg_eq_zero h5_term hb5 (mem_Ico.mpr ⟨hi3, hiT⟩)
    have hpos : 0 < orderWeight T c h i * dualMarg T c h (i - 1) :=
      mul_pos (hW_pos i hiT) (hm_pos (i - 1) (by omega))
    have hsub := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hpos)
    linarith
  · intro i hi3 hiT e
    have hmem : (⟨i, mem_Ico.mpr ⟨hi3, hiT⟩⟩ : {x // x ∈ Ico 3 T}) ∈ (Ico 3 T).attach := mem_attach _ _
    have hzero := eq_zero_of_sum_nonneg_eq_zero h6_term hb6 hmem
    have hpos : 0 < orderWeight T c h i * (h / D_s) := mul_pos (hW_pos i hiT) (div_pos hh hDpos)
    have hsum0 := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hpos)
    exact eq_zero_of_sum_nonneg_eq_zero (fun e' _ =>
      feasible_uAt_nonneg hf (pairPath_adm ((nnG i hi3 hiT).edge_lt e').ne
        (((nnG i hi3 hiT).edge_lt e').trans (by have := (nnG i hi3 hiT).edge_le e'; omega))
        (by have := (nnG i hi3 hiT).edge_le e'; omega)) hiT) hsum0 (mem_univ e)
  · intro e
    have hzero := eq_zero_of_sum_nonneg_eq_zero (fun e' _ => hcg_e e') hb_ce (mem_univ e)
    linarith

/-- For ANY optimal LDR at `T ≥ 4`, EVERY cost slope `costSlope T c h A k` vanishes for `0 ≤ k ≤ T - 2`! -/
lemma optimal_costSlopes_zero {T : ℕ} {c h : ℝ} (hT : 4 ≤ T) (hh : 0 < h) (hc : h < c)
    {a : ℕ → ℝ} {A : ℕ → ℕ → ℝ} (hf : Feasible T 2 (affine a A))
    (hopt : ∀ z, Adm T 2 z → J T c h (affine a A) z ≤ denseLdrValue T c h) :
    (∑ i ∈ range T, orderWeight T c h i * a i) = denseLdrValue T c h ∧
    ∀ k < T - 1, costSlope T c h A k = 0 := by
  let costG := canonGraph (T - 3) (by omega)
  let nnG : (i : ℕ) → 3 ≤ i → i < T → DegreeOneTwoGraph (i - 2) :=
    fun i hi3 _ => canonGraph (i - 2) (by omega)
  obtain ⟨_, _, _, _, _, _, _, hJ_pair, hJ_last⟩ := comp_slackness_ge4 hT hh hc hf hopt costG nnG
  have hJ0_le : (∑ i ∈ range T, orderWeight T c h i * a i) ≤ denseLdrValue T c h := by
    rw [← J_zero_eq T c h a A]
    exact hopt 0 (by simp [Adm, D])
  rw [J_unit_eq (by omega : T - 2 < T)] at hJ_last
  -- For every k < T - 2, pairPath k (T - 2) ∈ Adm T 2 gives costSlope k ≤ 0!
  have hwk_le : ∀ k < T - 2, costSlope T c h A k ≤ 0 := by
    intro k hk
    have hp := hopt (pairPath k (T - 2)) (pairPath_adm (by omega) (by omega) (by omega))
    rw [J_pair_eq (by omega) (by omega) (by omega)] at hp
    linarith
  -- Pick edge 0 of costG: J(pairPath (u 0) (v 0)) = V*, while J(0) ≤ V* and both slopes ≤ 0!
  have he0 := hJ_pair ⟨0, by omega⟩
  have hu0 : costG.u ⟨0, by omega⟩ < T - 2 := by
    have hlt := costG.edge_lt ⟨0, by omega⟩; have hle := costG.edge_le ⟨0, by omega⟩; omega
  have hv0 : costG.v ⟨0, by omega⟩ < T - 2 := by
    have hle := costG.edge_le ⟨0, by omega⟩; omega
  rw [J_pair_eq (costG.edge_lt ⟨0, by omega⟩).ne (by omega) (by omega)] at he0
  have hJ0_eq : (∑ i ∈ range T, orderWeight T c h i * a i) = denseLdrValue T c h := by
    linarith [hwk_le _ hu0, hwk_le _ hv0]
  refine ⟨hJ0_eq, fun k hk => ?_⟩
  by_cases hlast : k = T - 2
  · subst hlast; linarith
  · have hk_lt : k < T - 2 := by omega
    -- Every k ≤ T - 3 has positive degree in costG, so some edge e contains k!
    have hex : ∃ e : Fin (T - 3), costG.u e = k ∨ costG.v e = k := by
      by_contra hall
      push Not at hall
      have hdeg0 : ∑ e : Fin (T - 3),
          ((if costG.u e = k then (1 : ℝ) else 0) + (if costG.v e = k then (1 : ℝ) else 0)) = 0 := by
        apply sum_eq_zero; intro e _
        obtain ⟨h1, h2⟩ := hall e; simp [h1, h2]
      have hdeg := costG.deg_eq k (by omega)
      rw [hdeg0] at hdeg
      split_ifs at hdeg <;> norm_num at hdeg
    obtain ⟨e, hek⟩ := hex
    have hJe := hJ_pair e
    have hue : costG.u e < T - 2 := by
      have hlt := costG.edge_lt e; have hle := costG.edge_le e; omega
    have hve : costG.v e < T - 2 := by have hle := costG.edge_le e; omega
    rw [J_pair_eq (costG.edge_lt e).ne (by omega) (by omega)] at hJe
    rcases hek with rfl | rfl <;> linarith [hwk_le _ hue, hwk_le _ hve]

/-- For ANY optimal LDR at `T ≥ 5` and ANY row `i ≥ 5`, permuting `nnG i` via `exists_graph_with_edge`
pins ALL off-diagonal slopes `A i k = -a i / 2` for every `k ≤ i - 2`! -/
lemma optimal_row_symm_ge5 {T : ℕ} {c h : ℝ} (hT : 5 ≤ T) (hh : 0 < h) (hc : h < c)
    {a : ℕ → ℝ} {A : ℕ → ℕ → ℝ} (hf : Feasible T 2 (affine a A))
    (hopt : ∀ z, Adm T 2 z → J T c h (affine a A) z ≤ denseLdrValue T c h)
    {i : ℕ} (hi5 : 5 ≤ i) (hiT : i < T) :
    ∀ k < i - 1, A i k = -a i / 2 := by
  -- First show that every pair (p, q) with p < q ≤ i - 2 and 2 ≤ q satisfies a i + A i p + A i q = 0.
  have hpair_zero : ∀ p q, p < q → q ≤ i - 2 → 2 ≤ q → a i + A i p + A i q = 0 := by
    intro p q hpq hqi hq2
    obtain ⟨G0, e0, hu0, hv0⟩ := exists_graph_with_edge (m := i - 2) hpq hqi hq2
    let costG := canonGraph (T - 3) (by omega)
    let nnG : (r : ℕ) → 3 ≤ r → r < T → DegreeOneTwoGraph (r - 2) := fun r hr3 _ =>
      if hri : r = i then hri ▸ G0 else canonGraph (r - 2) (by omega)
    obtain ⟨_, _, _, _, _, _, hnn, _, _⟩ := comp_slackness_ge4 (by omega) hh hc hf hopt costG nnG
    have he := hnn i (by omega) hiT e0
    have hnn_eq : nnG i (by omega) hiT = G0 := by simp [nnG]
    rw [hnn_eq, hu0, hv0, uAt_pair hpq.ne (by omega) (by omega)] at he
    exact he
  -- Since i ≥ 5, i - 2 ≥ 3, so vertices 0, 1, 2, 3 ≤ i - 2 all exist!
  have h02 := hpair_zero 0 2 (by omega) (by omega) (by omega)
  have h12 := hpair_zero 1 2 (by omega) (by omega) (by omega)
  have h03 := hpair_zero 0 3 (by omega) (by omega) (by omega)
  have h23 := hpair_zero 2 3 (by omega) (by omega) (by omega)
  intro k hk
  have hkm : k ≤ i - 2 := by omega
  rcases lt_or_ge k 4 with hk4 | hk4
  · interval_cases k <;> linarith
  · have h0k := hpair_zero 0 k (by omega) hkm (by omega)
    have h2k := hpair_zero 2 k (by omega) hkm (by omega)
    linarith

/-- Backward induction from `i = T - 1` down to `i = 5`: pins `∑_{r ≤ i} a r = 1 + r(T - i)`
and `a i = r(T - i) - r(T - i + 1)` for EVERY `5 ≤ i < T`, plus `∑_{r ≤ 4} a r = 1 + r(T - 4)`
and `A 4 3 = 1 - r(T - 4)`! -/
lemma optimal_backward_pin_ge5 {T : ℕ} {c h : ℝ} (hT : 5 ≤ T) (hh : 0 < h) (hc : h < c)
    {a : ℕ → ℝ} {A : ℕ → ℕ → ℝ} (hf : Feasible T 2 (affine a A))
    (hopt : ∀ z, Adm T 2 z → J T c h (affine a A) z ≤ denseLdrValue T c h) :
    (∀ i, 5 ≤ i → i < T → a i = rParam c h (T - i) - rParam c h (T - i + 1)) ∧
    (∀ i, 4 ≤ i → i < T → ∑ r ∈ range (i + 1), a r = 1 + rParam c h (T - i)) ∧
    (∀ i, 4 ≤ i → i < T → A i (i - 1) = 1 - rParam c h (T - i)) := by
  let costG := canonGraph (T - 3) (by omega)
  let nnG : (i : ℕ) → 3 ≤ i → i < T → DegreeOneTwoGraph (i - 2) :=
    fun i hi3 _ => canonGraph (i - 2) (by omega)
  obtain ⟨_, _, _, _, _, hcov_diag, _, _, _⟩ := comp_slackness_ge4 (by omega) hh hc hf hopt costG nnG
  obtain ⟨_, hwk0⟩ := optimal_costSlopes_zero (by omega) hh hc hf hopt
  have hsymm : ∀ i, 5 ≤ i → i < T → ∀ k < i - 1, A i k = -a i / 2 :=
    fun i hi5 hiT => optimal_row_symm_ge5 hT hh hc hf hopt hi5 hiT
  -- Prove by induction on m = 1 .. T - 4 that at index j = T - m (so 4 ≤ j ≤ T - 1):
  --   ∑_{r ≤ j} a r = 1 + r(m), A j (j - 1) = 1 - r(m), and for all i with j < i < T, a i = r(T-i) - r(T-i+1)!
  have hind : ∀ m : ℕ, 1 ≤ m → m ≤ T - 4 →
      (∑ r ∈ range (T - m + 1), a r = 1 + rParam c h m) ∧
      A (T - m) (T - m - 1) = 1 - rParam c h m ∧
      (∀ i, T - m < i → i < T → a i = rParam c h (T - i) - rParam c h (T - i + 1)) := by
    intro m hm1 hmle
    induction m with
    | zero => omega
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0
        -- Base case m = 1, j = T - 1: w_{T - 2} = 0 gives (c + h)*A(T-1, T-2) - 2*h = 0!
        have hw := hwk0 (T - 2) (by omega)
        unfold costSlope at hw
        rw [show T - 2 + 1 = T - 1 by omega, show Ico (T - 1) T = {T - 1} from by
          ext x; simp only [mem_Ico, mem_singleton]; omega, sum_singleton] at hw
        unfold orderWeight at hw
        rw [show T - (T - 1) = 1 by omega, show T - (T - 2) = 2 by omega] at hw
        have hch : c + h ≠ 0 := by linarith
        have hA_last : A (T - 1) (T - 2) = 1 - rParam c h 1 := by
          rw [rParam_one hh hc]
          have hA : (c + h) * A (T - 1) (T - 2) = 2 * h := by push_cast at hw; linarith
          field_simp [hch]; linarith
        have hcd := hcov_diag (T - 1) (by omega) (by omega)
        have hsub : T - 1 - 1 = T - 2 := by omega
        refine ⟨by rw [hsub, hA_last] at hcd; linarith, by rw [hsub]; exact hA_last,
          fun i hi1 hi2 => by omega⟩
      · -- Inductive step d → d + 1 (d ≥ 1, so j_prev = T - d ≥ 5, j_cur = T - (d + 1) ≥ 4!)
        obtain ⟨hX_prev, hA_prev, ha_tail⟩ := ih (by omega) (by omega)
        -- Use w_{T - (d + 1) - 1} = 0 (at k = T - d - 2)!
        have hw := hwk0 (T - (d + 1) - 1) (by omega)
        unfold costSlope at hw
        set j := T - (d + 1)
        have hj4 : 4 ≤ j := by omega
        have hjT : j < T := by omega
        have hj1_ge5 : 5 ≤ j + 1 := by omega
        have hj1_ltT : j + 1 < T := by omega
        have hsub_k : j - 1 + 1 = j := by omega
        have hsp1 : Ico j T = insert j (insert (j + 1) (Ico (j + 2) T)) := by
          ext r; simp only [mem_Ico, mem_insert]; omega
        rw [hsub_k, hsp1, sum_insert (by simp), sum_insert (by simp)] at hw
        -- Evaluate the three pieces: i = j, i = j + 1, and i ∈ Ico (j + 2) T!
        have hA_j1 : A (j + 1) (j - 1) = -a (j + 1) / 2 :=
          hsymm (j + 1) hj1_ge5 hj1_ltT (j - 1) (by omega)
        have htail_val : ∑ i ∈ Ico (j + 2) T, orderWeight T c h i * A i (j - 1) =
            -(2 * h * (c - h) * ((d - 1 : ℕ) : ℝ) / (c + (((d - 1 : ℕ) : ℝ) + 2) * h)) / 2 := by
          have heq : ∑ i ∈ Ico (j + 2) T, orderWeight T c h i * A i (j - 1) =
              (-1 / 2 : ℝ) * ∑ i ∈ Ico (T - (d - 1)) T,
                orderWeight T c h i * (rParam c h (T - i) - rParam c h (T - i + 1)) := by
            rw [show T - (d - 1) = j + 2 by omega, mul_sum]
            apply sum_congr rfl; intro i hi; simp only [mem_Ico] at hi
            rw [hsymm i (by omega) hi.2 (j - 1) (by omega), ha_tail i (by omega) hi.2]; ring
          rw [heq, sum_Ico_weighted_rDiff hh hc (by omega)]; ring
        -- Express A j (j - 1) via hcov_diag j and X_{j+1}(0) = X_{j+2}(0) - a (j + 1)!
        have hX_split : ∑ r ∈ range (j + 1), a r = (1 + rParam c h d) - a (j + 1) := by
          have h1 : ∑ r ∈ range (j + 2), a r = (∑ r ∈ range (j + 1), a r) + a (j + 1) :=
            sum_range_succ a (j + 1)
          rw [show j + 2 = T - d + 1 by omega] at h1
          linarith
        have hcd_j := hcov_diag j (by omega) hjT
        have hA_j_eq : A j (j - 1) = 1 - rParam c h d + a (j + 1) := by linarith
        rw [hA_j_eq, hA_j1, htail_val] at hw
        -- Solve hw for a (j + 1) = r(d) - r(d + 1)!
        have ha_j1 : a (j + 1) = rParam c h d - rParam c h (d + 1) := by
          unfold orderWeight at hw
          rw [show T - j = d + 1 by omega, show T - (j + 1) = d by omega,
              show T - (j - 1) = d + 2 by omega] at hw
          unfold rParam at hw ⊢
          have hc0_pos : 0 < c := hh.trans hc
          have hd1 : 1 ≤ d := by omega
          have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd1
          rw [Nat.cast_sub hd1] at hw
          push_cast at hw ⊢
          rw [show ((d : ℝ) - 1) + 2 = (d : ℝ) + 1 by ring] at hw
          rw [show (d : ℝ) + 1 + 1 = (d : ℝ) + 2 by ring]
          have hlin : ((c + ((d : ℝ) + 2) * h) / 2) * (a (j + 1) -
              ((c - h) * (c + 2 * h) / ((c + (d : ℝ) * h) * (c + ((d : ℝ) + 1) * h)) -
               (c - h) * (c + 2 * h) / ((c + ((d : ℝ) + 1) * h) * (c + ((d : ℝ) + 2) * h)))) = 0 := by
            have hdiff : ((c + ((d : ℝ) + 2) * h) / 2) * (a (j + 1) -
                ((c - h) * (c + 2 * h) / ((c + (d : ℝ) * h) * (c + ((d : ℝ) + 1) * h)) -
                 (c - h) * (c + 2 * h) / ((c + ((d : ℝ) + 1) * h) * (c + ((d : ℝ) + 2) * h)))) =
                (c + ((d : ℝ) + 1) * h) * (1 - (c - h) * (c + 2 * h) / ((c + (d : ℝ) * h) * (c + ((d : ℝ) + 1) * h)) + a (j + 1)) +
                (c + (d : ℝ) * h) * (-a (j + 1) / 2) +
                -(2 * h * (c - h) * ((d : ℝ) - 1) / (c + ((d : ℝ) + 1) * h)) / 2 -
                ((d : ℝ) + 2) * h := by
              field_simp
              ring
            linarith [hdiff, hw]
          have hzero := (mul_eq_zero.mp hlin).resolve_left (by positivity)
          linarith
        refine ⟨by linarith, by linarith, fun i hi1 hi2 => ?_⟩
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi1) with rfl | hgt
        · rw [show T - (j + 1) = d by omega, show d + 1 = d + 1 from rfl]; exact ha_j1
        · exact ha_tail i (by omega) hi2
  refine ⟨fun i hi5 hiT => ?_, fun i hi4 hiT => ?_, fun i hi4 hiT => ?_⟩
  · have h := (hind (T - 4) (by omega) le_rfl).2.2 i (by omega) hiT
    exact h
  · have h := (hind (T - i) (by omega) (by omega)).1
    rwa [show T - (T - i) = i by omega] at h
  · have h := (hind (T - i) (by omega) (by omega)).2.1
    rwa [show T - (T - i) = i by omega] at h

/-- **Part III (`T ≥ 5` core):** Every feasible optimal LDR at `T ≥ 5` has all entries
nonzero except possibly `(3, 0)` and `(3, 1)`, forcing `minOptimalSupport T ≤ (support T A).card`. -/
private lemma optimal_ldr_support_ge5 {T : ℕ} {c h : ℝ} (hT5 : 5 ≤ T) (hh : 0 < h) (hc : h < c)
    {a : ℕ → ℝ} {A : ℕ → ℕ → ℝ} (hf : Feasible T 2 (affine a A))
    (hopt : ∀ z, Adm T 2 z → J T c h (affine a A) z ≤ denseLdrValue T c h) :
    minOptimalSupport T ≤ (support T A).card := by
      let costG := canonGraph (T - 3) (by omega)
      let nnG : (i : ℕ) → 3 ≤ i → i < T → DegreeOneTwoGraph (i - 2) :=
        fun i hi3 _ => canonGraph (i - 2) (by omega)
      obtain ⟨ha0, ha1, hA10, hA20, hA21, hcov_diag, hnn, _, _⟩ :=
        comp_slackness_ge4 (by omega) hh hc hf hopt costG nnG
      obtain ⟨_, hwk0⟩ := optimal_costSlopes_zero (by omega) hh hc hf hopt
      obtain ⟨ha_ge5, hX_ge4, hAdiag_ge4⟩ := optimal_backward_pin_ge5 hT5 hh hc hf hopt
      have hsymm : ∀ i, 5 ≤ i → i < T → ∀ k < i - 1, A i k = -a i / 2 :=
        fun i hi5 hiT => optimal_row_symm_ge5 hT5 hh hc hf hopt hi5 hiT
      -- Extract row-3 & row-4 complementary slackness constraints:
      have hnn3 := hnn 3 (by omega) (by omega) ⟨0, by omega⟩
      simp only [nnG, canonGraph, ↓reduceIte] at hnn3
      rw [uAt_pair (by decide) (by omega) (by omega)] at hnn3
      -- Row 4: canonGraph 2 has edges (0, 2) and (1, 2)!
      have hnn4_0 := hnn 4 (by omega) (by omega) ⟨0, by omega⟩
      have hnn4_1 := hnn 4 (by omega) (by omega) ⟨1, by omega⟩
      simp only [nnG, canonGraph, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte] at hnn4_0 hnn4_1
      norm_num at hnn4_0 hnn4_1
      rw [uAt_pair (by decide) (by omega) (by omega)] at hnn4_0
      rw [uAt_pair (by decide) (by omega) (by omega)] at hnn4_1
      have hA40_eq : A 4 0 = -(a 4 + A 4 2) := by linarith
      have hA41_eq : A 4 1 = -(a 4 + A 4 2) := by linarith
      -- Nonnegativity of u_3(0), u_4(0), u_4(e_0 + e_1):
      have ha3_nn : 0 ≤ a 3 := by
        simpa [uAt_zero] using feasible_uAt_nonneg hf (z := 0) (by simp [Adm, D]) (i := 3) (by omega)
      have ha4_nn : 0 ≤ a 4 := by
        simpa [uAt_zero] using feasible_uAt_nonneg hf (z := 0) (by simp [Adm, D]) (i := 4) (by omega)
      have hu4_01 : 0 ≤ a 4 + A 4 0 + A 4 1 := by
        rw [← uAt_pair (by decide) (by omega) (by omega)]
        exact feasible_uAt_nonneg hf (pairPath_adm (by decide) (by omega) (by omega)) (i := 4) (by omega)
      -- From hX_ge4 at i = 4: a 0 + a 1 + a 2 + a 3 + a 4 = 1 + r(T - 4), so a2 + a3 + a4 = r(T - 4)!
      have hX4 := hX_ge4 4 le_rfl (by omega)
      simp only [sum_range_succ, sum_range_zero, zero_add] at hX4
      have hsum234 : a 2 + a 3 + a 4 = rParam c h (T - 4) := by linarith
      -- From hcov_diag 3: a 0 + a 1 + a 2 + a 3 + A 3 2 = 2 ⇒ A 3 2 = 1 - a 2 - a 3!
      have hcov3 := hcov_diag 3 (by omega) (by omega)
      simp only [sum_range_succ, sum_range_zero, zero_add] at hcov3
      have hA32_eq : A 3 2 = 1 - a 2 - a 3 := by linarith
      -- Tail contribution of rows i ≥ 5 to w_0, w_1, w_2:
      set m : ℕ := T - 4
      have hm1 : 1 ≤ m := by omega
      have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have htail5 : ∀ k0 < 3, ∑ i ∈ Ico 5 T, orderWeight T c h i * A i k0 =
          -(2 * h * (c - h) * ((m : ℝ) - 1) / (c + ((m : ℝ) + 1) * h)) / 2 := by
        intro k0 hk0
        have heq : ∑ i ∈ Ico 5 T, orderWeight T c h i * A i k0 =
            (-1 / 2 : ℝ) * ∑ i ∈ Ico (T - (T - 5)) T,
              orderWeight T c h i * (rParam c h (T - i) - rParam c h (T - i + 1)) := by
          rw [show T - (T - 5) = 5 by omega, mul_sum]
          apply sum_congr rfl; intro i hi; simp only [mem_Ico] at hi
          rw [hsymm i hi.1 hi.2 k0 (by omega), ha_ge5 i hi.1 hi.2]; ring
        rw [heq, sum_Ico_weighted_rDiff hh hc (by omega)]
        have hT5' : ((T - 5 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [show T - 5 = m - 1 by omega, Nat.cast_sub hm1]; norm_num
        rw [hT5']; ring
      -- Expand w_0 = 0, w_1 = 0, w_2 = 0!
      have hw0 := hwk0 0 (by omega)
      have hw1 := hwk0 1 (by omega)
      have hw2 := hwk0 2 (by omega)
      unfold costSlope at hw0 hw1 hw2
      have hsp0 : Ico 1 T = {1, 2, 3, 4} ∪ Ico 5 T := by
        ext i; simp only [mem_Ico, mem_union, mem_insert, mem_singleton]; omega
      have hsp1 : Ico 2 T = {2, 3, 4} ∪ Ico 5 T := by
        ext i; simp only [mem_Ico, mem_union, mem_insert, mem_singleton]; omega
      have hsp2 : Ico 3 T = {3, 4} ∪ Ico 5 T := by
        ext i; simp only [mem_Ico, mem_union, mem_insert, mem_singleton]; omega
      have hdj0 : Disjoint ({1, 2, 3, 4} : Finset ℕ) (Ico 5 T) := by
        rw [disjoint_left]; intro i h1 h2
        simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
      have hdj1 : Disjoint ({2, 3, 4} : Finset ℕ) (Ico 5 T) := by
        rw [disjoint_left]; intro i h1 h2
        simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
      have hdj2 : Disjoint ({3, 4} : Finset ℕ) (Ico 5 T) := by
        rw [disjoint_left]; intro i h1 h2
        simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
      rw [hsp0, sum_union hdj0, htail5 0 (by omega),
          sum_insert (show (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ) by decide),
          sum_insert (show (2 : ℕ) ∉ ({3, 4} : Finset ℕ) by decide),
          sum_insert (show (3 : ℕ) ∉ ({4} : Finset ℕ) by decide), sum_singleton] at hw0
      rw [hsp1, sum_union hdj1, htail5 1 (by omega),
          sum_insert (show (2 : ℕ) ∉ ({3, 4} : Finset ℕ) by decide),
          sum_insert (show (3 : ℕ) ∉ ({4} : Finset ℕ) by decide), sum_singleton] at hw1
      rw [hsp2, sum_union hdj2, htail5 2 (by omega),
          sum_insert (show (3 : ℕ) ∉ ({4} : Finset ℕ) by decide), sum_singleton] at hw2
      -- Substitute orderWeights in terms of m = T - 4:
      set W4 : ℝ := c + (m : ℝ) * h
      set W3 : ℝ := c + ((m : ℝ) + 1) * h
      set W2 : ℝ := c + ((m : ℝ) + 2) * h
      set W1 : ℝ := c + ((m : ℝ) + 3) * h
      have hW4_eq : orderWeight T c h 4 = W4 := by unfold orderWeight; rfl
      have hW3_eq : orderWeight T c h 3 = W3 := by
        unfold orderWeight; rw [show T - 3 = m + 1 by omega]; push_cast; rfl
      have hW2_eq : orderWeight T c h 2 = W2 := by
        unfold orderWeight; rw [show T - 2 = m + 2 by omega]; push_cast; rfl
      have hW1_eq : orderWeight T c h 1 = W1 := by
        unfold orderWeight; rw [show T - 1 = m + 3 by omega]; push_cast; rfl
      have hT0_eq : ((T - 0 : ℕ) : ℝ) = (m : ℝ) + 4 := by
        rw [Nat.sub_zero, show T = m + 4 by omega]; push_cast; ring
      have hT1_eq : ((T - 1 : ℕ) : ℝ) = (m : ℝ) + 3 := by
        rw [show T - 1 = m + 3 by omega]; push_cast; ring
      have hT2_eq : ((T - 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by
        rw [show T - 2 = m + 2 by omega]; push_cast; ring
      rw [hW1_eq, hW2_eq, hW3_eq, hW4_eq, hT0_eq] at hw0
      rw [hW2_eq, hW3_eq, hW4_eq, hT1_eq] at hw1
      rw [hW3_eq, hW4_eq, hT2_eq] at hw2
      -- Positive denominators W4, W3, W2, W1:
      have hc0_pos : 0 < c := hh.trans hc
      have hW4_pos : 0 < W4 := by dsimp [W4]; positivity
      have hW3_pos : 0 < W3 := by dsimp [W3]; positivity
      have hW2_pos : 0 < W2 := by dsimp [W2]; positivity
      have hW1_pos : 0 < W1 := by dsimp [W1]; positivity
      -- Rewrite hw0 + hw1 and hw2 using A10=1, A20=-a2, A21=1-a2, A30+A31=-a3, A32=1-a2-a3, A40=A41=-(r(m)-a2-a3+A42):
      have hrm : rParam c h m = (c - h) * (c + 2 * h) / (W4 * W3) := by
        unfold rParam; rfl
      have heq01 : -2 * W4 * A 4 2 - 4 * h * a 2 + (c + ((m : ℝ) - 1) * h) * a 3 = 0 := by
        have hsumA3 : A 3 0 + A 3 1 = -a 3 := by linarith
        have ha4_val : a 4 = (c - h) * (c + 2 * h) / (W4 * W3) - a 2 - a 3 := by linarith [hrm]
        have hsum_id :
            W1 * 1 + W2 * (-a 2) + W3 * A 3 0 + W4 * (-(a 4 + A 4 2)) +
              -(2 * h * (c - h) * ((m : ℝ) - 1) / W3) / 2 - ((m : ℝ) + 4) * h +
            (W2 * (1 - a 2) + W3 * A 3 1 + W4 * (-(a 4 + A 4 2)) +
              -(2 * h * (c - h) * ((m : ℝ) - 1) / W3) / 2 - ((m : ℝ) + 3) * h) =
            -2 * W4 * A 4 2 - 4 * h * a 2 + (c + ((m : ℝ) - 1) * h) * a 3 := by
          have hsub : W3 * A 3 0 + W3 * A 3 1 = -W3 * a 3 := by rw [← mul_add, hsumA3]; ring
          rw [ha4_val]
          have : W1 * 1 + W2 * (-a 2) + W3 * A 3 0 +
              W4 * -((c - h) * (c + 2 * h) / (W4 * W3) - a 2 - a 3 + A 4 2) +
              -(2 * h * (c - h) * ((m : ℝ) - 1) / W3) / 2 - ((m : ℝ) + 4) * h +
              (W2 * (1 - a 2) + W3 * A 3 1 +
                W4 * -((c - h) * (c + 2 * h) / (W4 * W3) - a 2 - a 3 + A 4 2) +
                -(2 * h * (c - h) * ((m : ℝ) - 1) / W3) / 2 - ((m : ℝ) + 3) * h) =
              W1 + W2 - 2 * W2 * a 2 + (W3 * A 3 0 + W3 * A 3 1) +
              2 * W4 * a 2 + 2 * W4 * a 3 - 2 * W4 * A 4 2 -
              2 * W4 * ((c - h) * (c + 2 * h) / (W4 * W3)) -
              2 * h * (c - h) * ((m : ℝ) - 1) / W3 - (2 * (m : ℝ) + 7) * h := by ring
          rw [this, hsub]
          have hW4ne : W4 ≠ 0 := ne_of_gt hW4_pos
          have hW3ne : W3 ≠ 0 := ne_of_gt hW3_pos
          field_simp [hW4ne, hW3ne]
          dsimp [W1, W2, W3, W4]
          ring
        rw [hA10, hA20, hA40_eq] at hw0
        rw [hA21, hA41_eq] at hw1
        linarith
      have heq2 : W3 * (1 - a 2 - a 3) + W4 * A 4 2 -
          h * (c - h) * ((m : ℝ) - 1) / W3 - ((m : ℝ) + 2) * h = 0 := by
        rw [hA32_eq] at hw2
        linarith [hw2, show -(2 * h * (c - h) * ((m : ℝ) - 1) / W3) / 2 =
          -(h * (c - h) * ((m : ℝ) - 1) / W3) by ring]
      -- Solve the 2x2 linear system (heq01, heq2) for a2, A42, A40 in terms of a3!
      have ha2_lin : 2 * W3 * W1 * a 2 = 2 * (c - h) * (c + 2 * h) - W3 * W1 * a 3 := by
        have h3 : 2 * W3 * (1 - a 2 - a 3) - 4 * h * a 2 + (c + ((m : ℝ) - 1) * h) * a 3 -
            2 * h * (c - h) * ((m : ℝ) - 1) / W3 - 2 * ((m : ℝ) + 2) * h = 0 := by
          linarith [heq01, heq2,
            show 2 * (W3 * (1 - a 2 - a 3)) = 2 * W3 * (1 - a 2 - a 3) by ring,
            show 2 * (h * (c - h) * ((m : ℝ) - 1) / W3) = 2 * h * (c - h) * ((m : ℝ) - 1) / W3 by ring]
        have hW3ne : W3 ≠ 0 := ne_of_gt hW3_pos
        have hmul := congrArg (· * W3) h3
        field_simp [hW3ne] at hmul
        dsimp [W1, W3] at hmul ⊢
        linarith
      have hA42_lin : 2 * W4 * W3 * W1 * (-A 4 2) = 4 * h * (c - h) * (c + 2 * h) - W3 * W3 * W1 * a 3 := by
        have h1 : 2 * W4 * W3 * W1 * (-A 4 2) =
            4 * h * W3 * W1 * a 2 - (c + ((m : ℝ) - 1) * h) * W3 * W1 * a 3 := by
          have := congrArg (· * (W3 * W1)) heq01
          linarith
        rw [h1]
        have h2 : 4 * h * W3 * W1 * a 2 = 2 * h * (2 * W3 * W1 * a 2) := by ring
        rw [h2, ha2_lin]
        dsimp [W1, W3]
        ring
      have hA40_lin : 2 * W4 * W3 * W1 * (-A 4 0) = h * (W3 * W1 * a 3 + 2 * (c - h) * (c + 2 * h)) := by
        have hrel : -A 4 0 = (c - h) * (c + 2 * h) / (W4 * W3) - a 2 - a 3 + A 4 2 := by
          linarith [hA40_eq, hsum234, hrm]
        have hW4ne : W4 ≠ 0 := ne_of_gt hW4_pos
        have hW3ne : W3 ≠ 0 := ne_of_gt hW3_pos
        have hmul : 2 * W4 * W3 * W1 * (-A 4 0) =
            2 * W1 * (c - h) * (c + 2 * h) - W4 * (2 * W3 * W1 * a 2) -
            2 * W4 * W3 * W1 * a 3 - (2 * W4 * W3 * W1 * (-A 4 2)) := by
          rw [hrel]
          field_simp [hW4ne, hW3ne]
          ring
        rw [hmul, ha2_lin, hA42_lin]
        dsimp [W1, W3, W4]
        ring
      -- From hu4_01: a4 + 2 * A40 ≥ 0 ⇒ W3 * W2 * W1 * a3 ≤ 2*h*(c-h)*(c+2h)!
      have ha3_ub : W3 * W2 * W1 * a 3 ≤ 2 * h * (c - h) * (c + 2 * h) := by
        have hge0 : 0 ≤ 2 * W4 * W3 * W1 * (a 4 + A 4 0 + A 4 1) :=
          mul_nonneg (by positivity) hu4_01
        have hexp : 2 * W4 * W3 * W1 * (a 4 + A 4 0 + A 4 1) =
            2 * h * (c - h) * (c + 2 * h) - W3 * W2 * W1 * a 3 := by
          have ha4_r : a 4 = (c - h) * (c + 2 * h) / (W4 * W3) - a 2 - a 3 := by linarith [hsum234, hrm]
          have hW4ne : W4 ≠ 0 := ne_of_gt hW4_pos
          have hW3ne : W3 ≠ 0 := ne_of_gt hW3_pos
          have h1 : 2 * W4 * W3 * W1 * (a 4 + A 4 0 + A 4 1) =
              2 * W1 * (c - h) * (c + 2 * h) - W4 * (2 * W3 * W1 * a 2) -
              2 * W4 * W3 * W1 * a 3 - 2 * (2 * W4 * W3 * W1 * (-A 4 0)) := by
            rw [ha4_r, hA41_eq, ← hA40_eq]
            field_simp [hW4ne, hW3ne]
            ring
          rw [h1, ha2_lin, hA40_lin]
          dsimp [W1, W2, W3, W4]
          ring
        linarith
      -- NOW EVERY SINGLE REQUIRED ENTRY IS STRICTLY NONZERO WITH ZERO NLINARITH!!
      have hnum_pos : 0 < (c - h) * (c + 2 * h) := mul_pos (sub_pos.mpr hc) (by linarith)
      have hW431_pos : 0 < 2 * W4 * W3 * W1 := by positivity
      have hW31_pos : 0 < W3 * W1 := mul_pos hW3_pos hW1_pos
      have h31a3_nn : 0 ≤ W3 * W1 * a 3 := mul_nonneg hW31_pos.le ha3_nn
      have hA40_neg : A 4 0 < 0 := by
        have hprod : 0 < 2 * W4 * W3 * W1 * (-A 4 0) := by
          rw [hA40_lin]
          exact mul_pos hh (by linarith)
        have hpos : 0 < -A 4 0 := pos_of_mul_pos_right hprod hW431_pos.le
        linarith
      have hA41_neg : A 4 1 < 0 := by linarith [hA40_eq, hA41_eq]
      have hA42_neg : A 4 2 < 0 := by
        have hW3ltW2 : W3 < W2 := by dsimp [W3, W2]; linarith
        have h331 : W3 * W3 * W1 * a 3 ≤ W3 * W2 * W1 * a 3 := by
          have hm := mul_le_mul_of_nonneg_right hW3ltW2.le h31a3_nn
          linarith [show W3 * (W3 * W1 * a 3) = W3 * W3 * W1 * a 3 by ring,
                    show W2 * (W3 * W1 * a 3) = W3 * W2 * W1 * a 3 by ring]
        have hprod : 0 < 2 * W4 * W3 * W1 * (-A 4 2) := by
          rw [hA42_lin]
          have h2hn : 0 < h * ((c - h) * (c + 2 * h)) := mul_pos hh hnum_pos
          linarith [show 4 * h * (c - h) * (c + 2 * h) = 4 * (h * ((c - h) * (c + 2 * h))) by ring,
                    show 2 * h * (c - h) * (c + 2 * h) = 2 * (h * ((c - h) * (c + 2 * h))) by ring]
        have hpos : 0 < -A 4 2 := pos_of_mul_pos_right hprod hW431_pos.le
        linarith
      have ha2_pos : 0 < a 2 := by
        have h2h_lt : 2 * h < W2 := by
          dsimp [W2]
          have hmh : (0 : ℝ) ≤ (m : ℝ) * h := by positivity
          linarith [show ((m : ℝ) + 2) * h = (m : ℝ) * h + 2 * h by ring]
        have h31_le : 2 * h * (W3 * W1 * a 3) ≤ 2 * h * ((c - h) * (c + 2 * h)) := by
          have hm := mul_le_mul_of_nonneg_right h2h_lt.le h31a3_nn
          linarith [show W2 * (W3 * W1 * a 3) = W3 * W2 * W1 * a 3 by ring,
                    show 2 * h * (c - h) * (c + 2 * h) = 2 * h * ((c - h) * (c + 2 * h)) by ring]
        have h31_le' : W3 * W1 * a 3 ≤ (c - h) * (c + 2 * h) :=
          le_of_mul_le_mul_left h31_le (by linarith)
        have hprod : 0 < (2 * W3 * W1) * a 2 := by
          have := ha2_lin
          linarith [show 2 * W3 * W1 * a 2 = (2 * W3 * W1) * a 2 by ring]
        exact pos_of_mul_pos_right hprod (by positivity)
      have ha23_lt1 : a 2 + a 3 < 1 := by
        have hlt1 : rParam c h m < 1 := rParam_lt_one hh hc hm1
        linarith only [hsum234, ha4_nn, hlt1]
      have hA20_neg : A 2 0 < 0 := by linarith only [hA20, ha2_pos]
      have hA21_pos : 0 < A 2 1 := by linarith only [hA21, ha23_lt1, ha3_nn]
      have hA32_pos : 0 < A 3 2 := by linarith only [hA32_eq, ha23_lt1]
      have hA43_pos : 0 < A 4 3 := by
        rw [hAdiag_ge4 4 le_rfl (by omega)]
        exact sub_pos.mpr (rParam_lt_one hh hc hm1)
      -- Subset inclusion: full \ {(3, 0), (3, 1)} ⊆ support T A!
      let full := (range T ×ˢ range T).filter fun p => p.2 < p.1
      have hsub_full : full \ {(3, 0), (3, 1)} ⊆ support T A := by
        intro ⟨i, k⟩ hp
        simp only [full, mem_sdiff, mem_filter, mem_product, mem_range, mem_insert,
          mem_singleton, Prod.mk.injEq] at hp
        rcases hp with ⟨⟨⟨hi, hk⟩, hki⟩, hnot⟩
        simp only [support, mem_filter, mem_product, mem_range]
        refine ⟨⟨hi, hk⟩, hki, ?_⟩
        rcases lt_or_ge i 5 with hi5 | hi5
        · interval_cases i
          · omega
          · have hk0 : k = 0 := by omega
            subst hk0; rw [hA10]; norm_num
          · interval_cases k
            · exact ne_of_lt hA20_neg
            · exact ne_of_gt hA21_pos
          · interval_cases k
            · exact (hnot (Or.inl ⟨rfl, rfl⟩)).elim
            · exact (hnot (Or.inr ⟨rfl, rfl⟩)).elim
            · exact ne_of_gt hA32_pos
          · interval_cases k
            · exact ne_of_lt hA40_neg
            · exact ne_of_lt hA41_neg
            · exact ne_of_lt hA42_neg
            · exact ne_of_gt hA43_pos
        · by_cases htop : k = i - 1
          · subst htop
            rw [hAdiag_ge4 i (by omega) hi]
            exact ne_of_gt (sub_pos.mpr (rParam_lt_one hh hc (by omega)))
          · rw [hsymm i hi5 hi k (by omega), ha_ge5 i hi5 hi]
            have hdiff : 0 < rParam c h (T - i) - rParam c h (T - i + 1) :=
              sub_pos.mpr (rParam_strictAnti hh hc (by omega))
            exact ne_of_lt (by linarith only [hdiff])
      have h2sub : ({(3, 0), (3, 1)} : Finset (ℕ × ℕ)) ⊆ full := by
        intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp [full] <;> omega
      have hcard_eq : (full \ {(3, 0), (3, 1)}).card = minOptimalSupport T := by
        rw [card_sdiff, Finset.inter_eq_left.mpr h2sub, card_strict_lower_tri]
        have h2 : ({(3, 0), (3, 1)} : Finset (ℕ × ℕ)).card = 2 := by decide
        rw [h2]; simp [minOptimalSupport, show ¬ (T ≤ 4) by omega]
      rw [← hcard_eq]
      exact card_le_card hsub_full

/-- **Part III (Quadratic Sparsity Breakdown):**
For EVERY horizon `T ≥ 3`, EVERY `0 < h < c`, and EVERY feasible LDR `(a, A)` achieving
worst-case cost `≤ denseLdrValue T c h`, its support cardinality satisfies
`minOptimalSupport T ≤ (support T A).card`. -/
theorem optimal_ldr_quadratic_support_lower {T : ℕ} {c h : ℝ} (hT : 3 ≤ T) (hh : 0 < h) (hc : h < c)
    {a : ℕ → ℝ} {A : ℕ → ℕ → ℝ} (hf : Feasible T 2 (affine a A))
    (hopt : ∀ z, Adm T 2 z → J T c h (affine a A) z ≤ denseLdrValue T c h) :
    minOptimalSupport T ≤ (support T A).card := by
  by_cases hT3 : T = 3
  · -- Case T = 3: all 3 entries (1,0), (2,0), (2,1) are strictly nonzero!
    subst hT3
    have hV : denseLdrValue 3 c h = 2 * c + 2 * h := by unfold denseLdrValue; norm_num; ring
    have hcov0 : (1 : ℝ) ≤ a 0 := affine_cover_zero hf (by omega)
    have hnn1 : 0 ≤ a 1 := by
      simpa [uAt_zero] using feasible_uAt_nonneg hf (z := 0) (by simp [Adm, D]) (i := 1) (by omega)
    have hcov10 : (2 : ℝ) ≤ a 0 + a 1 + A 1 0 := by
      have h := affine_pair_cover_ge hf (i := 1) (k := 0) (by omega) (by omega)
      simp only [sum_range_succ, sum_range_zero, zero_add, show Ico 1 2 = {1} from rfl, sum_singleton] at h
      linarith
    have hcov20 : (2 : ℝ) ≤ a 0 + a 1 + a 2 + A 1 0 + A 2 0 := by
      have h := affine_pair_cover_ge hf (i := 2) (k := 0) (by omega) (by omega)
      simp only [sum_range_succ, sum_range_zero, zero_add, show Ico 1 3 = {1, 2} from rfl,
        sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), sum_singleton] at h
      linarith
    have hcov21 : (2 : ℝ) ≤ a 0 + a 1 + a 2 + A 2 1 := by
      have h := affine_pair_cover_ge hf (i := 2) (k := 1) (by omega) (by omega)
      simp only [sum_range_succ, sum_range_zero, zero_add, show Ico 2 3 = {2} from rfl, sum_singleton] at h
      linarith
    have hJe0 := hopt (unitPath 0) (unitPath_adm (by omega))
    have hJe1 := hopt (unitPath 1) (unitPath_adm (by omega))
    have hJ0 := hopt 0 (by simp [Adm, D])
    have hJ01 := hopt (pairPath 0 1) (pairPath_adm (by decide) (by omega) (by omega))
    rw [hV, J_unit_eq (by omega)] at hJe0 hJe1
    rw [hV, J_zero_eq] at hJ0
    rw [hV, J_pair_eq (by decide) (by omega) (by omega)] at hJ01
    simp only [sum_range_succ, sum_range_zero, zero_add, costSlope,
      show Ico 1 3 = {1, 2} from rfl, show Ico 2 3 = {2} from rfl,
      sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), sum_singleton, orderWeight] at hJe0 hJe1 hJ0 hJ01
    norm_num at hJe0 hJe1 hJ0 hJ01
    -- From hJe1: 2h*(a0-1) + h*a1 + (c+h)*(a0+a1+a2+A21-2) ≤ 0 ⇒ a0=1, a1=0, A21=1-a2!
    have ha0 : a 0 = 1 := by nlinarith
    have ha1 : a 1 = 0 := by nlinarith
    have hA21 : A 2 1 = 1 - a 2 := by nlinarith
    -- From hJe0: h*(A10-1) + (c+h)*(a2+A10+A20-1) ≤ 0 ⇒ A10=1, A20=-a2!
    have hA10 : A 1 0 = 1 := by nlinarith
    have hA20 : A 2 0 = -a 2 := by nlinarith
    -- From hJ0 and hJ01: (c+h)*a2 = c - h, so 0 < a2 < 1!
    have ha2_eq : (c + h) * a 2 = c - h := by nlinarith
    have ha2_pos : 0 < a 2 := by nlinarith
    have ha2_lt1 : a 2 < 1 := by nlinarith
    have hsub : ({(1, 0), (2, 0), (2, 1)} : Finset (ℕ × ℕ)) ⊆ support 3 A := by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;>
        simp [support] <;> linarith
    calc minOptimalSupport 3 = 3 := by decide
      _ = ({(1, 0), (2, 0), (2, 1)} : Finset (ℕ × ℕ)).card := by decide
      _ ≤ (support 3 A).card := card_le_card hsub
  · by_cases hT4 : T = 4
    · -- Case T = 4: all 6 entries are uniquely pinned and strictly nonzero!
      subst hT4
      let costG := canonGraph 1 (by omega)
      let nnG : (i : ℕ) → 3 ≤ i → i < 4 → DegreeOneTwoGraph (i - 2) := fun i hi3 _ => canonGraph (i - 2) (by omega)
      obtain ⟨ha0, ha1, hA10, hA20, hA21, hcov_diag, hnn, _, _⟩ :=
        comp_slackness_ge4 (by omega) hh hc hf hopt costG nnG
      obtain ⟨_, hwk0⟩ := optimal_costSlopes_zero (by omega) hh hc hf hopt
      have hcov3 := hcov_diag 3 (by omega) (by omega)
      simp only [sum_range_succ, sum_range_zero, zero_add] at hcov3
      have hnn3 := hnn 3 (by omega) (by omega) ⟨0, by omega⟩
      simp only [nnG, canonGraph, ↓reduceIte] at hnn3
      rw [uAt_pair (by decide) (by omega) (by omega)] at hnn3
      have hw0 := hwk0 0 (by omega)
      have hw1 := hwk0 1 (by omega)
      have hw2 := hwk0 2 (by omega)
      unfold costSlope at hw0 hw1 hw2
      simp only [show Ico 1 4 = {1, 2, 3} from rfl, show Ico 2 4 = {2, 3} from rfl,
        show Ico 3 4 = {3} from rfl,
        sum_insert (show (1 : ℕ) ∉ ({2, 3} : Finset ℕ) by decide),
        sum_insert (show (2 : ℕ) ∉ ({3} : Finset ℕ) by decide),
        sum_singleton, orderWeight] at hw0 hw1 hw2
      norm_num at hw0 hw1 hw2
      -- Solve directly:
      -- hw2: (c+h)*A32 = 2*h  ⇒ A32 > 0
      -- hw0 - hw1: (c+h)*(A30 - A31) = 0 ⇒ A30 = A31 = -a3/2
      -- hw0 + hw1 + hcov3: (c+3h)*a3 = 2*h*(c-h)/(c+h) ⇒ a3 > 0, and (c+3h)*a2 = c - h ⇒ 0 < a2 < 1!
      have hA32_pos : 0 < A 3 2 := by nlinarith
      have hA30_eq : A 3 0 = A 3 1 := by nlinarith
      have hA30_neg : A 3 0 < 0 := by nlinarith
      have hA31_neg : A 3 1 < 0 := by linarith
      have ha2_pos : 0 < a 2 := by nlinarith
      have ha2_lt1 : a 2 < 1 := by nlinarith
      have hsub : ({(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)} : Finset (ℕ × ℕ)) ⊆ support 4 A := by
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [support] <;> linarith
      calc minOptimalSupport 4 = 6 := by decide
        _ = ({(1, 0), (2, 0), (2, 1), (3, 0), (3, 1), (3, 2)} : Finset (ℕ × ℕ)).card := by decide
        _ ≤ (support 4 A).card := card_le_card hsub
    · exact optimal_ldr_support_ge5 (by omega) hh hc hf hopt

end Solution.QuadraticSparsity
