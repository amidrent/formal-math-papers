import Robust.P6.Solution.PrimalPolicy
import Mathlib.Algebra.BigOperators.Fin

/-!
# Zero-Residual Parametric Dual Certificate for `P6` (`G = 2`)

Constructs an exact closed-form dual certificate for EVERY horizon `T ≥ 3` and
EVERY `0 < h < c`, parameterized by arbitrary degree-`(1, 1, 2, ..., 2)` edge
graphs (`DegreeOneTwoGraph`).

Consequences proved directly from the exact dual identity `LHS = denseLdrValue + slacks`:
  1. **Exact Lower Bound:** Every feasible LDR `(a, A)` incurs worst-case cost
     `≥ denseLdrValue T c h` (closing Part I and Part II with zero residual `U - L = 0`).
  2. **Parametric Complementary Slackness:** Any feasible LDR achieving `≤ denseLdrValue T c h`
     must satisfy EVERY dual-weighted coverage, nonnegativity, and cost constraint with
     EXACT equality — for EVERY valid `DegreeOneTwoGraph` simultaneously.
-/

noncomputable section

open scoped BigOperators
open Finset AroProofs.P6 Challenge Solution.PrimalPolicy

namespace Solution.DualCertificate

/-- Indicator path with a single unit demand at slot `k`. -/
def unitPath (k : ℕ) : Path := fun j => if j = k then 1 else 0

/-- Indicator path with two unit demands at distinct slots `u, v`. -/
def pairPath (u v : ℕ) : Path := fun j => if j = u ∨ j = v then 1 else 0

/-- Stage-`i` order increment `u_i(z) = a_i + ∑_{k < i} A_{i,k} z_k`. -/
def uAt (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (i : ℕ) (z : Path) : ℝ :=
  a i + ∑ k ∈ range i, A i k * z k

lemma unitPath_adm {T k : ℕ} (hk : k < T) : Adm T 2 (unitPath k) := by
  refine ⟨fun i _ => ?_, ?_⟩
  · unfold unitPath; split_ifs <;> norm_num
  · unfold D unitPath
    rw [Finset.sum_ite_eq' (range T) k]
    simp [hk]

lemma pairPath_adm {T u v : ℕ} (huv : u ≠ v) (hu : u < T) (hv : v < T) :
    Adm T 2 (pairPath u v) := by
  refine ⟨fun i _ => ?_, ?_⟩
  · unfold pairPath; split_ifs <;> norm_num
  · unfold D pairPath
    have hsep : ∀ i, (if i = u ∨ i = v then (1 : ℝ) else 0) =
        (if i = u then 1 else 0) + (if i = v then 1 else 0) := by
      intro i
      by_cases h1 : i = u <;> by_cases h2 : i = v
      · exact (huv (h1.symm.trans h2)).elim
      · simp [h1, huv]
      · simp [h2, huv.symm]
      · simp [h1, h2]
    simp_rw [hsep, sum_add_distrib, Finset.sum_ite_eq']
    simp [hu, hv]; norm_num

lemma feasible_uAt_nonneg {T : ℕ} {a : ℕ → ℝ} {A : ℕ → ℕ → ℝ}
    (hf : Feasible T 2 (affine a A)) {z : Path} (hz : Adm T 2 z) {i : ℕ} (hi : i < T) :
    0 ≤ uAt a A i z := by
  have hinc := hf.2.2.2 z hz i hi
  unfold affine at hinc
  rw [sum_range_succ] at hinc
  unfold uAt
  linarith

lemma uAt_zero (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (i : ℕ) :
    uAt a A i 0 = a i := by
  simp [uAt]

lemma uAt_pair {a : ℕ → ℝ} {A : ℕ → ℕ → ℝ} {i u v : ℕ}
    (huv : u ≠ v) (hu : u < i) (hv : v < i) :
    uAt a A i (pairPath u v) = a i + A i u + A i v := by
  unfold uAt pairPath
  have hsep : ∀ k, A i k * (if k = u ∨ k = v then (1 : ℝ) else 0) =
      (if k = u then A i k else 0) + (if k = v then A i k else 0) := by
    intro k
    by_cases h1 : k = u <;> by_cases h2 : k = v
    · exact (huv (h1.symm.trans h2)).elim
    · simp [h1, huv]
    · simp [h2, huv.symm]
    · simp [h1, h2]
  simp_rw [hsep, sum_add_distrib, Finset.sum_ite_eq']
  simp [hu, hv]
  ring

lemma affine_unit_eval (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ) (n k : ℕ) :
    affine a A n (unitPath k) = (∑ r ∈ range n, a r) + ∑ r ∈ Ico (k + 1) n, A r k := by
  unfold affine unitPath
  rw [sum_add_distrib]
  congr 1
  have hinner : ∀ r, ∑ j ∈ range r, A r j * (if j = k then (1 : ℝ) else 0) =
      if k < r then A r k else 0 := by
    intro r
    have hrew : ∀ j, A r j * (if j = k then (1 : ℝ) else 0) = if j = k then A r j else 0 := by
      intro j; split_ifs <;> ring
    simp_rw [hrew, Finset.sum_ite_eq', mem_range]
  simp_rw [hinner]
  rw [← sum_filter]
  have hfilt : (range n).filter (fun r => k < r) = Ico (k + 1) n := by
    ext r; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [hfilt]

lemma affine_pair_cover_ge {T : ℕ} {a : ℕ → ℝ} {A : ℕ → ℕ → ℝ}
    (hf : Feasible T 2 (affine a A)) {i k : ℕ} (hki : k < i) (hi : i < T) :
    (2 : ℝ) ≤ (∑ r ∈ range (i + 1), a r) + ∑ r ∈ Ico (k + 1) (i + 1), A r k := by
  have hadm := pairPath_adm (by omega : k ≠ i) (by omega) hi
  have hcov := hf.2.1 (pairPath k i) hadm i hi
  have hD : D (i + 1) (pairPath k i) = 2 := by
    unfold D pairPath
    have hsep : ∀ j, (if j = k ∨ j = i then (1 : ℝ) else 0) =
        (if j = k then 1 else 0) + (if j = i then 1 else 0) := by
      intro j
      by_cases h1 : j = k <;> by_cases h2 : j = i
      · omega
      · simp [h1, hki.ne]
      · simp [h2, hki.ne']
      · simp [h1, h2]
    simp_rw [hsep, sum_add_distrib, Finset.sum_ite_eq']
    simp [show k < i + 1 by omega]
    norm_num
  have hX : affine a A (i + 1) (pairPath k i) = affine a A (i + 1) (unitPath k) := by
    apply hf.1 i hi
    intro j hj
    unfold pairPath unitPath
    have hji : j ≠ i := by omega
    simp [hji]
  rw [hD, hX, affine_unit_eval] at hcov
  exact hcov

lemma affine_cover_zero {T : ℕ} {a : ℕ → ℝ} {A : ℕ → ℕ → ℝ}
    (hf : Feasible T 2 (affine a A)) (hT : 1 ≤ T) :
    (1 : ℝ) ≤ a 0 := by
  have hcov := hf.2.1 (unitPath 0) (unitPath_adm (by omega)) 0 (by omega)
  simp only [D, affine, unitPath, sum_range_succ, sum_range_zero, zero_add, add_zero, ↓reduceIte] at hcov
  exact hcov

/-- Cost slope of demand coordinate `k` in `J T c h (affine a A) z`. -/
def costSlope (T : ℕ) (c h : ℝ) (A : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ Ico (k + 1) T, orderWeight T c h i * A i k) - ((T - k : ℕ) : ℝ) * h

lemma J_zero_eq (T : ℕ) (c h : ℝ) (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ) :
    J T c h (affine a A) 0 = ∑ i ∈ range T, orderWeight T c h i * a i := by
  rw [affine_J_expand]; simp

lemma J_unit_eq {T k : ℕ} (hk : k < T) (c h : ℝ) (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ) :
    J T c h (affine a A) (unitPath k) =
      (∑ i ∈ range T, orderWeight T c h i * a i) + costSlope T c h A k := by
  rw [affine_J_expand]
  congr 1
  unfold unitPath costSlope
  have hrew : ∀ j, ((∑ i ∈ Ico (j + 1) T, orderWeight T c h i * A i j) - ((T - j : ℕ) : ℝ) * h) *
      (if j = k then (1 : ℝ) else 0) =
      if j = k then (∑ i ∈ Ico (j + 1) T, orderWeight T c h i * A i j) - ((T - j : ℕ) : ℝ) * h else 0 := by
    intro j; split_ifs <;> ring
  simp_rw [hrew, Finset.sum_ite_eq', mem_range]
  simp [hk]

lemma J_pair_eq {T u v : ℕ} (huv : u ≠ v) (hu : u < T) (hv : v < T)
    (c h : ℝ) (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ) :
    J T c h (affine a A) (pairPath u v) =
      (∑ i ∈ range T, orderWeight T c h i * a i) + costSlope T c h A u + costSlope T c h A v := by
  rw [affine_J_expand]
  unfold pairPath costSlope
  have hrew : ∀ j, ((∑ i ∈ Ico (j + 1) T, orderWeight T c h i * A i j) - ((T - j : ℕ) : ℝ) * h) *
      (if j = u ∨ j = v then (1 : ℝ) else 0) =
      (if j = u then (∑ i ∈ Ico (j + 1) T, orderWeight T c h i * A i j) - ((T - j : ℕ) : ℝ) * h else 0) +
      (if j = v then (∑ i ∈ Ico (j + 1) T, orderWeight T c h i * A i j) - ((T - j : ℕ) : ℝ) * h else 0) := by
    intro j
    by_cases h1 : j = u <;> by_cases h2 : j = v
    · exact (huv (h1.symm.trans h2)).elim
    · simp [h1, huv]
    · simp [h2, huv.symm]
    · simp [h1, h2]
  simp_rw [hrew, sum_add_distrib, Finset.sum_ite_eq', mem_range]
  simp [hu, hv]
  ring

/-! ### Degree-(1, 1, 2, ..., 2) Edge Graphs on `{0, ..., m}` -/

/-- A family of `m` undirected edges `{u e, v e} ⊆ {0, ..., m}` with `u e < v e` whose
vertex degree equals `1` at `0, 1` and `2` at every `k ∈ {2, ..., m}`. -/
structure DegreeOneTwoGraph (m : ℕ) where
  u : Fin m → ℕ
  v : Fin m → ℕ
  edge_lt : ∀ e : Fin m, u e < v e
  edge_le : ∀ e : Fin m, v e ≤ m
  deg_eq : ∀ k ≤ m,
    ∑ e : Fin m, ((if u e = k then (1 : ℝ) else 0) + (if v e = k then (1 : ℝ) else 0)) =
      if k < 2 then 1 else 2

/-- Double-counting identity for any `DegreeOneTwoGraph m`: summing `f (u e) + f (v e)`
over all `m` edges equals `f 0 + f 1 + 2 * ∑_{k=2}^m f k`. -/
lemma graph_endpoint_sum {m : ℕ} (hm : 1 ≤ m) (G : DegreeOneTwoGraph m) (f : ℕ → ℝ) :
    ∑ e : Fin m, (f (G.u e) + f (G.v e)) =
      f 0 + f 1 + 2 * ∑ k ∈ Ico 2 (m + 1), f k := by
  have hstep : ∀ e : Fin m, f (G.u e) + f (G.v e) =
      ∑ k ∈ range (m + 1), ((if G.u e = k then (1 : ℝ) else 0) + (if G.v e = k then (1 : ℝ) else 0)) * f k := by
    intro e
    have hu : G.u e < m + 1 := Nat.lt_succ_of_le ((G.edge_lt e).le.trans (G.edge_le e))
    have hv : G.v e < m + 1 := Nat.lt_succ_of_le (G.edge_le e)
    simp_rw [add_mul, sum_add_distrib]
    have h1 : ∀ k, (if G.u e = k then (1 : ℝ) else 0) * f k = if k = G.u e then f k else 0 := by
      intro k; by_cases h : G.u e = k
      · subst h; simp
      · simp [h, Ne.symm h]
    have h2 : ∀ k, (if G.v e = k then (1 : ℝ) else 0) * f k = if k = G.v e then f k else 0 := by
      intro k; by_cases h : G.v e = k
      · subst h; simp
      · simp [h, Ne.symm h]
    simp_rw [h1, h2, Finset.sum_ite_eq', mem_range]
    simp [hu, hv]
  simp_rw [hstep]
  rw [Finset.sum_comm]
  have hdeg : ∀ k ∈ range (m + 1),
      (∑ e : Fin m, ((if G.u e = k then (1 : ℝ) else 0) + (if G.v e = k then (1 : ℝ) else 0)) * f k) =
      (if k < 2 then (1 : ℝ) else 2) * f k := by
    intro k hk
    rw [← Finset.sum_mul, G.deg_eq k (Nat.lt_succ_iff.mp (mem_range.mp hk))]
  rw [sum_congr rfl hdeg]
  have hsp : range (m + 1) = {0, 1} ∪ Ico 2 (m + 1) := by
    ext k; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega
  have hdj : Disjoint ({0, 1} : Finset ℕ) (Ico 2 (m + 1)) := by
    rw [disjoint_left]; intro k h1 h2
    simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
  rw [hsp, sum_union hdj]
  simp only [sum_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) by decide), sum_singleton]
  have h01 : (if (0 : ℕ) < 2 then (1 : ℝ) else 2) * f 0 + (if (1 : ℕ) < 2 then (1 : ℝ) else 2) * f 1 =
      f 0 + f 1 := by norm_num
  have htail : ∑ k ∈ Ico 2 (m + 1), (if k < 2 then (1 : ℝ) else 2) * f k =
      2 * ∑ k ∈ Ico 2 (m + 1), f k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk; simp only [mem_Ico] at hk
    have hn : ¬ (k < 2) := by omega
    simp [hn]
  rw [h01, htail]

/-- Canonical path `0 - 2 - 3 - ... - m - 1` (for `m ≥ 2`) and single edge `0 - 1` (for `m = 1`). -/
def canonGraph (m : ℕ) (hm : 1 ≤ m) : DegreeOneTwoGraph m where
  u e :=
    if m = 1 then 0
    else if e.val = 0 then 0
    else if e.val = m - 1 then 1
    else e.val + 1
  v e :=
    if m = 1 then 1
    else if e.val = 0 then 2
    else if e.val = m - 1 then m
    else e.val + 2
  edge_lt e := by
    split_ifs <;> omega
  edge_le e := by
    split_ifs <;> omega
  deg_eq k hk := by
    by_cases hm1 : m = 1
    · subst hm1
      rw [Fin.sum_univ_one]
      interval_cases k <;> norm_num
    · have hm2 : 2 ≤ m := by omega
      simp only [hm1, ↓reduceIte]
      -- Evaluate sum over Fin m = range m cleanly by splitting e = 0, e = m - 1, and interior.
      rw [Fin.sum_univ_eq_sum_range (fun e =>
        (if (if e = 0 then 0 else if e = m - 1 then 1 else e + 1) = k then (1 : ℝ) else 0) +
        (if (if e = 0 then 2 else if e = m - 1 then m else e + 2) = k then (1 : ℝ) else 0)) m]
      have hsp : range m = {0, m - 1} ∪ Ico 1 (m - 1) := by
        ext e; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega
      have hdj : Disjoint ({0, m - 1} : Finset ℕ) (Ico 1 (m - 1)) := by
        rw [disjoint_left]; intro e h1 h2
        simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
      have h0ne : (0 : ℕ) ≠ m - 1 := by omega
      rw [hsp, sum_union hdj, sum_insert (by simp [h0ne]), sum_singleton]
      simp only [↓reduceIte, h0ne.symm]
      have hint : ∑ e ∈ Ico 1 (m - 1),
          ((if (if e = 0 then 0 else if e = m - 1 then 1 else e + 1) = k then (1 : ℝ) else 0) +
           (if (if e = 0 then 2 else if e = m - 1 then m else e + 2) = k then (1 : ℝ) else 0)) =
          (if 2 ≤ k ∧ k < m then (1 : ℝ) else 0) + (if 3 ≤ k ∧ k ≤ m then (1 : ℝ) else 0) := by
        have hrew : ∀ e ∈ Ico 1 (m - 1),
            ((if (if e = 0 then 0 else if e = m - 1 then 1 else e + 1) = k then (1 : ℝ) else 0) +
             (if (if e = 0 then 2 else if e = m - 1 then m else e + 2) = k then (1 : ℝ) else 0)) =
            (if e = k - 1 ∧ 1 ≤ k then (1 : ℝ) else 0) + (if e = k - 2 ∧ 2 ≤ k then (1 : ℝ) else 0) := by
          intro e he; simp only [mem_Ico] at he
          have he0 : e ≠ 0 := by omega
          have hem : e ≠ m - 1 := by omega
          simp only [he0, hem, ↓reduceIte]
          congr 1
          · by_cases h : e + 1 = k <;> by_cases h' : e = k - 1 ∧ 1 ≤ k <;> simp_all <;> omega
          · by_cases h : e + 2 = k <;> by_cases h' : e = k - 2 ∧ 2 ≤ k <;> simp_all <;> omega
        rw [sum_congr rfl hrew, sum_add_distrib]
        congr 1
        · by_cases hk1 : 1 ≤ k
          · simp only [hk1, and_true, Finset.sum_ite_eq', mem_Ico]
            by_cases h : 2 ≤ k ∧ k < m
            · have : 1 ≤ k - 1 ∧ k - 1 < m - 1 := by omega
              simp [h, this]
            · have : ¬ (1 ≤ k - 1 ∧ k - 1 < m - 1) := by omega
              simp [h, this]
          · simp [hk1, show ¬ (2 ≤ k ∧ k < m) by omega]
        · by_cases hk2 : 2 ≤ k
          · simp only [hk2, and_true, Finset.sum_ite_eq', mem_Ico]
            by_cases h : 3 ≤ k ∧ k ≤ m
            · have : 1 ≤ k - 2 ∧ k - 2 < m - 1 := by omega
              simp [h, this]
            · have : ¬ (1 ≤ k - 2 ∧ k - 2 < m - 1) := by omega
              simp [h, this]
          · simp [hk2, show ¬ (3 ≤ k ∧ k ≤ m) by omega]
      rw [hint]
      by_cases hk0 : k = 0
      · subst hk0; norm_num [show m ≠ 0 by omega]
      · by_cases hk1 : k = 1
        · subst hk1; norm_num [show m ≠ 1 by omega]
        · by_cases hk2 : k = 2
          · subst hk2
            by_cases hm2' : m = 2
            · subst hm2'; norm_num
            · have : 2 < m := by omega
              simp [this, hm2']
              norm_num
          · by_cases hkm : k = m
            · subst hkm
              have h3k : 3 ≤ k := by omega
              have hnk2 : ¬ (k < 2) := by omega
              simp [Ne.symm hk0, Ne.symm hk1, Ne.symm hk2, h3k, hnk2]
              norm_num
            · have h3k : 3 ≤ k := by omega
              have hltm : k < m := by omega
              have hnk2 : ¬ (k < 2) := by omega
              have h2ne : (2 : ℕ) ≠ k := by omega
              have hmne : m ≠ k := by omega
              simp [Ne.symm hk0, Ne.symm hk1, h2ne, hmne, h3k, hltm, hk, hnk2, show 2 ≤ k by omega]
              norm_num

/-- Permuting `{2, ..., m}` (fixing `0` and `1`) transforms any `DegreeOneTwoGraph m`
into another valid `DegreeOneTwoGraph m`. -/
def permGraph {m : ℕ} (G : DegreeOneTwoGraph m) (σ : Equiv.Perm ℕ)
    (h0 : σ 0 = 0) (h1 : σ 1 = 1) (hmem : ∀ k, k ≤ m ↔ σ k ≤ m) : DegreeOneTwoGraph m where
  u e := min (σ (G.u e)) (σ (G.v e))
  v e := max (σ (G.u e)) (σ (G.v e))
  edge_lt e := by
    have hne : σ (G.u e) ≠ σ (G.v e) := fun h => (G.edge_lt e).ne (σ.injective h)
    exact lt_of_le_of_ne (min_le_max) (by
      rcases le_total (σ (G.u e)) (σ (G.v e)) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; exact hne
      · rw [min_eq_right hle, max_eq_left hle]; exact hne.symm)
  edge_le e := max_le ((hmem _).mp ((G.edge_lt e).le.trans (G.edge_le e))) ((hmem _).mp (G.edge_le e))
  deg_eq k hk := by
    have hsymm_le : σ.symm k ≤ m := (hmem (σ.symm k)).mpr (by simpa using hk)
    have hsymm_lt2 : σ.symm k < 2 ↔ k < 2 := by
      have h0s : σ.symm 0 = 0 := (Equiv.symm_apply_eq σ).mpr h0.symm
      have h1s : σ.symm 1 = 1 := (Equiv.symm_apply_eq σ).mpr h1.symm
      constructor
      · intro h
        have : σ.symm k = 0 ∨ σ.symm k = 1 := by omega
        rcases this with h' | h'
        · have : k = 0 := by rw [← σ.apply_symm_apply k, h', h0]
          omega
        · have : k = 1 := by rw [← σ.apply_symm_apply k, h', h1]
          omega
      · intro h
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl | rfl <;> simp [h0s, h1s]
    have hterm : ∀ e : Fin m,
        ((if min (σ (G.u e)) (σ (G.v e)) = k then (1 : ℝ) else 0) +
         (if max (σ (G.u e)) (σ (G.v e)) = k then (1 : ℝ) else 0)) =
        ((if G.u e = σ.symm k then (1 : ℝ) else 0) +
         (if G.v e = σ.symm k then (1 : ℝ) else 0)) := by
      intro e
      have h1 : σ (G.u e) = k ↔ G.u e = σ.symm k := Equiv.apply_eq_iff_eq_symm_apply σ
      have h2 : σ (G.v e) = k ↔ G.v e = σ.symm k := Equiv.apply_eq_iff_eq_symm_apply σ
      rcases le_total (σ (G.u e)) (σ (G.v e)) with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]; simp only [h1, h2]
      · rw [min_eq_right hle, max_eq_left hle]; simp only [h1, h2]; ring
    simp_rw [hterm]
    rw [G.deg_eq (σ.symm k) hsymm_le]
    by_cases h : k < 2 <;> simp [h, hsymm_lt2]

/-- Every pair `(a, b)` with `a < b ≤ m` and `2 ≤ b` occurs as an edge of some `DegreeOneTwoGraph m`. -/
lemma exists_graph_with_edge {m a b : ℕ} (hab : a < b) (hbm : b ≤ m) (hb2 : 2 ≤ b) :
    ∃ (G : DegreeOneTwoGraph m) (e : Fin m), G.u e = a ∧ G.v e = b := by
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  let C := canonGraph m hm1
  have hswap_fix : ∀ x y : ℕ, 2 ≤ x → x ≤ m → 2 ≤ y → y ≤ m →
      (Equiv.swap x y 0 = 0) ∧ (Equiv.swap x y 1 = 1) ∧ (∀ k, k ≤ m ↔ Equiv.swap x y k ≤ m) := by
    intro x y hx2 hxm hy2 hym
    refine ⟨Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
            Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), fun k => ?_⟩
    by_cases hkx : k = x
    · subst hkx; simp [hxm, hym]
    · by_cases hky : k = y
      · subst hky; simp [hxm, hym]
      · rw [Equiv.swap_apply_of_ne_of_ne hkx hky]
  by_cases ha0 : a = 0
  · subst ha0
    obtain ⟨h0, h1, hmem⟩ := hswap_fix 2 b le_rfl hm2 hb2 hbm
    refine ⟨permGraph C (Equiv.swap 2 b) h0 h1 hmem, ⟨0, by omega⟩, ?_, ?_⟩
    · simp only [permGraph, C, canonGraph, show m ≠ 1 by omega, ↓reduceIte, h0,
        Equiv.swap_apply_left]; exact min_eq_left (Nat.zero_le b)
    · simp only [permGraph, C, canonGraph, show m ≠ 1 by omega, ↓reduceIte, h0,
        Equiv.swap_apply_left]; exact max_eq_right (Nat.zero_le b)
  · by_cases ha1 : a = 1
    · subst ha1
      obtain ⟨h0, h1, hmem⟩ := hswap_fix m b hm2 le_rfl hb2 hbm
      refine ⟨permGraph C (Equiv.swap m b) h0 h1 hmem, ⟨m - 1, by omega⟩, ?_, ?_⟩
      · simp only [permGraph, C, canonGraph, show m ≠ 1 by omega, show m - 1 ≠ 0 by omega,
          ↓reduceIte, h1, Equiv.swap_apply_left]; exact min_eq_left (by omega)
      · simp only [permGraph, C, canonGraph, show m ≠ 1 by omega, show m - 1 ≠ 0 by omega,
          ↓reduceIte, h1, Equiv.swap_apply_left]; exact max_eq_right (by omega)
    · -- 2 ≤ a < b ≤ m, so m ≥ 3 and edge e = 1 in canonGraph m is (2, 3)!
      have ha2 : 2 ≤ a := by omega
      have hm3 : 3 ≤ m := by omega
      let σ₁ := Equiv.swap 2 a
      obtain ⟨h01, h11, hmem1⟩ := hswap_fix 2 a le_rfl hm2 ha2 (by omega)
      let c3 := σ₁ 3
      have hc3_ge2 : 2 ≤ c3 := by
        dsimp [c3, σ₁]
        by_cases h3a : (3 : ℕ) = a
        · rw [← h3a, Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (by decide) h3a]; omega
      have hc3_lem : c3 ≤ m := (hmem1 3).mp hm3
      have hc3_nea : c3 ≠ a := fun h => by
        have := σ₁.injective (h.trans (Equiv.swap_apply_left 2 a).symm)
        omega
      let σ₂ := Equiv.swap c3 b
      obtain ⟨h02, h12, hmem2⟩ := hswap_fix c3 b hc3_ge2 hc3_lem hb2 hbm
      let σ := σ₁.trans σ₂
      have h0 : σ 0 = 0 := by simp [σ, σ₁, σ₂, h01, h02]
      have h1 : σ 1 = 1 := by simp [σ, σ₁, σ₂, h11, h12]
      have hmem : ∀ k, k ≤ m ↔ σ k ≤ m := fun k => (hmem1 k).trans (hmem2 (σ₁ k))
      have hσ2 : σ 2 = a := by
        simp only [σ, Equiv.trans_apply, σ₁, Equiv.swap_apply_left, σ₂]
        exact Equiv.swap_apply_of_ne_of_ne hc3_nea.symm (by omega)
      have hσ3 : σ 3 = b := by
        simp only [σ, Equiv.trans_apply, σ₂]
        exact Equiv.swap_apply_left c3 b
      refine ⟨permGraph C σ h0 h1 hmem, ⟨1, by omega⟩, ?_, ?_⟩
      · have h1ne : (1 : ℕ) ≠ m - 1 := by omega
        simp only [permGraph, C, canonGraph, show m ≠ 1 by omega, Nat.one_ne_zero, h1ne,
          ↓reduceIte, hσ2, hσ3]
        exact min_eq_left hab.le
      · have h1ne : (1 : ℕ) ≠ m - 1 := by omega
        simp only [permGraph, C, canonGraph, show m ≠ 1 by omega, Nat.one_ne_zero, h1ne,
          ↓reduceIte, hσ2, hσ3]
        exact max_eq_right hab.le

/-! ### Exact Parametric Dual Identity for `T ≥ 4` and Exact `T = 3` Lower Bound -/

/-- Exact marginal weight `m_k` in the `G = 2` adversarial dual for `T ≥ 4`. -/
def dualMarg (T : ℕ) (c h : ℝ) (k : ℕ) : ℝ :=
  let D_s := c + ((T : ℝ) - 1) * h
  if k < 2 then h / D_s
  else if k = T - 2 then (c + 2 * h) / D_s
  else 2 * h / D_s

/-- Exact dual stationarity sum for `a_i` (`3 ≤ i < T`):
`(i - 2) * W_i * (h / D_s) + ∑_{r = i}^{T - 1} W_r * m_{r - 1} = W_i`. -/
lemma dual_stationarity_a {T : ℕ} {c h : ℝ} (hT : 4 ≤ T) (hh : 0 < h) (hc : h < c)
    {i : ℕ} (hi3 : 3 ≤ i) (hiT : i < T) :
    ((i - 2 : ℕ) : ℝ) * orderWeight T c h i * (h / (c + ((T : ℝ) - 1) * h)) +
      ∑ r ∈ Ico i T, orderWeight T c h r * dualMarg T c h (r - 1) =
      orderWeight T c h i := by
  have hDpos : 0 < c + ((T : ℝ) - 1) * h := by
    have : (4 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  have hDne : c + ((T : ℝ) - 1) * h ≠ 0 := ne_of_gt hDpos
  -- Induct downwards on d = T - 1 - i (so i = T - 1 - d).
  have hd_le : T - 1 - i ≤ T - 4 := by omega
  have hi_eq : i = T - 1 - (T - 1 - i) := by omega
  rw [hi_eq]
  generalize T - 1 - i = d at hd_le ⊢
  clear hi_eq hi3 hiT i
  induction d with
  | zero =>
    simp only [Nat.sub_zero, show Ico (T - 1) T = {T - 1} from by
      ext r; simp only [mem_Ico, mem_singleton]; omega, sum_singleton]
    have heq2 : T - 1 - 1 = T - 2 := by omega
    have hnotlt : ¬ (T - 2 < 2) := by omega
    simp only [dualMarg, heq2, hnotlt, ↓reduceIte]
    have hsub3 : ((T - 1 - 2 : ℕ) : ℝ) = (T : ℝ) - 3 := by
      rw [show T - 1 - 2 = T - 3 by omega, Nat.cast_sub (by omega)]; norm_num
    rw [hsub3]
    set D_s : ℝ := c + ((T : ℝ) - 1) * h
    change ((T : ℝ) - 3) * orderWeight T c h (T - 1) * (h / D_s) +
      orderWeight T c h (T - 1) * ((c + 2 * h) / D_s) = orderWeight T c h (T - 1)
    have hDne' : D_s ≠ 0 := hDne
    field_simp [hDne']
    dsimp [D_s]; ring
  | succ d ih =>
    have hstep_ico : Ico (T - 1 - (d + 1)) T = insert (T - 1 - (d + 1)) (Ico (T - 1 - d) T) := by
      ext r; simp only [mem_Ico, mem_insert]; omega
    have hnotmem : T - 1 - (d + 1) ∉ Ico (T - 1 - d) T := by simp; omega
    rw [hstep_ico, sum_insert hnotmem]
    have hih := ih (by omega)
    have hm_val : dualMarg T c h (T - 1 - (d + 1) - 1) = 2 * h / (c + ((T : ℝ) - 1) * h) := by
      unfold dualMarg
      have h1 : ¬ (T - 1 - (d + 1) - 1 < 2) := by omega
      have h2 : T - 1 - (d + 1) - 1 ≠ T - 2 := by omega
      simp [h1, h2]
    rw [hm_val]
    have hW_diff : orderWeight T c h (T - 1 - (d + 1)) = orderWeight T c h (T - 1 - d) + h := by
      unfold orderWeight
      have h1 : T - (T - 1 - (d + 1)) = (T - (T - 1 - d)) + 1 := by omega
      rw [h1]; push_cast; ring
    have hi_sub : ((T - 1 - d - 2 : ℕ) : ℝ) = ((T - 1 - (d + 1) - 2 : ℕ) : ℝ) + 1 := by
      have : T - 1 - d - 2 = (T - 1 - (d + 1) - 2) + 1 := by omega
      rw [this]; push_cast; ring
    have hi_W : orderWeight T c h (T - 1 - (d + 1)) + ((T - 1 - (d + 1) - 2 : ℕ) : ℝ) * h + h =
        c + ((T : ℝ) - 1) * h := by
      unfold orderWeight
      have h1 : ((T - (T - 1 - (d + 1)) : ℕ) : ℝ) + ((T - 1 - (d + 1) - 2 : ℕ) : ℝ) =
          (T : ℝ) - 2 := by
        have hnat : (T - (T - 1 - (d + 1))) + (T - 1 - (d + 1) - 2) + 2 = T := by omega
        have hcast : (((T - (T - 1 - (d + 1))) + (T - 1 - (d + 1) - 2) + 2 : ℕ) : ℝ) = (T : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast
        linarith
      linarith [congrArg (· * h) h1]
    -- Subtract ih from target using field_simp / linear algebra
    have hkey : ((T - 1 - (d + 1) - 2 : ℕ) : ℝ) * orderWeight T c h (T - 1 - (d + 1)) * (h / (c + ((T : ℝ) - 1) * h)) +
        orderWeight T c h (T - 1 - (d + 1)) * (2 * h / (c + ((T : ℝ) - 1) * h)) -
        ((T - 1 - d - 2 : ℕ) : ℝ) * orderWeight T c h (T - 1 - d) * (h / (c + ((T : ℝ) - 1) * h)) = h := by
      rw [hi_sub, hW_diff]
      have : ((T - 1 - (d + 1) - 2 : ℕ) : ℝ) * (orderWeight T c h (T - 1 - d) + h) * (h / (c + ((T : ℝ) - 1) * h)) +
          (orderWeight T c h (T - 1 - d) + h) * (2 * h / (c + ((T : ℝ) - 1) * h)) -
          (((T - 1 - (d + 1) - 2 : ℕ) : ℝ) + 1) * orderWeight T c h (T - 1 - d) * (h / (c + ((T : ℝ) - 1) * h)) =
          ((orderWeight T c h (T - 1 - d) + h) + ((T - 1 - (d + 1) - 2 : ℕ) : ℝ) * h + h) * (h / (c + ((T : ℝ) - 1) * h)) := by
        ring
      rw [this, ← hW_diff, hi_W]
      field_simp [hDne]
    linarith

/-- Exact weighted sum of marginals:
`∑_{k = 0}^{T - 2} m_k = (c + (2*T - 4)*h) / (c + (T - 1)*h)`. -/
lemma sum_dualMarg {T : ℕ} {c h : ℝ} (hT : 4 ≤ T) (hh : 0 < h) (hc : h < c) :
    ∑ k ∈ range (T - 1), dualMarg T c h k = (c + (2 * (T : ℝ) - 4) * h) / (c + ((T : ℝ) - 1) * h) := by
  have hDne : c + ((T : ℝ) - 1) * h ≠ 0 := by
    have : (4 : ℝ) ≤ T := by exact_mod_cast hT
    nlinarith
  have hsp : range (T - 1) = {0, 1} ∪ Ico 2 (T - 2) ∪ {T - 2} := by
    ext k; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega
  have hdj1 : Disjoint ({0, 1} : Finset ℕ) (Ico 2 (T - 2)) := by
    rw [disjoint_left]; intro k h1 h2
    simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
  have hdj2 : Disjoint ({0, 1} ∪ Ico 2 (T - 2)) ({T - 2} : Finset ℕ) := by
    rw [disjoint_left]; intro k h1 h2
    simp only [mem_union, mem_insert, mem_singleton, mem_Ico] at h1
    simp only [mem_singleton] at h2; omega
  rw [hsp, sum_union hdj2, sum_union hdj1]
  rw [sum_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) by decide), sum_singleton, sum_singleton]
  have hmid : ∑ k ∈ Ico 2 (T - 2), dualMarg T c h k =
      ((T - 4 : ℕ) : ℝ) * (2 * h / (c + ((T : ℝ) - 1) * h)) := by
    have hcon : ∀ k ∈ Ico 2 (T - 2), dualMarg T c h k = 2 * h / (c + ((T : ℝ) - 1) * h) := by
      intro k hk; simp only [mem_Ico] at hk
      unfold dualMarg
      have h1 : ¬ (k < 2) := by omega
      have h2 : k ≠ T - 2 := by omega
      simp [h1, h2]
    rw [sum_congr rfl hcon, sum_const, Nat.card_Ico, show T - 2 - 2 = T - 4 by omega, nsmul_eq_mul]
  rw [hmid]
  have h0 : dualMarg T c h 0 = h / (c + ((T : ℝ) - 1) * h) := by simp [dualMarg]
  have h1 : dualMarg T c h 1 = h / (c + ((T : ℝ) - 1) * h) := by simp [dualMarg]
  have hlast : dualMarg T c h (T - 2) = (c + 2 * h) / (c + ((T : ℝ) - 1) * h) := by
    unfold dualMarg
    simp [show ¬ (T - 2 < 2) by omega]
  rw [h0, h1, hlast, Nat.cast_sub (by omega : 4 ≤ T)]
  push_cast
  field_simp [hDne]
  ring

/-- **THE EXACT PARAMETRIC DUAL IDENTITY (`T ≥ 4`):**
For EVERY horizon `T ≥ 4`, EVERY `0 < h < c`, EVERY affine rule `(a, A)`,
EVERY `costG : DegreeOneTwoGraph (T - 3)`, and EVERY family `nnG i : DegreeOneTwoGraph (i - 2)`,
the dual-weighted average of `J(z)` over `costG` and `{T - 2}` equals
`denseLdrValue T c h` PLUS an explicit positive-weight combination of coverage & nonnegativity slacks! -/
theorem dual_exact_identity_ge4 {T : ℕ} {c h : ℝ} (hT : 4 ≤ T) (hh : 0 < h) (hc : h < c)
    (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ)
    (costG : DegreeOneTwoGraph (T - 3))
    (nnG : (i : ℕ) → 3 ≤ i → i < T → DegreeOneTwoGraph (i - 2)) :
    let D_s := c + ((T : ℝ) - 1) * h
    let β₁ := h * (c + ((T : ℝ) - 2) * h) / D_s
    let α₀ := h + β₁
    (h / D_s) * (∑ e : Fin (T - 3), J T c h (affine a A) (pairPath (costG.u e) (costG.v e))) +
      ((c + 2 * h) / D_s) * J T c h (affine a A) (unitPath (T - 2)) =
    denseLdrValue T c h +
      α₀ * (a 0 - 1) +
      β₁ * a 1 +
      (h * (h / D_s)) * (a 0 + a 1 + A 1 0 - 2) +
      (orderWeight T c h 2 * (h / D_s)) * (a 0 + a 1 + a 2 + A 1 0 + A 2 0 - 2) +
      (orderWeight T c h 2 * (h / D_s)) * (a 0 + a 1 + a 2 + A 2 1 - 2) +
      (∑ i ∈ Ico 3 T, (orderWeight T c h i * dualMarg T c h (i - 1)) *
        ((∑ r ∈ range (i + 1), a r) + A i (i - 1) - 2)) +
      (∑ i ∈ (Ico 3 T).attach, (orderWeight T c h i.1 * (h / D_s)) *
        ∑ e : Fin (i.1 - 2),
          uAt a A i.1 (pairPath ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).u e)
                                ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).v e))) := by
  dsimp only
  set D_s : ℝ := c + ((T : ℝ) - 1) * h
  have hT4R : (4 : ℝ) ≤ T := by exact_mod_cast hT
  have hDpos : 0 < D_s := by dsimp [D_s]; nlinarith
  have hDne : D_s ≠ 0 := ne_of_gt hDpos
  -- Step 1: Simplify LHS using J_pair_eq, J_unit_eq, and graph_endpoint_sum on costG!
  have hLHS :
      (h / D_s) * (∑ e : Fin (T - 3), J T c h (affine a A) (pairPath (costG.u e) (costG.v e))) +
        ((c + 2 * h) / D_s) * J T c h (affine a A) (unitPath (T - 2)) =
      (∑ i ∈ range T, orderWeight T c h i * a i) +
      ∑ k ∈ range (T - 1), dualMarg T c h k * costSlope T c h A k := by
    have hpair : ∀ e : Fin (T - 3),
        J T c h (affine a A) (pairPath (costG.u e) (costG.v e)) =
        (∑ i ∈ range T, orderWeight T c h i * a i) +
          (costSlope T c h A (costG.u e) + costSlope T c h A (costG.v e)) := by
      intro e
      have huv : costG.u e ≠ costG.v e := (costG.edge_lt e).ne
      have hv : costG.v e < T := by have := costG.edge_le e; omega
      have hu : costG.u e < T := (costG.edge_lt e).trans hv
      rw [J_pair_eq huv hu hv]; ring
    simp_rw [hpair]
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [graph_endpoint_sum (by omega : 1 ≤ T - 3) costG (costSlope T c h A)]
    rw [J_unit_eq (by omega : T - 2 < T)]
    have hmass : (h / D_s) * ((T - 3 : ℕ) : ℝ) + (c + 2 * h) / D_s = 1 := by
      rw [Nat.cast_sub (by omega : 3 ≤ T)]; push_cast; field_simp [hDne]; dsimp [D_s]; ring
    have hslope_sum : ∑ k ∈ range (T - 1), dualMarg T c h k * costSlope T c h A k =
        (h / D_s) * (costSlope T c h A 0 + costSlope T c h A 1 +
          2 * ∑ k ∈ Ico 2 (T - 3 + 1), costSlope T c h A k) +
        ((c + 2 * h) / D_s) * costSlope T c h A (T - 2) := by
      have hsp : range (T - 1) = {0, 1} ∪ Ico 2 (T - 2) ∪ {T - 2} := by
        ext k; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega
      have hdj1 : Disjoint ({0, 1} : Finset ℕ) (Ico 2 (T - 2)) := by
        rw [disjoint_left]; intro k h1 h2
        simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
      have hdj2 : Disjoint ({0, 1} ∪ Ico 2 (T - 2)) ({T - 2} : Finset ℕ) := by
        rw [disjoint_left]; intro k h1 h2
        simp only [mem_union, mem_insert, mem_singleton, mem_Ico] at h1
        simp only [mem_singleton] at h2; omega
      rw [hsp, sum_union hdj2, sum_union hdj1,
        sum_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) by decide), sum_singleton, sum_singleton]
      have h0 : dualMarg T c h 0 = h / D_s := by simp [dualMarg, D_s]
      have h1 : dualMarg T c h 1 = h / D_s := by simp [dualMarg, D_s]
      have hl : dualMarg T c h (T - 2) = (c + 2 * h) / D_s := by
        unfold dualMarg; simp [show ¬ (T - 2 < 2) by omega, D_s]
      have hmid : ∑ k ∈ Ico 2 (T - 2), dualMarg T c h k * costSlope T c h A k =
          (h / D_s) * (2 * ∑ k ∈ Ico 2 (T - 3 + 1), costSlope T c h A k) := by
        rw [show T - 3 + 1 = T - 2 by omega, mul_sum, mul_sum]
        apply sum_congr rfl; intro k hk; simp only [mem_Ico] at hk
        unfold dualMarg
        have hn1 : ¬ (k < 2) := by omega
        have hn2 : k ≠ T - 2 := by omega
        simp only [hn1, hn2, ↓reduceIte, D_s]; ring
      rw [h0, h1, hl, hmid]; ring
    rw [hslope_sum]
    calc (h / D_s) * (((T - 3 : ℕ) : ℝ) * ∑ i ∈ range T, orderWeight T c h i * a i +
            (costSlope T c h A 0 + costSlope T c h A 1 + 2 * ∑ k ∈ Ico 2 (T - 3 + 1), costSlope T c h A k)) +
          (c + 2 * h) / D_s * ((∑ i ∈ range T, orderWeight T c h i * a i) + costSlope T c h A (T - 2))
        = ((h / D_s) * ((T - 3 : ℕ) : ℝ) + (c + 2 * h) / D_s) * (∑ i ∈ range T, orderWeight T c h i * a i) +
          ((h / D_s) * (costSlope T c h A 0 + costSlope T c h A 1 + 2 * ∑ k ∈ Ico 2 (T - 3 + 1), costSlope T c h A k) +
            (c + 2 * h) / D_s * costSlope T c h A (T - 2)) := by ring
      _ = _ := by rw [hmass, one_mul]
  -- Step 2: Expand the nonnegativity graph sum on RHS using graph_endpoint_sum!
  have hNN_sum :
      (∑ i ∈ (Ico 3 T).attach, (orderWeight T c h i.1 * (h / D_s)) *
        ∑ e : Fin (i.1 - 2),
          uAt a A i.1 (pairPath ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).u e)
                                ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).v e))) =
      (∑ i ∈ Ico 3 T, ((i - 2 : ℕ) : ℝ) * orderWeight T c h i * (h / D_s) * a i) +
      (∑ i ∈ Ico 3 T, orderWeight T c h i * (∑ k ∈ range (i - 1), dualMarg T c h k * A i k)) := by
    have hinner : ∀ i : {x // x ∈ Ico 3 T},
        (orderWeight T c h i.1 * (h / D_s)) *
          ∑ e : Fin (i.1 - 2),
            uAt a A i.1 (pairPath ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).u e)
                                  ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).v e)) =
        ((i.1 - 2 : ℕ) : ℝ) * orderWeight T c h i.1 * (h / D_s) * a i.1 +
          orderWeight T c h i.1 * (∑ k ∈ range (i.1 - 1), dualMarg T c h k * A i.1 k) := by
      rintro ⟨i, hi⟩
      have hi3 : 3 ≤ i := (mem_Ico.mp hi).1
      have hiT : i < T := (mem_Ico.mp hi).2
      let Gi := nnG i hi3 hiT
      have hterm : ∀ e : Fin (i - 2),
          uAt a A i (pairPath (Gi.u e) (Gi.v e)) = a i + (A i (Gi.u e) + A i (Gi.v e)) := by
        intro e
        have huv : Gi.u e ≠ Gi.v e := (Gi.edge_lt e).ne
        have hv : Gi.v e < i := by have := Gi.edge_le e; omega
        have hu : Gi.u e < i := (Gi.edge_lt e).trans hv
        rw [uAt_pair huv hu hv]; ring
      change (orderWeight T c h i * (h / D_s)) * ∑ e : Fin (i - 2), uAt a A i (pairPath (Gi.u e) (Gi.v e)) = _
      simp_rw [hterm]
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [graph_endpoint_sum (by omega : 1 ≤ i - 2) Gi (A i)]
      have hmarg_row : ∑ k ∈ range (i - 1), dualMarg T c h k * A i k =
          (h / D_s) * (A i 0 + A i 1 + 2 * ∑ k ∈ Ico 2 (i - 2 + 1), A i k) := by
        have hsp : range (i - 1) = {0, 1} ∪ Ico 2 (i - 1) := by
          ext k; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega
        have hdj : Disjoint ({0, 1} : Finset ℕ) (Ico 2 (i - 1)) := by
          rw [disjoint_left]; intro k h1 h2
          simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
        rw [hsp, sum_union hdj, sum_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) by decide), sum_singleton]
        have h0 : dualMarg T c h 0 = h / D_s := by simp [dualMarg, D_s]
        have h1 : dualMarg T c h 1 = h / D_s := by simp [dualMarg, D_s]
        have hmid : ∑ k ∈ Ico 2 (i - 1), dualMarg T c h k * A i k =
            (h / D_s) * (2 * ∑ k ∈ Ico 2 (i - 2 + 1), A i k) := by
          rw [show i - 2 + 1 = i - 1 by omega, mul_sum, mul_sum]
          apply sum_congr rfl; intro k hk; simp only [mem_Ico] at hk
          unfold dualMarg
          have hn1 : ¬ (k < 2) := by omega
          have hn2 : k ≠ T - 2 := by omega
          simp only [hn1, hn2, ↓reduceIte, D_s]; ring
        rw [h0, h1, hmid]; ring
      rw [hmarg_row]; ring
    rw [sum_congr rfl (fun i _ => hinner i), sum_attach (Ico 3 T) (fun i =>
      ((i - 2 : ℕ) : ℝ) * orderWeight T c h i * (h / D_s) * a i +
      orderWeight T c h i * (∑ k ∈ range (i - 1), dualMarg T c h k * A i k)), sum_add_distrib]
  -- Step 3: Swap double sum of A_{i, k} in LHS!
  have hA_LHS : ∑ k ∈ range (T - 1), dualMarg T c h k * costSlope T c h A k =
      (orderWeight T c h 1 * (h / D_s)) * A 1 0 +
      (orderWeight T c h 2 * (h / D_s)) * (A 2 0 + A 2 1) +
      (∑ i ∈ Ico 3 T, orderWeight T c h i * (∑ k ∈ range (i - 1), dualMarg T c h k * A i k)) +
      (∑ i ∈ Ico 3 T, orderWeight T c h i * dualMarg T c h (i - 1) * A i (i - 1)) -
      h * ∑ k ∈ range (T - 1), ((T - k : ℕ) : ℝ) * dualMarg T c h k := by
    unfold costSlope
    simp_rw [mul_sub, sum_sub_distrib]
    have hD_term : ∑ k ∈ range (T - 1), dualMarg T c h k * (((T - k : ℕ) : ℝ) * h) =
        h * ∑ k ∈ range (T - 1), ((T - k : ℕ) : ℝ) * dualMarg T c h k := by
      rw [mul_sum]; apply sum_congr rfl; intro k _; ring
    rw [hD_term]
    congr 1
    -- Swap ∑_{k < T-1} m_k ∑_{i ∈ Ico (k+1) T} W_i A i k = ∑_{i ∈ Ico 1 T} W_i ∑_{k < i} m_k A i k
    have hswap : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ range (n - 1), dualMarg T c h k * (∑ i ∈ Ico (k + 1) n, orderWeight T c h i * A i k) =
        ∑ i ∈ Ico 1 n, orderWeight T c h i * (∑ k ∈ range i, dualMarg T c h k * A i k) := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ p =>
          rw [Nat.add_sub_cancel, sum_range_succ, sum_Ico_succ_top' (by omega : 1 ≤ p + 1)]
          have hih := ih (by omega)
          simp only [Nat.add_sub_cancel] at hih
          rw [show Ico (p + 1) (p + 2) = {p + 1} from by ext x; simp only [mem_Ico, mem_singleton]; omega, sum_singleton]
          have hsplit : ∑ k ∈ range p, dualMarg T c h k *
              (∑ i ∈ Ico (k + 1) (p + 2), orderWeight T c h i * A i k) =
              (∑ k ∈ range p, dualMarg T c h k *
                (∑ i ∈ Ico (k + 1) (p + 1), orderWeight T c h i * A i k)) +
              (∑ k ∈ range p, dualMarg T c h k * (orderWeight T c h (p + 1) * A (p + 1) k)) := by
            rw [← sum_add_distrib]
            apply sum_congr rfl; intro k hk
            have hkp : k < p := mem_range.mp hk
            rw [sum_Ico_succ_top' (by omega : k + 1 ≤ p + 1)]; ring
          rw [hsplit, hih, sum_range_succ, mul_add, mul_sum]
          have htail : ∑ k ∈ range p, dualMarg T c h k * (orderWeight T c h (p + 1) * A (p + 1) k) =
              ∑ k ∈ range p, orderWeight T c h (p + 1) * (dualMarg T c h k * A (p + 1) k) := by
            apply sum_congr rfl; intro k _; ring
          rw [htail]; ring
    rw [hswap T (by omega)]
    have hsp : Ico 1 T = {1, 2} ∪ Ico 3 T := by
      ext i; simp only [mem_Ico, mem_union, mem_insert, mem_singleton]; omega
    have hdj : Disjoint ({1, 2} : Finset ℕ) (Ico 3 T) := by
      rw [disjoint_left]; intro i h1 h2
      simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
    rw [hsp, sum_union hdj, sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), sum_singleton]
    have h1 : orderWeight T c h 1 * ∑ k ∈ range 1, dualMarg T c h k * A 1 k =
        orderWeight T c h 1 * (h / D_s) * A 1 0 := by
      simp [sum_range_one, dualMarg, D_s]; ring
    have h2 : orderWeight T c h 2 * ∑ k ∈ range 2, dualMarg T c h k * A 2 k =
        orderWeight T c h 2 * (h / D_s) * (A 2 0 + A 2 1) := by
      simp [sum_range_succ, dualMarg, D_s]; ring
    have h3 : ∑ i ∈ Ico 3 T, orderWeight T c h i * ∑ k ∈ range i, dualMarg T c h k * A i k =
        (∑ i ∈ Ico 3 T, orderWeight T c h i * ∑ k ∈ range (i - 1), dualMarg T c h k * A i k) +
        (∑ i ∈ Ico 3 T, orderWeight T c h i * dualMarg T c h (i - 1) * A i (i - 1)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro i hi; simp only [mem_Ico] at hi
      have hri : range i = insert (i - 1) (range (i - 1)) := by
        ext x; simp only [mem_range, mem_insert]; omega
      rw [hri, sum_insert (by simp), add_comm]
      ring
    rw [h1, h2, h3]; ring
  -- Step 4: Swap double sum of a_r in the cover(i) terms for i ∈ Ico 3 T!
  have ha_cover_swap :
      ∑ i ∈ Ico 3 T, (orderWeight T c h i * dualMarg T c h (i - 1)) * (∑ r ∈ range (i + 1), a r) =
      (a 0 + a 1 + a 2) * (∑ i ∈ Ico 3 T, orderWeight T c h i * dualMarg T c h (i - 1)) +
      ∑ r ∈ Ico 3 T, (∑ i ∈ Ico r T, orderWeight T c h i * dualMarg T c h (i - 1)) * a r := by
    have hsplit : ∀ i ∈ Ico 3 T, ∑ r ∈ range (i + 1), a r =
        (a 0 + a 1 + a 2) + ∑ r ∈ Ico 3 (i + 1), a r := by
      intro i hi; simp only [mem_Ico] at hi
      have hs : range (i + 1) = {0, 1, 2} ∪ Ico 3 (i + 1) := by
        ext r; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega
      have hd : Disjoint ({0, 1, 2} : Finset ℕ) (Ico 3 (i + 1)) := by
        rw [disjoint_left]; intro r h1 h2
        simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
      rw [hs, sum_union hd,
        sum_insert (show (0 : ℕ) ∉ ({1, 2} : Finset ℕ) by decide),
        sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), sum_singleton]
      ring
    rw [sum_congr rfl (fun i hi => by rw [hsplit i hi, mul_add]), sum_add_distrib, ← Finset.sum_mul]
    congr 1
    · ring
    · -- Swap ∑_{i ∈ Ico 3 T} f(i) * ∑_{r ∈ Ico 3 (i+1)} a r = ∑_{r ∈ Ico 3 T} (∑_{i ∈ Ico r T} f(i)) * a r
      let f : ℕ → ℝ := fun i => orderWeight T c h i * dualMarg T c h (i - 1)
      change ∑ i ∈ Ico 3 T, f i * ∑ r ∈ Ico 3 (i + 1), a r =
          ∑ r ∈ Ico 3 T, (∑ i ∈ Ico r T, f i) * a r
      have hsw : ∀ n : ℕ, 3 ≤ n →
          ∑ i ∈ Ico 3 n, f i * ∑ r ∈ Ico 3 (i + 1), a r =
          ∑ r ∈ Ico 3 n, (∑ i ∈ Ico r n, f i) * a r := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ (show 3 ≤ m + 1 by omega)) with hm | hm
          · have hm2 : m = 2 := by omega
            subst hm2; simp
          · have hm3 : 3 ≤ m := by omega
            rw [sum_Ico_succ_top' hm3, ih hm3, sum_Ico_succ_top' hm3]
            rw [sum_Ico_succ_top' (by omega : 3 ≤ m), mul_add, mul_sum]
            have h1 : ∑ r ∈ Ico 3 m, (∑ i ∈ Ico r (m + 1), f i) * a r =
                (∑ r ∈ Ico 3 m, (∑ i ∈ Ico r m, f i) * a r) +
                ∑ r ∈ Ico 3 m, f m * a r := by
              rw [← sum_add_distrib]
              apply sum_congr rfl; intro r hr; simp only [mem_Ico] at hr
              rw [sum_Ico_succ_top' hr.2.le]; ring
            rw [h1, show Ico m (m + 1) = {m} from by ext x; simp only [mem_Ico, mem_singleton]; omega, sum_singleton]
            ring
      exact hsw T (by omega)
  -- Step 5: Compute the exact tail constant sum S_3 = ∑_{i ∈ Ico 3 T} W_i * m_{i - 1}!
  have hS3 : ∑ i ∈ Ico 3 T, orderWeight T c h i * dualMarg T c h (i - 1) =
      orderWeight T c h 2 * (1 - 2 * h / D_s) := by
    have hstat3 := dual_stationarity_a hT hh hc (i := 3) le_rfl (by omega)
    have hW2 : orderWeight T c h 2 = orderWeight T c h 3 + h := by
      unfold orderWeight; rw [show T - 2 = (T - 3) + 1 by omega]; push_cast; ring
    have h3sub : ((3 - 2 : ℕ) : ℝ) = 1 := by norm_num
    rw [h3sub, one_mul] at hstat3
    -- Note: W_3 * (1 - h / D_s) = W_2 * (1 - 2*h/D_s) ? Wait: check!
    -- W_3 * (D_s - h) vs W_2 * (D_s - 2h):
    -- Wait: at T=4, W_3 = c+h, W_2 = c+2h, D_s = c+3h.
    --   W_3 * (D_s - h) = (c+h)(c+2h)!!
    --   W_2 * (D_s - 2h) = (c+2h)(c+h)!! EQUAL!!
    -- At general T: W_3 = c + (T-3)h, W_2 = c + (T-2)h, D_s = c + (T-1)h!
    --   W_3 * (D_s - h) = (c + (T-3)h)(c + (T-2)h) = W_2 * (D_s - 2h)!! IDENTICAL!!
    have hid : orderWeight T c h 3 - orderWeight T c h 3 * (h / D_s) =
        orderWeight T c h 2 * (1 - 2 * h / D_s) := by
      unfold orderWeight
      rw [Nat.cast_sub (by omega : 3 ≤ T), Nat.cast_sub (by omega : 2 ≤ T)]
      push_cast; field_simp [hDne]; dsimp [D_s]; ring
    linarith
  -- Step 6: Compute the exact identity relating the constant terms!
  -- Notice: ∑_{k < T-1} (W_{k+1} - (T-k)*h) * m_k = (c - h) * ∑_{k < T-1} m_k!
  have hconst_diff :
      (∑ i ∈ Ico 3 T, orderWeight T c h i * dualMarg T c h (i - 1)) +
        orderWeight T c h 1 * (h / D_s) + orderWeight T c h 2 * (h / D_s) -
        h * ∑ k ∈ range (T - 1), ((T - k : ℕ) : ℝ) * dualMarg T c h k =
      (c - h) * ((c + (2 * (T : ℝ) - 4) * h) / D_s) := by
    have hreindex : ∑ i ∈ Ico 3 T, orderWeight T c h i * dualMarg T c h (i - 1) =
        ∑ k ∈ Ico 2 (T - 1), orderWeight T c h (k + 1) * dualMarg T c h k := by
      refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_Ico] at hi ⊢; omega
      · intro i1 h1 i2 h2 heq; simp only [mem_Ico] at h1 h2; omega
      · intro k hk; simp only [mem_Ico] at hk; exact ⟨k + 1, mem_Ico.mpr (by omega), by omega⟩
      · intro i hi; simp only [mem_Ico] at hi; rw [show i - 1 + 1 = i by omega]
    have hall : (∑ i ∈ Ico 3 T, orderWeight T c h i * dualMarg T c h (i - 1)) +
        orderWeight T c h 1 * (h / D_s) + orderWeight T c h 2 * (h / D_s) =
        ∑ k ∈ range (T - 1), orderWeight T c h (k + 1) * dualMarg T c h k := by
      rw [hreindex]
      have hsp : range (T - 1) = {0, 1} ∪ Ico 2 (T - 1) := by
        ext k; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega
      have hdj : Disjoint ({0, 1} : Finset ℕ) (Ico 2 (T - 1)) := by
        rw [disjoint_left]; intro k h1 h2
        simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
      rw [hsp, sum_union hdj, sum_insert (show (0 : ℕ) ∉ ({1} : Finset ℕ) by decide), sum_singleton]
      have h0 : dualMarg T c h 0 = h / D_s := by simp [dualMarg, D_s]
      have h1 : dualMarg T c h 1 = h / D_s := by simp [dualMarg, D_s]
      rw [h0, h1]; ring
    rw [hall, mul_sum, ← sum_sub_distrib]
    have hterm : ∀ k ∈ range (T - 1),
        orderWeight T c h (k + 1) * dualMarg T c h k - h * (((T - k : ℕ) : ℝ) * dualMarg T c h k) =
        (c - h) * dualMarg T c h k := by
      intro k hk
      have hkT : k < T - 1 := mem_range.mp hk
      unfold orderWeight
      have hsub : ((T - k : ℕ) : ℝ) = ((T - (k + 1) : ℕ) : ℝ) + 1 := by
        have : T - k = (T - (k + 1)) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hsub]; ring
    rw [sum_congr rfl hterm, ← mul_sum, sum_dualMarg hT hh hc]
  -- Step 7: Combine everything! Every coefficient of a_0..a_{T-1}, A_{i,k}, and constant cancels identically!
  rw [hLHS, hA_LHS, hNN_sum]
  -- Expand ∑_{i ∈ Ico 3 T} W_i * m_{i-1} * (∑_{r ≤ i} a_r + A i (i-1) - 2)
  have hcov_exp :
      ∑ i ∈ Ico 3 T, (orderWeight T c h i * dualMarg T c h (i - 1)) *
        ((∑ r ∈ range (i + 1), a r) + A i (i - 1) - 2) =
      (a 0 + a 1 + a 2) * (∑ i ∈ Ico 3 T, orderWeight T c h i * dualMarg T c h (i - 1)) +
      (∑ r ∈ Ico 3 T, (∑ i ∈ Ico r T, orderWeight T c h i * dualMarg T c h (i - 1)) * a r) +
      (∑ i ∈ Ico 3 T, orderWeight T c h i * dualMarg T c h (i - 1) * A i (i - 1)) -
      2 * (∑ i ∈ Ico 3 T, orderWeight T c h i * dualMarg T c h (i - 1)) := by
    have h1 : ∀ i ∈ Ico 3 T,
        (orderWeight T c h i * dualMarg T c h (i - 1)) * ((∑ r ∈ range (i + 1), a r) + A i (i - 1) - 2) =
        (orderWeight T c h i * dualMarg T c h (i - 1)) * (∑ r ∈ range (i + 1), a r) +
        (orderWeight T c h i * dualMarg T c h (i - 1) * A i (i - 1)) -
        2 * (orderWeight T c h i * dualMarg T c h (i - 1)) := by
      intro i _; ring
    rw [sum_congr rfl h1, sum_sub_distrib, sum_add_distrib, ha_cover_swap, ← mul_sum]
  rw [hcov_exp]
  -- Split ∑_{i ∈ range T} W_i * a_i into {0, 1, 2} ∪ Ico 3 T and apply dual_stationarity_a on Ico 3 T!
  have ha_split : ∑ i ∈ range T, orderWeight T c h i * a i =
      orderWeight T c h 0 * a 0 + orderWeight T c h 1 * a 1 + orderWeight T c h 2 * a 2 +
      ∑ i ∈ Ico 3 T, orderWeight T c h i * a i := by
    have hsp : range T = {0, 1, 2} ∪ Ico 3 T := by
      ext i; simp only [mem_range, mem_union, mem_insert, mem_singleton, mem_Ico]; omega
    have hdj : Disjoint ({0, 1, 2} : Finset ℕ) (Ico 3 T) := by
      rw [disjoint_left]; intro i h1 h2
      simp only [mem_insert, mem_singleton] at h1; simp only [mem_Ico] at h2; omega
    rw [hsp, sum_union hdj,
      sum_insert (show (0 : ℕ) ∉ ({1, 2} : Finset ℕ) by decide),
      sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), sum_singleton]
    ring
  have ha_tail_eq :
      (∑ i ∈ Ico 3 T, ((i - 2 : ℕ) : ℝ) * orderWeight T c h i * (h / D_s) * a i) +
      (∑ r ∈ Ico 3 T, (∑ i ∈ Ico r T, orderWeight T c h i * dualMarg T c h (i - 1)) * a r) =
      ∑ i ∈ Ico 3 T, orderWeight T c h i * a i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i hi; simp only [mem_Ico] at hi
    have hst := dual_stationarity_a hT hh hc hi.1 hi.2
    rw [← add_mul]
    exact congrArg (· * a i) hst
  -- Check W_1 = h + W_2 and W_0 = 2*h + W_2
  have hW1 : orderWeight T c h 1 = orderWeight T c h 2 + h := by
    unfold orderWeight; rw [show T - 1 = (T - 2) + 1 by omega]; push_cast; ring
  have hW0 : orderWeight T c h 0 = orderWeight T c h 1 + h := by
    unfold orderWeight; rw [Nat.sub_zero, show T = (T - 1) + 1 by omega]; push_cast; ring
  -- Check exact a_0, a_1, a_2, and constant matches via ring + field_simp!
  have hconst_final :
      denseLdrValue T c h -
        (h + h * (c + ((T : ℝ) - 2) * h) / D_s) -
        2 * (h * (h / D_s)) -
        4 * (orderWeight T c h 2 * (h / D_s)) -
        2 * (orderWeight T c h 2 * (1 - 2 * h / D_s)) =
      (c - h) * ((c + (2 * (T : ℝ) - 4) * h) / D_s) -
        (orderWeight T c h 2 * (1 - 2 * h / D_s) + orderWeight T c h 1 * (h / D_s) + orderWeight T c h 2 * (h / D_s)) := by
    unfold denseLdrValue orderWeight
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_sub (by omega : 2 ≤ T)]
    push_cast
    rw [show c + h * ((T : ℝ) - 1) = D_s by dsimp [D_s]; ring]
    field_simp [hDne]
    dsimp [D_s]; ring
  have hcoeff0 :
      (h + h * (c + ((T : ℝ) - 2) * h) / D_s) + h * (h / D_s) + 2 * (orderWeight T c h 2 * (h / D_s)) +
        orderWeight T c h 2 * (1 - 2 * h / D_s) = orderWeight T c h 0 := by
    unfold orderWeight
    rw [Nat.sub_zero, Nat.cast_sub (by omega : 2 ≤ T)]
    push_cast; field_simp [hDne]; dsimp [D_s]; ring
  have hcoeff1 :
      h * (c + ((T : ℝ) - 2) * h) / D_s + h * (h / D_s) + 2 * (orderWeight T c h 2 * (h / D_s)) +
        orderWeight T c h 2 * (1 - 2 * h / D_s) = orderWeight T c h 1 := by
    unfold orderWeight
    rw [Nat.cast_sub (by omega : 1 ≤ T), Nat.cast_sub (by omega : 2 ≤ T)]
    push_cast; field_simp [hDne]; dsimp [D_s]; ring
  have hcoeff2 :
      2 * (orderWeight T c h 2 * (h / D_s)) + orderWeight T c h 2 * (1 - 2 * h / D_s) =
        orderWeight T c h 2 := by ring
  have hc0a : ((h + h * (c + ((T : ℝ) - 2) * h) / D_s) + h * (h / D_s) + 2 * (orderWeight T c h 2 * (h / D_s)) +
        orderWeight T c h 2 * (1 - 2 * h / D_s)) * a 0 = orderWeight T c h 0 * a 0 := congrArg (· * a 0) hcoeff0
  have hc1a : (h * (c + ((T : ℝ) - 2) * h) / D_s + h * (h / D_s) + 2 * (orderWeight T c h 2 * (h / D_s)) +
        orderWeight T c h 2 * (1 - 2 * h / D_s)) * a 1 = orderWeight T c h 1 * a 1 := congrArg (· * a 1) hcoeff1
  have hc2a : (2 * (orderWeight T c h 2 * (h / D_s)) + orderWeight T c h 2 * (1 - 2 * h / D_s)) * a 2 =
        orderWeight T c h 2 * a 2 := congrArg (· * a 2) hcoeff2
  have hA10c : orderWeight T c h 1 * (h / D_s) * A 1 0 =
        h * (h / D_s) * A 1 0 + orderWeight T c h 2 * (h / D_s) * A 1 0 := by rw [hW1]; ring
  have hS3a : (a 0 + a 1 + a 2) * (∑ i ∈ Ico 3 T, orderWeight T c h i * dualMarg T c h (i - 1)) =
        (a 0 + a 1 + a 2) * (orderWeight T c h 2 * (1 - 2 * h / D_s)) := congrArg ((a 0 + a 1 + a 2) * ·) hS3
  rw [ha_split]
  linarith [ha_tail_eq, hS3, hS3a, hconst_diff, hconst_final, hc0a, hc1a, hc2a, hA10c]

/-- Universal lower bound for ALL `T ≥ 3` and `0 < h < c`: EVERY feasible LDR incurs
worst-case cost at least `denseLdrValue T c h`. -/
theorem dense_ldr_lower_bound {T : ℕ} {c h : ℝ} (hT : 3 ≤ T) (hh : 0 < h) (hc : h < c)
    {a : ℕ → ℝ} {A : ℕ → ℕ → ℝ} (hf : Feasible T 2 (affine a A))
    {v : ℝ} (hv : ∀ z, Adm T 2 z → J T c h (affine a A) z ≤ v) :
    denseLdrValue T c h ≤ v := by
  by_cases hT3 : T = 3
  · subst hT3
    -- At T = 3, denseLdrValue 3 c h = 2c + 2h = adaptive lower bound!
    have hcov0 : (1 : ℝ) ≤ a 0 := affine_cover_zero hf (by omega)
    have hnn1 : 0 ≤ a 1 := by
      simpa [uAt_zero] using feasible_uAt_nonneg hf (z := 0) (by simp [Adm, D]) (i := 1) (by omega)
    have hcov21 : (2 : ℝ) ≤ a 0 + a 1 + a 2 + A 2 1 := by
      have h := affine_pair_cover_ge hf (i := 2) (k := 1) (by omega) (by omega)
      simp only [sum_range_succ, sum_range_zero, zero_add,
        show Ico 2 3 = {2} from rfl, sum_singleton] at h
      linarith
    have hJe1 := hv (unitPath 1) (unitPath_adm (by omega))
    rw [J_unit_eq (by omega)] at hJe1
    simp only [sum_range_succ, sum_range_zero, zero_add, costSlope,
      show Ico 2 3 = {2} from rfl, sum_singleton, orderWeight] at hJe1
    unfold denseLdrValue
    norm_num at hJe1 ⊢
    nlinarith
  · have hT4 : 4 ≤ T := by omega
    let costG := canonGraph (T - 3) (by omega)
    let nnG : (i : ℕ) → 3 ≤ i → i < T → DegreeOneTwoGraph (i - 2) :=
      fun i hi3 _ => canonGraph (i - 2) (by omega)
    have hid := dual_exact_identity_ge4 hT4 hh hc a A costG nnG
    dsimp only at hid
    set D_s : ℝ := c + ((T : ℝ) - 1) * h
    have hT4R : (4 : ℝ) ≤ T := by exact_mod_cast hT4
    have hDpos : 0 < D_s := by dsimp [D_s]; nlinarith
    have hDne : D_s ≠ 0 := ne_of_gt hDpos
    -- Upper bound LHS by v using hv on every edge of costG and unitPath (T - 2).
    have hLHS_le :
        (h / D_s) * (∑ e : Fin (T - 3), J T c h (affine a A) (pairPath (costG.u e) (costG.v e))) +
          ((c + 2 * h) / D_s) * J T c h (affine a A) (unitPath (T - 2)) ≤ v := by
      have h1 : ∑ e : Fin (T - 3), J T c h (affine a A) (pairPath (costG.u e) (costG.v e)) ≤
          ((T - 3 : ℕ) : ℝ) * v := by
        calc _ ≤ ∑ _e : Fin (T - 3), v := sum_le_sum fun e _ =>
                hv _ (pairPath_adm (costG.edge_lt e).ne
                  ((costG.edge_lt e).trans (by have := costG.edge_le e; omega))
                  (by have := costG.edge_le e; omega))
          _ = ((T - 3 : ℕ) : ℝ) * v := by simp
      have h2 : J T c h (affine a A) (unitPath (T - 2)) ≤ v := hv _ (unitPath_adm (by omega))
      have hm1 : 0 ≤ h / D_s := div_nonneg hh.le hDpos.le
      have hm2 : 0 ≤ (c + 2 * h) / D_s := div_nonneg (by linarith) hDpos.le
      have hmass : (h / D_s) * ((T - 3 : ℕ) : ℝ) + (c + 2 * h) / D_s = 1 := by
        rw [Nat.cast_sub (by omega : 3 ≤ T)]; push_cast; field_simp [hDne]; dsimp [D_s]; ring
      have hst1 := mul_le_mul_of_nonneg_left h1 hm1
      have hst2 := mul_le_mul_of_nonneg_left h2 hm2
      linarith [hst1, hst2, congrArg (· * v) hmass]
    -- Every slack term on RHS is ≥ 0!
    have hc0 : 0 < c := hh.trans hc
    have hT2pos : 0 < c + ((T : ℝ) - 2) * h := by nlinarith
    have hs0 : 0 ≤ (h + h * (c + ((T : ℝ) - 2) * h) / D_s) * (a 0 - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (affine_cover_zero hf (by omega)))
    have hs1 : 0 ≤ (h * (c + ((T : ℝ) - 2) * h) / D_s) * a 1 :=
      mul_nonneg (by positivity) (by simpa [uAt_zero] using feasible_uAt_nonneg hf (z := 0) (by simp [Adm, D]) (i := 1) (by omega))
    have hs2 : 0 ≤ (h * (h / D_s)) * (a 0 + a 1 + A 1 0 - 2) := by
      have hcov := affine_pair_cover_ge hf (i := 1) (k := 0) (by omega) (by omega)
      simp only [sum_range_succ, sum_range_zero, zero_add, show Ico 1 2 = {1} from rfl, sum_singleton] at hcov
      exact mul_nonneg (by positivity) (by linarith)
    have hs3 : 0 ≤ (orderWeight T c h 2 * (h / D_s)) * (a 0 + a 1 + a 2 + A 1 0 + A 2 0 - 2) := by
      have hcov := affine_pair_cover_ge hf (i := 2) (k := 0) (by omega) (by omega)
      simp only [sum_range_succ, sum_range_zero, zero_add, show Ico 1 3 = {1, 2} from rfl,
        sum_insert (show (1 : ℕ) ∉ ({2} : Finset ℕ) by decide), sum_singleton] at hcov
      have hW2 : 0 ≤ orderWeight T c h 2 := by unfold orderWeight; positivity
      exact mul_nonneg (by positivity) (by linarith)
    have hs4 : 0 ≤ (orderWeight T c h 2 * (h / D_s)) * (a 0 + a 1 + a 2 + A 2 1 - 2) := by
      have hcov := affine_pair_cover_ge hf (i := 2) (k := 1) (by omega) (by omega)
      simp only [sum_range_succ, sum_range_zero, zero_add, show Ico 2 3 = {2} from rfl, sum_singleton] at hcov
      have hW2 : 0 ≤ orderWeight T c h 2 := by unfold orderWeight; positivity
      exact mul_nonneg (by positivity) (by linarith)
    have hs5 : 0 ≤ ∑ i ∈ Ico 3 T, (orderWeight T c h i * dualMarg T c h (i - 1)) *
        ((∑ r ∈ range (i + 1), a r) + A i (i - 1) - 2) := by
      apply sum_nonneg; intro i hi; simp only [mem_Ico] at hi
      have hcov := affine_pair_cover_ge hf (i := i) (k := i - 1) (by omega) hi.2
      rw [show i - 1 + 1 = i by omega, show Ico i (i + 1) = {i} from by ext x; simp only [mem_Ico, mem_singleton]; omega, sum_singleton] at hcov
      have hW : 0 ≤ orderWeight T c h i := by unfold orderWeight; positivity
      have hm : 0 ≤ dualMarg T c h (i - 1) := by
        unfold dualMarg; split_ifs <;> exact div_nonneg (by linarith) hDpos.le
      exact mul_nonneg (mul_nonneg hW hm) (by linarith)
    have hs6 : 0 ≤ ∑ i ∈ (Ico 3 T).attach, (orderWeight T c h i.1 * (h / D_s)) *
        ∑ e : Fin (i.1 - 2),
          uAt a A i.1 (pairPath ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).u e)
                                ((nnG i.1 (mem_Ico.mp i.2).1 (mem_Ico.mp i.2).2).v e)) := by
      apply sum_nonneg; rintro ⟨i, hi⟩ _
      have hi3 : 3 ≤ i := (mem_Ico.mp hi).1
      have hiT : i < T := (mem_Ico.mp hi).2
      have hW : 0 ≤ orderWeight T c h i := by unfold orderWeight; positivity
      refine mul_nonneg (mul_nonneg hW (div_nonneg hh.le hDpos.le)) (sum_nonneg fun e _ => ?_)
      let Gi := nnG i hi3 hiT
      exact feasible_uAt_nonneg hf
        (pairPath_adm (Gi.edge_lt e).ne
          ((Gi.edge_lt e).trans (by have := Gi.edge_le e; omega))
          (by have := Gi.edge_le e; omega)) hiT
    linarith

/-- Part I & Part II combined: exact `sInf` equality, attainment, and strict 3-way separation for `T ≥ 4`. -/
theorem exact_value_and_separation {T : ℕ} {c h : ℝ} (hT : 3 ≤ T) (hh : 0 < h) (hc : h < c) :
    (sInf (Levels T 2 c h DenseLDR) = denseLdrValue T c h ∧
     denseLdrValue T c h ∈ Levels T 2 c h DenseLDR) ∧
    (4 ≤ T →
      sInf (Levels T 2 c h (fun _ => True)) < denseLdrValue T c h ∧
      denseLdrValue T c h < c + h * (T : ℝ) + (c - h) * 2) := by
  obtain ⟨a, A, hfeas, ⟨hworst, _⟩, _⟩ := exists_sharp_optimal_ldr hT hh hc
  have hmem : denseLdrValue T c h ∈ Levels T 2 c h DenseLDR :=
    ⟨affine a A, ⟨a, A, rfl⟩, hfeas, hworst⟩
  have hlb : ∀ v ∈ Levels T 2 c h DenseLDR, denseLdrValue T c h ≤ v := by
    rintro v ⟨_, ⟨a', A', rfl⟩, hf', hv'⟩
    exact dense_ldr_lower_bound hT hh hc hf' hv'
  refine ⟨⟨le_antisymm (csInf_le ⟨denseLdrValue T c h, hlb⟩ hmem) (le_csInf ⟨_, hmem⟩ hlb), hmem⟩, ?_⟩
  intro hT4
  rw [adaptive_value (by decide : 1 ≤ 2) (by omega : 2 ≤ T) (by linarith) hh.le]
  rw [max_eq_right (sub_nonneg.mpr hc.le)]
  unfold denseLdrValue
  have hT4R : (4 : ℝ) ≤ T := by exact_mod_cast hT4
  have hDpos : 0 < c + h * ((T : ℝ) - 1) := by nlinarith
  have hgap_pos : 0 < h * (c - h) * ((T : ℝ) - 3) / (c + h * ((T : ℝ) - 1)) := by
    have hnum : 0 < h * (c - h) * ((T : ℝ) - 3) :=
      mul_pos (mul_pos hh (sub_pos.mpr hc)) (by linarith)
    exact div_pos hnum hDpos
  have hgap_lt : h * (c - h) * ((T : ℝ) - 3) / (c + h * ((T : ℝ) - 1)) < c - h := by
    rw [div_lt_iff₀ hDpos]
    nlinarith
  constructor <;> linarith

end Solution.DualCertificate
