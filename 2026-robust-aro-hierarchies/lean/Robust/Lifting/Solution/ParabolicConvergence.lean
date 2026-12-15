import Robust.Lifting.Challenge

/-!
# Part II Proof: Exact Sharp `1/(k+1)²` Optimal-Knot Convergence Rate in `P7GeneratorHierarchy`

Proves Part II of `Challenge.p7_o8_causal_lifting_collapse_and_multistage_gap`:
1. Universal optimal-knot lower bound `1 / (k + 1)² ≤ η` for EVERY `G : Dictionary 1 1`
   (arbitrary direction and arbitrary `k` knots) via an elementary inductive pigeonhole lemma
   producing a knot-free subinterval `[a, b] ⊆ [-1, 1]` of width `≥ 2 / (k + 1)` and midpoint
   linearity of ReLU features,
2. Exact matching upper bound and attainment `1 / (k + 1)² ∈ levels (parabolaUniformDict k) k`
   via the uniform secant ReLU rule with constant hinge weight `4 / (k + 1)`.
-/

noncomputable section

open scoped BigOperators
open BridgeFormalV2 AroProofs.P7GeneratorHierarchy AroProofs.BridgeP7CausalLiftingO8 Challenge

namespace Solution.ParabolicConvergence

/-! ## Section 1: Universal Optimal-Knot Lower Bound via Inductive Pigeonhole -/

/-- For any `k` real breakpoints `z : Fin k → ℝ` and any interval `[L, R]` (`L ≤ R`),
there exists a subinterval `[a, b] ⊆ [L, R]` of length `≥ (R - L) / (k + 1)` containing
no breakpoint in its open interior `(a, b)`. -/
lemma exists_wide_knot_free_subinterval :
    ∀ (k : ℕ) (L R : ℝ) (_hLR : L ≤ R) (z : Fin k → ℝ),
      ∃ a b : ℝ, L ≤ a ∧ a ≤ b ∧ b ≤ R ∧
        (R - L) / ((k : ℝ) + 1) ≤ b - a ∧
        ∀ j : Fin k, z j ≤ a ∨ b ≤ z j := by
  intro k
  induction k with
  | zero =>
    intro L R hLR _
    exact ⟨L, R, le_rfl, hLR, le_rfl, by simp, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro L R hLR z
    classical
    let S : Finset (Fin (k + 1)) := Finset.univ.filter (fun j => L < z j ∧ z j < R)
    by_cases hS : S.Nonempty
    · obtain ⟨j0, hj0_mem, hj0_min⟩ := Finset.exists_min_image S z hS
      have hj0_bounds : L < z j0 ∧ z j0 < R := (Finset.mem_filter.mp hj0_mem).2
      let m : ℝ := z j0
      have hLm : L ≤ m := le_of_lt hj0_bounds.1
      have hmR : m ≤ R := le_of_lt hj0_bounds.2
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      by_cases hleft : (R - L) / (((k + 1 : ℕ) : ℝ) + 1) ≤ m - L
      · refine ⟨L, m, le_rfl, hLm, hmR, hleft, fun j => ?_⟩
        by_cases hjL : z j ≤ L
        · exact Or.inl hjL
        · by_cases hjR : R ≤ z j
          · exact Or.inr (le_trans hmR hjR)
          · push Not at hjL hjR
            have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjL, hjR⟩
            exact Or.inr (hj0_min j hjS)
      · push Not at hleft
        -- Map `Fin k` into `Fin (k + 1)` avoiding `j0` via `Fin.succAbove j0`
        let z' : Fin k → ℝ := fun i => z (j0.succAbove i)
        obtain ⟨a, b, hma, hab, hbR, hwidth, hfree⟩ := ih m R hmR z'
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hstep : (R - L) / (((k + 1 : ℕ) : ℝ) + 1) ≤ (R - m) / ((k : ℝ) + 1) := by
          rw [div_le_div_iff₀ hk1_pos hk_pos]
          have hmul : m - L < (R - L) / (((k + 1 : ℕ) : ℝ) + 1) := hleft
          have hmul' : (m - L) * (((k + 1 : ℕ) : ℝ) + 1) < R - L :=
            (lt_div_iff₀ hk1_pos).mp hmul
          push_cast at hmul' ⊢
          nlinarith
        refine ⟨a, b, le_trans hLm hma, hab, hbR, le_trans hstep hwidth, fun j => ?_⟩
        by_cases hjj0 : j = j0
        · subst hjj0; exact Or.inl hma
        · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjj0
          rw [← hi]
          exact hfree i
    · refine ⟨L, R, le_rfl, hLR, le_rfl, ?_, fun j => ?_⟩
      · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        exact div_le_self (sub_nonneg.mpr hLR) hk1
      · by_contra hnot
        push Not at hnot
        exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnot.1, hnot.2⟩⟩

lemma max_zero_midpoint {u v t : ℝ}
    (h : (u ≤ t ∧ v ≤ t) ∨ (t ≤ u ∧ t ≤ v)) :
    max (0 : ℝ) ((u + v) / 2 - t) = (max (0 : ℝ) (u - t) + max (0 : ℝ) (v - t)) / 2 := by
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    ring

lemma parabola_universal_lower (k : ℕ) (G : Dictionary 1 1) (eta : ℝ)
    (heta : eta ∈ levels G k (boxND 1) parabolaOk parabolaCost) :
    1 / ((k : ℝ) + 1) ^ 2 ≤ eta := by
  rcases heta with ⟨p, hp⟩
  let dir : Vec 1 →ₗ[ℝ] ℝ := G.direction (Fin.last 1) 0
  let c : ℝ := dir (fun _ => 1)
  have hdir : ∀ t : ℝ, dir (fun _ => t) = t * c := by
    intro t
    have hv : (fun _ : Fin 1 => t) = t • (fun _ : Fin 1 => (1 : ℝ)) := by
      funext _; simp
    rw [hv, map_smul, smul_eq_mul]
  -- Define breakpoints z j = knot j / c (or 0 when c = 0)
  let z : Fin k → ℝ := fun j =>
    if c = 0 then 0 else G.knot (Fin.last 1) 0 j.val / c
  obtain ⟨a, b, ha1, hab, hb1, hwidth, hfree⟩ :=
    exists_wide_knot_free_subinterval k (-1) 1 (by norm_num) z
  let mid : ℝ := (a + b) / 2
  have hmem : ∀ t : ℝ, -1 ≤ t → t ≤ 1 → (fun _ : Fin 1 => t) ∈ boxND 1 :=
    fun t h1 h2 _ => ⟨h1, h2⟩
  have ha_ok := (hp (fun _ => a) (hmem a ha1 (le_trans hab hb1))).1
  have hb_ok := (hp (fun _ => b) (hmem b (le_trans ha1 hab) hb1)).1
  have hmid_cost := (hp (fun _ => mid) (hmem mid (by dsimp [mid]; linarith) (by dsimp [mid]; linarith))).2
  -- Show `phi` at `mid` is the midpoint of `phi` at `a` and `phi` at `b`
  have hphi_mid :
      phi G k (Fin.last 1) (observedPrefix (Fin.last 1) (fun _ => mid)) =
      (1 / 2 : ℝ) • phi G k (Fin.last 1) (observedPrefix (Fin.last 1) (fun _ => a)) +
      (1 / 2 : ℝ) • phi G k (Fin.last 1) (observedPrefix (Fin.last 1) (fun _ => b)) := by
    funext feat
    have hobs : ∀ t : ℝ, observedPrefix (Fin.last 1) (fun _ : Fin 1 => t) = (fun _ : Fin 1 => t) :=
      fun _ => rfl
    rw [hobs mid, hobs a, hobs b]
    cases feat with
    | inl i =>
      simp only [phi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mid]
      ring
    | inr jb =>
      rcases jb with ⟨j0, b0⟩
      have hj0 : j0 = 0 := Subsingleton.elim j0 0
      subst hj0
      simp only [phi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change max 0 (dir (fun _ => mid) - G.knot (Fin.last 1) 0 b0.val) =
        1 / 2 * max 0 (dir (fun _ => a) - G.knot (Fin.last 1) 0 b0.val) +
        1 / 2 * max 0 (dir (fun _ => b) - G.knot (Fin.last 1) 0 b0.val)
      rw [hdir mid, hdir a, hdir b]
      have hmid_eq : mid * c = (a * c + b * c) / 2 := by dsimp [mid]; ring
      rw [hmid_eq]
      have hsame :
          (a * c ≤ G.knot (Fin.last 1) 0 b0.val ∧ b * c ≤ G.knot (Fin.last 1) 0 b0.val) ∨
          (G.knot (Fin.last 1) 0 b0.val ≤ a * c ∧ G.knot (Fin.last 1) 0 b0.val ≤ b * c) := by
        rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
        · have hc_ne : c ≠ 0 := ne_of_lt hc_neg
          have hzb : z b0 = G.knot (Fin.last 1) 0 b0.val / c := by simp [z, hc_ne]
          rcases hfree b0 with hle | hge
          · rw [hzb, div_le_iff_of_neg hc_neg] at hle
            exact Or.inl ⟨hle, le_trans (mul_le_mul_of_nonpos_right hab (le_of_lt hc_neg)) hle⟩
          · rw [hzb, le_div_iff_of_neg hc_neg] at hge
            exact Or.inr ⟨le_trans hge (mul_le_mul_of_nonpos_right hab (le_of_lt hc_neg)), hge⟩
        · rw [hc_zero]
          simp only [mul_zero]
          rcases le_total (0 : ℝ) (G.knot (Fin.last 1) 0 b0.val) with h | h
          · exact Or.inl ⟨h, h⟩
          · exact Or.inr ⟨h, h⟩
        · have hc_ne : c ≠ 0 := ne_of_gt hc_pos
          have hzb : z b0 = G.knot (Fin.last 1) 0 b0.val / c := by simp [z, hc_ne]
          rcases hfree b0 with hle | hge
          · rw [hzb, div_le_iff₀ hc_pos] at hle
            exact Or.inr ⟨hle, le_trans hle (mul_le_mul_of_nonneg_right hab (le_of_lt hc_pos))⟩
          · rw [hzb, le_div_iff₀ hc_pos] at hge
            exact Or.inl ⟨le_trans (mul_le_mul_of_nonneg_right hab (le_of_lt hc_pos)) hge, hge⟩
      have hm := max_zero_midpoint hsame
      linarith
  -- Midpoint linearity of the policy readout
  have hy_mid :
      policy G p (fun _ => mid) (Fin.last 1) 0 =
        (policy G p (fun _ => a) (Fin.last 1) 0 + policy G p (fun _ => b) (Fin.last 1) 0) / 2 := by
    simp only [policy, hphi_mid, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  unfold parabolaOk at ha_ok hb_ok
  unfold parabolaCost at hmid_cost
  rw [hy_mid] at hmid_cost
  have ha_sq : a ^ 2 ≤ policy G p (fun _ => a) (Fin.last 1) 0 := ha_ok
  have hb_sq : b ^ 2 ≤ policy G p (fun _ => b) (Fin.last 1) 0 := hb_ok
  have hm_bd : (policy G p (fun _ => a) (Fin.last 1) 0 + policy G p (fun _ => b) (Fin.last 1) 0) / 2 -
      ((a + b) / 2) ^ 2 ≤ eta := hmid_cost
  have h1 : (b - a) ^ 2 / 4 ≤ eta := by nlinarith
  have h2 : 1 / ((k : ℝ) + 1) ^ 2 ≤ (b - a) ^ 2 / 4 := by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsub : 2 / ((k : ℝ) + 1) ≤ b - a := by
      have : (1 - (-1 : ℝ)) / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) := by ring
      rwa [this] at hwidth
    have hsq : (2 / ((k : ℝ) + 1)) ^ 2 ≤ (b - a) ^ 2 := by
      nlinarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (le_of_lt hpos)]
    have heq : (2 / ((k : ℝ) + 1)) ^ 2 / 4 = 1 / ((k : ℝ) + 1) ^ 2 := by
      field_simp [ne_of_gt hpos]; ring
    linarith
  exact le_trans h2 h1

/-! ## Section 2: Constructive Uniform Secant ReLU Policy & Exact Attainment -/

/-- Uniform grid nodes `z_j = -1 + 2*j/(k+1)` for `j = 0, ..., k + 1`. -/
def uNode (k j : ℕ) : ℝ := -1 + 2 * (j : ℝ) / ((k : ℝ) + 1)

lemma uNode_zero (k : ℕ) : uNode k 0 = -1 := by simp [uNode]

lemma uNode_last (k : ℕ) : uNode k (k + 1) = 1 := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold uNode; push_cast; field_simp [hk]; ring

lemma uNode_step (k j : ℕ) : uNode k (j + 1) - uNode k j = 2 / ((k : ℝ) + 1) := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  unfold uNode; push_cast; field_simp [hk]; ring

lemma uNode_mono (k : ℕ) {i j : ℕ} (hij : i ≤ j) : uNode k i ≤ uNode k j := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  unfold uNode
  have h1 : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  have h2 : 2 * (i : ℝ) / ((k : ℝ) + 1) ≤ 2 * (j : ℝ) / ((k : ℝ) + 1) :=
    div_le_div_of_nonneg_right (by linarith) (le_of_lt hk)
  linarith

lemma secant_prefix_identity (k : ℕ) (x : ℝ) :
    ∀ r : ℕ,
      (-1 + 2 / ((k : ℝ) + 1)) + (-2 + 2 / ((k : ℝ) + 1)) * x +
        ∑ j ∈ Finset.range r, (4 / ((k : ℝ) + 1)) * (x - uNode k (j + 1)) =
      (uNode k r + uNode k (r + 1)) * x - uNode k r * uNode k (r + 1) := by
  intro r
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  induction r with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, uNode_zero]
    unfold uNode; push_cast; field_simp [hk]; ring
  | succ r ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    unfold uNode; push_cast; field_simp [hk]; ring

lemma exists_uniform_cell (k : ℕ) {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    ∃ r : ℕ, r ≤ k ∧ uNode k r ≤ x ∧ x ≤ uNode k (r + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  by_cases htop : x = 1
  · refine ⟨k, le_rfl, ?_, ?_⟩
    · rw [htop, ← uNode_last k]; exact uNode_mono k (Nat.le_succ k)
    · rw [uNode_last k, htop]
  · have hlt : x < 1 := lt_of_le_of_ne hhi htop
    let y : ℝ := (x + 1) * ((k : ℝ) + 1) / 2
    have hy0 : 0 ≤ y := by dsimp [y]; nlinarith
    have hy_lt : y < (k : ℝ) + 1 := by
      dsimp [y]
      have : (x + 1) / 2 < 1 := by linarith
      nlinarith
    let r : ℕ := Nat.floor y
    have hr_lt : r < k + 1 := by
      have hcast : (r : ℝ) < ((k + 1 : ℕ) : ℝ) := by
        push_cast; exact lt_of_le_of_lt (Nat.floor_le hy0) hy_lt
      exact_mod_cast hcast
    refine ⟨r, Nat.le_of_lt_succ hr_lt, ?_, ?_⟩
    · unfold uNode
      have h1 : (r : ℝ) ≤ y := Nat.floor_le hy0
      have h2 : 2 * (r : ℝ) / ((k : ℝ) + 1) ≤ x + 1 := by
        rw [div_le_iff₀ hk]; dsimp [y] at h1; linarith
      linarith
    · unfold uNode; push_cast
      have h1 : y < (r : ℝ) + 1 := Nat.lt_floor_add_one y
      have h2 : x + 1 ≤ 2 * ((r : ℝ) + 1) / ((k : ℝ) + 1) := by
        rw [le_div_iff₀ hk]; dsimp [y] at h1; linarith
      linarith

lemma parabola_uniform_mem (k : ℕ) :
    1 / ((k : ℝ) + 1) ^ 2 ∈
      levels (parabolaUniformDict k) k (boxND 1) parabolaOk parabolaCost := by
  let h : ℝ := 2 / ((k : ℝ) + 1)
  let wMap : (j : Fin 2) → (Feature j.val 1 k → ℝ) →ₗ[ℝ] Vec 1 := fun j =>
    if hj : j = Fin.last 1 then
      { toFun := fun f _ =>
          (-2 + h) * f (.inl ⟨0, by rw [hj]; norm_num⟩) +
            ∑ b : Fin k, (2 * h) * f (.inr (0, b))
        map_add' := fun u v => by
          funext _
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        map_smul' := fun c u => by
          funext _
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← mul_assoc, ← Finset.mul_sum]
          ring }
    else 0
  let p : Rule 1 1 k 1 := ⟨fun _ _ => -1 + h, wMap⟩
  refine ⟨p, fun x hx => ?_⟩
  have hx0 : -1 ≤ x 0 ∧ x 0 ≤ 1 := hx 0
  obtain ⟨r, hr_le, hlo, hhi⟩ := exists_uniform_cell k hx0.1 hx0.2
  have hpol :
      policy (parabolaUniformDict k) p x (Fin.last 1) 0 =
        (uNode k r + uNode k (r + 1)) * x 0 - uNode k r * uNode k (r + 1) := by
    have hval :
        policy (parabolaUniformDict k) p x (Fin.last 1) 0 =
          (-1 + h) + (-2 + h) * x 0 +
            ∑ b : Fin k, (2 * h) * max 0 (x 0 - uNode k (b.val + 1)) := by
      simp only [policy, p, wMap, ↓reduceDIte, Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
        phi, parabolaUniformDict, observedPrefix, Fin.val_last, uNode]
      rw [← add_assoc]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      congr 2
      push_cast; ring
    rw [hval]
    have hsum :
        ∑ b : Fin k, (2 * h) * max 0 (x 0 - uNode k (b.val + 1)) =
          ∑ j ∈ Finset.range r, (4 / ((k : ℝ) + 1)) * (x 0 - uNode k (j + 1)) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun j => (2 * h) * max 0 (x 0 - uNode k (j + 1))) k]
      have hsub : Finset.range r ⊆ Finset.range k := Finset.range_mono hr_le
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro j hj
        have hjr : j + 1 ≤ r := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have hle : uNode k (j + 1) ≤ x 0 := le_trans (uNode_mono k hjr) hlo
        rw [max_eq_right (sub_nonneg.mpr hle)]
        dsimp [h]; ring
      · intro j _ hjnot
        have hrj : r + 1 ≤ j + 1 := Nat.succ_le_succ (Nat.le_of_not_lt (by simpa using hjnot))
        have hge : x 0 ≤ uNode k (j + 1) := le_trans hhi (uNode_mono k hrj)
        rw [max_eq_left (sub_nonpos.mpr hge), mul_zero]
    rw [hsum]
    simpa [h] using secant_prefix_identity k (x 0) r
  have hdiff :
      policy (parabolaUniformDict k) p x (Fin.last 1) 0 - (x 0) ^ 2 =
        (x 0 - uNode k r) * (uNode k (r + 1) - x 0) := by
    rw [hpol]; ring
  constructor
  · unfold parabolaOk
    have hnn : 0 ≤ (x 0 - uNode k r) * (uNode k (r + 1) - x 0) :=
      mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi)
    linarith
  · unfold parabolaCost
    rw [hdiff]
    have hstep : uNode k (r + 1) - uNode k r = 2 / ((k : ℝ) + 1) := uNode_step k r
    have hamgm : (x 0 - uNode k r) * (uNode k (r + 1) - x 0) ≤
        ((uNode k (r + 1) - uNode k r) / 2) ^ 2 := by
      nlinarith [sq_nonneg ((x 0 - uNode k r) - (uNode k (r + 1) - x 0))]
    have hsq : ((2 / ((k : ℝ) + 1)) / 2) ^ 2 = 1 / ((k : ℝ) + 1) ^ 2 := by
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk]
    rw [hstep, hsq] at hamgm
    exact hamgm

/-- Assembly of Part II of `Challenge.p7_o8_causal_lifting_collapse_and_multistage_gap`. -/
theorem part2_p7_parabolic_convergence :
    ∀ k : ℕ,
      (∀ (G : Dictionary 1 1) (eta : ℝ),
        eta ∈ levels G k (boxND 1) parabolaOk parabolaCost →
        1 / ((k : ℝ) + 1) ^ 2 ≤ eta) ∧
      (1 / ((k : ℝ) + 1) ^ 2 ∈ levels (parabolaUniformDict k) k (boxND 1) parabolaOk parabolaCost ∧
       sInf (levels (parabolaUniformDict k) k (boxND 1) parabolaOk parabolaCost) =
         1 / ((k : ℝ) + 1) ^ 2) := by
  intro k
  have hlb := parabola_universal_lower k
  have hmem := parabola_uniform_mem k
  have hsInf :
      sInf (levels (parabolaUniformDict k) k (boxND 1) parabolaOk parabolaCost) =
        1 / ((k : ℝ) + 1) ^ 2 :=
    le_antisymm
      (csInf_le ⟨1 / ((k : ℝ) + 1) ^ 2, hlb (parabolaUniformDict k)⟩ hmem)
      (le_csInf ⟨_, hmem⟩ (hlb (parabolaUniformDict k)))
  exact ⟨hlb, hmem, hsInf⟩

end Solution.ParabolicConvergence
