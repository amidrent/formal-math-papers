import Robust.P5.Challenge

/-!
# Part III: Sharp Simplex-to-Simplex Single-Vertex Causal Collapse on `p5Tetrahedron`

Proves that even when:
  - the joint 3-stage support `p5Tetrahedron ⊂ ℝ² × ℝ¹` is affinely isomorphic to `Δ₃`
    (hence simple and globally 2-stage ADR-exact),
  - its stage-1 projection is affinely isomorphic to `Δ₂` with `0` a simple vertex,
  - the fiber over `0` is a unique singleton `{(0, 0)}`,
  - and the 3-stage system is globally causally feasible and locally affine feasible
    around the two non-collapsed base vertices `v₁ = ((1,1), 0)` and `v₂ = ((-1,1), 0)`,
fiber-dimension collapse (`1 → 0`) creates a stage-1 barycentric syzygy along the three
outgoing edges of the tetrahedron at `(0, 0)`, destroying even single-vertex stage-1
affine feasibility for EVERY radius `ε > 0`.
-/

noncomputable section

open AroProofs.BridgeO1ADRExactness AroProofs.BridgeP5CausalLocalAffine Challenge Set

namespace Solution.TetrahedronCollapse

/-- Explicit linear equivalence mapping `Δ₃` bijectively onto `p5Tetrahedron`. -/
def tetraEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] ((Fin 2 → ℝ) × (Fin 1 → ℝ)) where
  toFun s := (fun i => if i = 0 then s 0 - s 1 else s 0 + s 1 + s 2, fun _ => s 2)
  invFun p j :=
    match j with
    | 0 => (p.1 1 - p.2 0 + p.1 0) / 2
    | 1 => (p.1 1 - p.2 0 - p.1 0) / 2
    | 2 => p.2 0
  map_add' u v := by
    apply Prod.ext
    · funext i; fin_cases i <;> simp <;> ring
    · funext j; fin_cases j; simp
  map_smul' r u := by
    apply Prod.ext
    · funext i; fin_cases i <;> simp <;> ring
    · funext j; fin_cases j; simp
  left_inv s := by
    funext j; fin_cases j <;> simp
  right_inv p := by
    apply Prod.ext
    · funext i; fin_cases i <;> simp <;> ring
    · funext j; fin_cases j; simp

/-- `p5Tetrahedron` is the exact linear image of the standard 3-simplex `stdSimplex 3`. -/
theorem tetrahedron_is_3simplex :
    ∃ e₃ : (Fin 3 → ℝ) ≃ₗ[ℝ] ((Fin 2 → ℝ) × (Fin 1 → ℝ)),
      e₃ '' stdSimplex 3 = p5Tetrahedron := by
  refine ⟨tetraEquiv, ?_⟩
  ext p
  constructor
  · rintro ⟨s, ⟨hs_nn, hs_sum⟩, rfl⟩
    have h0 : 0 ≤ s 0 := hs_nn 0
    have h1 : 0 ≤ s 1 := hs_nn 1
    have h2 : 0 ≤ s 2 := hs_nn 2
    have htot : s 0 + s 1 + s 2 ≤ 1 := by
      simpa [Fin.sum_univ_three] using hs_sum
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [tetraEquiv] <;> linarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨tetraEquiv.symm p, ⟨fun j => ?_, ?_⟩, tetraEquiv.apply_symm_apply p⟩
    · fin_cases j <;> simp [tetraEquiv] <;> linarith
    · simp only [Fin.sum_univ_three, tetraEquiv, LinearEquiv.coe_symm_mk]
      linarith

/-- Explicit linear equivalence mapping `Δ₂` bijectively onto `Prod.fst '' p5Tetrahedron`. -/
def projEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun u i := if i = 0 then u 0 - u 1 else u 0 + u 1
  invFun q j := if j = 0 then (q 1 + q 0) / 2 else (q 1 - q 0) / 2
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' r u := by funext i; fin_cases i <;> simp <;> ring
  left_inv u := by
    funext j; fin_cases j <;> simp
  right_inv q := by funext i; fin_cases i <;> simp <;> ring

/-- The stage-1 projection of `p5Tetrahedron` is the exact linear image of `stdSimplex 2`
sending `0` to `0` (so `0` is a simple vertex of `π₁(T₃)`). -/
theorem tetrahedron_proj_is_2simplex :
    ∃ e₂ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
      e₂ '' stdSimplex 2 = Prod.fst '' p5Tetrahedron ∧ e₂ 0 = 0 := by
  refine ⟨projEquiv, ?_, map_zero projEquiv⟩
  ext q
  constructor
  · rintro ⟨u, ⟨hu_nn, hu_sum⟩, rfl⟩
    have h0 : 0 ≤ u 0 := hu_nn 0
    have h1 : 0 ≤ u 1 := hu_nn 1
    have htot : u 0 + u 1 ≤ 1 := by simpa [Fin.sum_univ_two] using hu_sum
    refine ⟨(projEquiv u, 0), ⟨?_, ?_, ?_, ?_⟩, rfl⟩ <;> simp [projEquiv] <;> linarith
  · rintro ⟨⟨q', w⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨projEquiv.symm q', ⟨fun j => ?_, ?_⟩, projEquiv.apply_symm_apply q'⟩
    · fin_cases j <;> simp [projEquiv] <;> linarith
    · simp only [Fin.sum_univ_two, projEquiv, LinearEquiv.coe_symm_mk, ↓reduceIte,
        Fin.one_eq_zero_iff, Nat.succ_ne_self]
      linarith

/-- The fiber of `p5Tetrahedron` over stage-1 vertex `0` is the unique singleton `{p5TetraOrigin}`. -/
theorem tetrahedron_singleton_fiber :
    ∀ p ∈ p5Tetrahedron, p.1 = 0 → p = p5TetraOrigin := by
  rintro ⟨q, w⟩ ⟨h1, h2, h3, _⟩ hq
  dsimp only at h1 h2 h3 hq
  subst hq
  unfold p5TetraOrigin
  refine Prod.ext rfl ?_
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  simp only [Pi.zero_apply] at h1 h2 h3 ⊢
  linarith

/-- Minimal 3-stage fixed-recourse system on `p5Tetrahedron` (`d₁=2, d₂=1, m₁=1, m₂=1, k=3`):
  (0) -y₁ ≤ -x       (i.e. x ≤ y₁)
  (1) -y₁ ≤  x       (i.e. -x ≤ y₁)
  (2)  y₁ ≤  t - w   (coupled to stage-2 uncertainty `w`). -/
abbrev tetraCollapseProblem : ThreeStageFixedRecourse 2 1 1 1 3 where
  B₁ :=
    { toFun := fun y₁ i =>
        match i with
        | 0 => -y₁ 0
        | 1 => -y₁ 0
        | 2 => y₁ 0
      map_add' := fun u v => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r u => by funext i; fin_cases i <;> simp }
  B₂ := 0
  h₀ := 0
  H₁ :=
    { toFun := fun ξ₁ i =>
        match i with
        | 0 => -ξ₁ 0
        | 1 => ξ₁ 0
        | 2 => ξ₁ 1
      map_add' := fun u v => by funext i; fin_cases i <;> (simp; try ring)
      map_smul' := fun r u => by funext i; fin_cases i <;> simp }
  H₂ :=
    { toFun := fun ξ₂ i =>
        match i with
        | 0 => 0
        | 1 => 0
        | 2 => -ξ₂ 0
      map_add' := fun u v => by funext i; fin_cases i <;> (simp; try ring)
      map_smul' := fun r u => by funext i; fin_cases i <;> simp }

/-- Coordinate characterization of pointwise feasibility for `tetraCollapseProblem`. -/
lemma tetra_feasible_iff (ξ₁ : Fin 2 → ℝ) (ξ₂ y₁ y₂ : Fin 1 → ℝ) :
    FeasibleAt tetraCollapseProblem ξ₁ ξ₂ y₁ y₂ ↔
      ξ₁ 0 ≤ y₁ 0 ∧ -ξ₁ 0 ≤ y₁ 0 ∧ y₁ 0 ≤ ξ₁ 1 - ξ₂ 0 := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
      Pi.zero_apply, add_zero, zero_add] at h0 h1 h2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2⟩ i
    fin_cases i <;>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        Pi.zero_apply, add_zero, zero_add] <;>
      linarith

/-- Global causal feasibility of `tetraCollapseProblem` on `p5Tetrahedron` via `y₁*(x,t) = |x|`. -/
lemma tetra_global_causal_feasible :
    GlobalCausalFeasible tetraCollapseProblem p5Tetrahedron := by
  refine ⟨fun ξ₁ _ => |ξ₁ 0|, fun _ _ => 0, ?_⟩
  rintro ⟨ξ₁, ξ₂⟩ ⟨h1, h2, _, _⟩
  rw [tetra_feasible_iff]
  refine ⟨le_abs_self _, neg_le_abs _, ?_⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Individual-vertex causal local affine feasibility holds at `p5TetraVertPos = ((1,1), 0)`
on radius `1/2` via the linear rule `y₁(x, t) = x`. -/
lemma tetra_local_affine_pos :
    VertexCausalLocalAffineFeasible tetraCollapseProblem p5Tetrahedron p5TetraVertPos (1 / 2) := by
  let A₁ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun ξ₁ _ => ξ₁ 0
      map_add' := fun u v => by funext _; simp
      map_smul' := fun r u => by funext _; simp }
  refine ⟨0, A₁, 0, 0, 0, ?_⟩
  rintro ⟨ξ₁, ξ₂⟩ ⟨⟨h1, _, _, _⟩, ⟨hb1, _⟩⟩
  rw [tetra_feasible_iff]
  have hx := (abs_le.mp (hb1 0)).1
  simp only [p5TetraVertPos] at hx
  simp only [A₁, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.zero_apply, zero_add]
  exact ⟨le_rfl, by linarith, by linarith⟩

/-- Individual-vertex causal local affine feasibility holds at `p5TetraVertNeg = ((-1,1), 0)`
on radius `1/2` via the linear rule `y₁(x, t) = -x`. -/
lemma tetra_local_affine_neg :
    VertexCausalLocalAffineFeasible tetraCollapseProblem p5Tetrahedron p5TetraVertNeg (1 / 2) := by
  let A₁ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun ξ₁ _ => -ξ₁ 0
      map_add' := fun u v => by funext _; simp; ring
      map_smul' := fun r u => by funext _; simp }
  refine ⟨0, A₁, 0, 0, 0, ?_⟩
  rintro ⟨ξ₁, ξ₂⟩ ⟨⟨_, h2, _, _⟩, ⟨hb1, _⟩⟩
  rw [tetra_feasible_iff]
  have hx := (abs_le.mp (hb1 0)).2
  simp only [p5TetraVertNeg, ↓reduceIte] at hx
  simp only [A₁, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, Pi.zero_apply, zero_add]
  exact ⟨by linarith, le_rfl, by linarith⟩

/-- Stage-1 barycentric syzygy on the three edges leaving `p5TetraOrigin = ((0, 0), 0)`
rules out ANY affine stage-1 rule on `p5Tetrahedron ∩ linfBall p5TetraOrigin ε` for every `ε > 0`. -/
lemma tetra_no_stage1_affine_at_origin (ε : ℝ) (hε : 0 < ε) :
    ¬ CausalFiberStage1AffineFeasible tetraCollapseProblem p5Tetrahedron {p5TetraOrigin} ε := by
  rintro ⟨a₁, A₁, haff⟩
  let δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_le_eps : δ ≤ ε := min_le_left ε 1
  have hδ_le_one : δ ≤ 1 := min_le_right ε 1
  -- Construct the four local test points inside p5Tetrahedron ∩ linfBall (0,0) ε:
  -- q0 = ((0,0), 0), qP = ((δ, δ), 0), qN = ((-δ, δ), 0), qW = ((0, δ), δ).
  let pP : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (fun _ => δ, 0)
  let pN : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (fun i => if i = 0 then -δ else δ, 0)
  let pW : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (fun i => if i = 0 then 0 else δ, fun _ => δ)
  have hmem0 : p5TetraOrigin ∈ p5Tetrahedron ∩ linfBall p5TetraOrigin ε := by
    refine ⟨⟨by simp [p5TetraOrigin], by simp [p5TetraOrigin], by simp [p5TetraOrigin],
             by simp [p5TetraOrigin]⟩,
            ⟨fun i => by simp [p5TetraOrigin, hε.le], fun j => by simp [p5TetraOrigin, hε.le]⟩⟩
  have hmemP : pP ∈ p5Tetrahedron ∩ linfBall p5TetraOrigin ε := by
    refine ⟨⟨by simp [pP], by simp [pP]; linarith, by simp [pP], by simp [pP, hδ_le_one]⟩,
            ⟨fun i => by simp [pP, p5TetraOrigin, abs_of_pos hδ_pos, hδ_le_eps],
             fun j => by simp [pP, p5TetraOrigin, hε.le]⟩⟩
  have hmemN : pN ∈ p5Tetrahedron ∩ linfBall p5TetraOrigin ε := by
    refine ⟨⟨by simp [pN]; linarith, by simp [pN], by simp [pN], by simp [pN, hδ_le_one]⟩,
            ⟨fun i => by
              fin_cases i <;> simp [pN, p5TetraOrigin, abs_of_pos hδ_pos, hδ_le_eps],
             fun j => by simp [pN, p5TetraOrigin, hε.le]⟩⟩
  have hmemW : pW ∈ p5Tetrahedron ∩ linfBall p5TetraOrigin ε := by
    refine ⟨⟨by simp [pW], by simp [pW], by simp [pW, hδ_pos.le], by simp [pW, hδ_le_one]⟩,
            ⟨fun i => by
              fin_cases i <;> simp [pW, p5TetraOrigin, abs_of_pos hδ_pos, hδ_le_eps, hε.le],
             fun j => by simp [pW, p5TetraOrigin, abs_of_pos hδ_pos, hδ_le_eps]⟩⟩
  -- Extract linear coordinates of y₁(ξ₁) = c0 + b0 * ξ₁ 0 + b1 * ξ₁ 1.
  let c0 : ℝ := a₁ 0
  let b0 : ℝ := A₁ (Pi.single 0 (1 : ℝ)) 0
  let b1 : ℝ := A₁ (Pi.single 1 (1 : ℝ)) 0
  have heval : ∀ ξ₁ : Fin 2 → ℝ, (a₁ + A₁ ξ₁) 0 = c0 + b0 * ξ₁ 0 + b1 * ξ₁ 1 := by
    intro ξ₁
    have hdec : ξ₁ = ξ₁ 0 • Pi.single 0 (1 : ℝ) + ξ₁ 1 • Pi.single 1 (1 : ℝ) := by
      funext i; fin_cases i <;> simp
    have hA : A₁ ξ₁ 0 = b0 * ξ₁ 0 + b1 * ξ₁ 1 := by
      conv_lhs => rw [hdec, map_add, map_smul, map_smul]
      simp [b0, b1, mul_comm]
    simp only [Pi.add_apply, c0, hA]; ring
  obtain ⟨_, hf0⟩ := haff p5TetraOrigin (Set.mem_singleton _) p5TetraOrigin hmem0
  obtain ⟨_, hfP⟩ := haff p5TetraOrigin (Set.mem_singleton _) pP hmemP
  obtain ⟨_, hfN⟩ := haff p5TetraOrigin (Set.mem_singleton _) pN hmemN
  obtain ⟨_, hfW⟩ := haff p5TetraOrigin (Set.mem_singleton _) pW hmemW
  rw [tetra_feasible_iff, heval] at hf0 hfP hfN hfW
  simp only [p5TetraOrigin, pP, pN, pW, Pi.zero_apply, ↓reduceIte,
    Fin.one_eq_zero_iff, Nat.succ_ne_self, mul_zero, add_zero, sub_zero, sub_self] at hf0 hfP hfN hfW
  -- At (0,0): c0 = 0; at (±δ, δ): c0 ± b0*δ + b1*δ = δ => b1*δ = δ; at (0, δ, δ): c0 + b1*δ ≤ 0!
  linarith

/-- Full Part III theorem combining the 3-simplex isomorphism, 2-simplex projection,
singleton fiber, and collapse of single-vertex causal local affine feasibility. -/
theorem tetrahedron_collapse_part :
    (∃ e₃ : (Fin 3 → ℝ) ≃ₗ[ℝ] ((Fin 2 → ℝ) × (Fin 1 → ℝ)),
        e₃ '' stdSimplex 3 = p5Tetrahedron) ∧
    (∃ e₂ : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ),
        e₂ '' stdSimplex 2 = Prod.fst '' p5Tetrahedron ∧ e₂ 0 = 0) ∧
    (∀ p ∈ p5Tetrahedron, p.1 = 0 → p = p5TetraOrigin) ∧
    (∃ P : ThreeStageFixedRecourse 2 1 1 1 3,
        GlobalCausalFeasible P p5Tetrahedron ∧
        VertexCausalLocalAffineFeasible P p5Tetrahedron p5TetraVertPos (1 / 2) ∧
        VertexCausalLocalAffineFeasible P p5Tetrahedron p5TetraVertNeg (1 / 2) ∧
        ∀ ε : ℝ, 0 < ε →
          ¬ CausalFiberStage1AffineFeasible P p5Tetrahedron {p5TetraOrigin} ε ∧
          ¬ VertexCausalLocalAffineFeasible P p5Tetrahedron p5TetraOrigin ε) := by
  refine ⟨tetrahedron_is_3simplex, tetrahedron_proj_is_2simplex, tetrahedron_singleton_fiber,
    ⟨tetraCollapseProblem, tetra_global_causal_feasible,
     tetra_local_affine_pos, tetra_local_affine_neg, fun ε hε => ?_⟩⟩
  have hno := tetra_no_stage1_affine_at_origin ε hε
  refine ⟨hno, fun hv => hno ?_⟩
  rcases hv with ⟨a₁, A₁, a₂, A₂₁, A₂₂, hpatch⟩
  refine ⟨a₁, A₁, fun v hv p hp => ?_⟩
  rw [Set.mem_singleton_iff] at hv
  subst hv
  exact ⟨a₂ + A₂₁ p.1 + A₂₂ p.2, hpatch p hp⟩

end Solution.TetrahedronCollapse
