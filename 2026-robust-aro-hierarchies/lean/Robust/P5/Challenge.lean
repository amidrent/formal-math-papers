import AroProofs.BridgeP5CausalLocalAffine

/-!
# Track 1 Discovery 1 (P5): Tetrahedron Collapse & Multi-Shear Fiber-Simplicial Gluing

Immutable Challenge specification locking the sharp geometric dichotomy for three-stage
causal local affine feasibility (extending Dai & Ho 2026 and `BridgeP5CausalLocalAffine`):

1. **Part I (General Multi-Shear Fiber-Simplicial Gluing):** For arbitrary dimensions
   `d₁ d₂ m₁ m₂ k : ℕ` and arbitrary fiber index type `ι : Type`, if every fiber basepoint
   `(v₀, w₀ α)` admits its own vertex-dependent affine fiber shear `G α` and stage-2 basis
   `M₂ α` over a shared stage-1 simplicial chart `v₀ + M₁ s₁` on `cornerSimplex d₁ d₂`,
   then global causal feasibility guarantees a SINGLE shared non-anticipative affine
   stage-1 policy `(a₁, A₁)` gluing simultaneously with local affine stage-2 policies
   `(a₂ α, A₂₁ α, A₂₂ α)` on the entire sheared corner simplex around every `(v₀, w₀ α)`.
2. **Part II (Joint Simplex `Δ_{d₁+d₂}` Global Causal Fiber Gluing):** On the non-product
   joint standard simplex `cornerSimplex d₁ d₂`, global causal feasibility implies full
   `CausalFiberLocalAffineFeasible` across all `d₂ + 1` vertices of the full-dimensional
   fiber over `v₀ = 0` on radius `1` (covering the entire simplex simultaneously via
   distinct nonzero fiber shears).
3. **Part III (Sharp Tetrahedron Causal Collapse):** On the 3-simplex (tetrahedron)
   `p5Tetrahedron ⊂ ℝ² × ℝ¹`, which is affinely isomorphic to `Δ₃` (hence simple and
   2-stage globally ADR-exact) and whose stage-1 projection is affinely isomorphic to
   `Δ₂` with `0` a simple vertex and singleton fiber `{(0, 0)}`, there exists a globally
   causally feasible 3-stage fixed-recourse system `P` that is locally affine feasible
   at the two non-collapsed vertices `((1,1), 0)` and `((-1,1), 0)` on radius `1/2`,
   YET fails even single-vertex stage-1 affine feasibility at `(0, 0)` for EVERY `ε > 0`.
-/

noncomputable section

open AroProofs.BridgeO1ADRExactness AroProofs.BridgeP5CausalLocalAffine Set

namespace Challenge

/-- The 3-dimensional tetrahedron `T₃ ⊂ ℝ² × ℝ¹` defined by
`x - t + w ≤ 0`, `-x - t + w ≤ 0`, `0 ≤ w`, `t ≤ 1`. -/
def p5Tetrahedron : Set ((Fin 2 → ℝ) × (Fin 1 → ℝ)) :=
  {p | p.1 0 - p.1 1 + p.2 0 ≤ 0 ∧
       -p.1 0 - p.1 1 + p.2 0 ≤ 0 ∧
       0 ≤ p.2 0 ∧
       p.1 1 ≤ 1}

/-- The collapsed apex vertex `v₀ = ((0, 0), (0))` of `p5Tetrahedron`. -/
def p5TetraOrigin : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (0, 0)

/-- The positive base vertex `v₁ = ((1, 1), (0))` of `p5Tetrahedron`. -/
def p5TetraVertPos : (Fin 2 → ℝ) × (Fin 1 → ℝ) := (fun _ => 1, 0)

/-- The negative base vertex `v₂ = ((-1, 1), (0))` of `p5Tetrahedron`. -/
def p5TetraVertNeg : (Fin 2 → ℝ) × (Fin 1 → ℝ) :=
  (fun i => if i = 0 then -1 else 1, 0)

/-- Immutable target specification for Track 1 Discovery 1 (P5). -/
def p5_tetrahedron_collapse_and_fiber_gluing : Prop :=
  -- Part I: General parametric multi-shear fiber-simplicial gluing
  (∀ (d₁ d₂ m₁ m₂ k : ℕ) (ι : Type)
     (P : ThreeStageFixedRecourse d₁ d₂ m₁ m₂ k)
     (U : Set ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)))
     (v₀ : Fin d₁ → ℝ) (M₁ : (Fin d₁ → ℝ) ≃ₗ[ℝ] (Fin d₁ → ℝ))
     (w₀ : ι → (Fin d₂ → ℝ))
     (G : ι → ((Fin d₁ → ℝ) →ₗ[ℝ] (Fin d₂ → ℝ)))
     (M₂ : ι → ((Fin d₂ → ℝ) ≃ₗ[ℝ] (Fin d₂ → ℝ))),
     (∀ (α : ι) (s : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)),
       s ∈ cornerSimplex d₁ d₂ → (v₀ + M₁ s.1, w₀ α + G α s.1 + M₂ α s.2) ∈ U) →
     GlobalCausalFeasible P U →
     ∃ (a₁ : Fin m₁ → ℝ) (A₁ : (Fin d₁ → ℝ) →ₗ[ℝ] (Fin m₁ → ℝ)),
       ∀ α : ι,
         ∃ (a₂ : Fin m₂ → ℝ) (A₂₁ : (Fin d₁ → ℝ) →ₗ[ℝ] (Fin m₂ → ℝ))
           (A₂₂ : (Fin d₂ → ℝ) →ₗ[ℝ] (Fin m₂ → ℝ)),
           ∀ s ∈ cornerSimplex d₁ d₂,
             let ξ₁ := v₀ + M₁ s.1
             let ξ₂ := w₀ α + G α s.1 + M₂ α s.2
             FeasibleAt P ξ₁ ξ₂ (a₁ + A₁ ξ₁) (a₂ + A₂₁ ξ₁ + A₂₂ ξ₂)) ∧
  -- Part II: Joint standard simplex Δ_{d₁+d₂} global fiber gluing across all d₂ + 1 fiber vertices
  (∀ (d₁ d₂ m₁ m₂ k : ℕ) (P : ThreeStageFixedRecourse d₁ d₂ m₁ m₂ k),
     GlobalCausalFeasible P (cornerSimplex d₁ d₂) →
     CausalFiberLocalAffineFeasible P (cornerSimplex d₁ d₂)
       {p | p.1 = 0 ∧ ∃ β : Option (Fin d₂), p.2 = simplexVertex d₂ β} 1) ∧
  -- Part III: Sharp simplex-to-simplex single-vertex causal collapse on p5Tetrahedron
  ((∃ e₃ : (Fin 3 → ℝ) ≃ₗ[ℝ] ((Fin 2 → ℝ) × (Fin 1 → ℝ)),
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
        ¬ VertexCausalLocalAffineFeasible P p5Tetrahedron p5TetraOrigin ε))

end Challenge
