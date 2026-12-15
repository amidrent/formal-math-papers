import Robust.P5.Challenge

/-!
# Part I: General Parametric Multi-Shear Fiber-Simplicial Gluing

Extends `BridgeP5CausalLocalAffine.causal_local_affine_feasible_of_product_or_simplex_projection`
to arbitrary non-product polytope families whose fiber vertices carry **distinct,
vertex-dependent** affine fiber shears `G α : ℝ^{d₁} →ₗ[ℝ] ℝ^{d₂}`, requiring chart
containment only on `cornerSimplex d₁ d₂` rather than the full product `Δ_{d₁} × Δ_{d₂}`.
-/

noncomputable section

open scoped BigOperators
open AroProofs.BridgeO1ADRExactness AroProofs.BridgeP5CausalLocalAffine

namespace Solution.MultiShearGluing

/-- Linear interpolation map from simplex coordinates `s : Fin d → ℝ` to `Fin m → ℝ`
determined by base value `y₀` and corner increments `yj j - y₀`. -/
def interpLin {d m : ℕ} (y₀ : Fin m → ℝ) (yj : Fin d → (Fin m → ℝ)) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun s := ∑ j : Fin d, s j • (yj j - y₀)
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul]

/-- Standard basis expansion of any vector `s : Fin d → ℝ`. -/
lemma vec_basis_decomp {d : ℕ} (s : Fin d → ℝ) :
    s = ∑ j : Fin d, s j • Pi.single j (1 : ℝ) := by
  funext i
  simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

/-- The origin `(0, 0)` belongs to `cornerSimplex d₁ d₂`. -/
lemma zero_mem_cornerSimplex (d₁ d₂ : ℕ) :
    ((0 : Fin d₁ → ℝ), (0 : Fin d₂ → ℝ)) ∈ cornerSimplex d₁ d₂ := by
  refine ⟨fun _ => le_rfl, fun _ => le_rfl, ?_⟩
  simp

/-- Every stage-1 standard basis corner `(e_i, 0)` belongs to `cornerSimplex d₁ d₂`. -/
lemma single_fst_mem_cornerSimplex (d₁ d₂ : ℕ) (i : Fin d₁) :
    (Pi.single i (1 : ℝ), (0 : Fin d₂ → ℝ)) ∈ cornerSimplex d₁ d₂ := by
  refine ⟨fun l => ?_, fun _ => le_rfl, ?_⟩
  · by_cases h : l = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_apply]

/-- Every stage-2 standard basis corner `(0, e_j)` belongs to `cornerSimplex d₁ d₂`. -/
lemma single_snd_mem_cornerSimplex (d₁ d₂ : ℕ) (j : Fin d₂) :
    ((0 : Fin d₁ → ℝ), Pi.single j (1 : ℝ)) ∈ cornerSimplex d₁ d₂ := by
  refine ⟨fun _ => le_rfl, fun l => ?_, ?_⟩
  · by_cases h : l = j
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_apply]

/-- **Multi-Shear Fiber-Simplicial Gluing Theorem:**
One single shared non-anticipative affine stage-1 policy `(a₁, A₁)` simultaneously glues
with local affine stage-2 policies `(a₂ α, A₂₁ α, A₂₂ α)` across arbitrarily many fiber
vertices `(v₀, w₀ α)` with independent vertex-dependent fiber shears `G α`. -/
theorem multi_shear_fiber_simplicial_gluing
    (d₁ d₂ m₁ m₂ k : ℕ) (ι : Type)
    (P : ThreeStageFixedRecourse d₁ d₂ m₁ m₂ k)
    (U : Set ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)))
    (v₀ : Fin d₁ → ℝ) (M₁ : (Fin d₁ → ℝ) ≃ₗ[ℝ] (Fin d₁ → ℝ))
    (w₀ : ι → (Fin d₂ → ℝ))
    (G : ι → ((Fin d₁ → ℝ) →ₗ[ℝ] (Fin d₂ → ℝ)))
    (M₂ : ι → ((Fin d₂ → ℝ) ≃ₗ[ℝ] (Fin d₂ → ℝ)))
    (hchart : ∀ (α : ι) (s : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)),
      s ∈ cornerSimplex d₁ d₂ → (v₀ + M₁ s.1, w₀ α + G α s.1 + M₂ α s.2) ∈ U)
    (hfeas : GlobalCausalFeasible P U) :
    ∃ (a₁ : Fin m₁ → ℝ) (A₁ : (Fin d₁ → ℝ) →ₗ[ℝ] (Fin m₁ → ℝ)),
      ∀ α : ι,
        ∃ (a₂ : Fin m₂ → ℝ) (A₂₁ : (Fin d₁ → ℝ) →ₗ[ℝ] (Fin m₂ → ℝ))
          (A₂₂ : (Fin d₂ → ℝ) →ₗ[ℝ] (Fin m₂ → ℝ)),
          ∀ s ∈ cornerSimplex d₁ d₂,
            let ξ₁ := v₀ + M₁ s.1
            let ξ₂ := w₀ α + G α s.1 + M₂ α s.2
            FeasibleAt P ξ₁ ξ₂ (a₁ + A₁ ξ₁) (a₂ + A₂₁ ξ₁ + A₂₂ ξ₂) := by
  rcases hfeas with ⟨y₁, y₂, hglobal⟩
  -- Shared stage-1 affine policy depends ONLY on the stage-1 corners {v₀, v₀ + M₁ e_i}.
  let L₁ : (Fin d₁ → ℝ) →ₗ[ℝ] (Fin m₁ → ℝ) :=
    interpLin (y₁ v₀) (fun i => y₁ (v₀ + M₁ (Pi.single i (1 : ℝ))))
  let A₁ : (Fin d₁ → ℝ) →ₗ[ℝ] (Fin m₁ → ℝ) := L₁.comp M₁.symm.toLinearMap
  let a₁ : Fin m₁ → ℝ := y₁ v₀ - A₁ v₀
  refine ⟨a₁, A₁, fun α => ?_⟩
  -- Local stage-2 affine policy around (v₀, w₀ α) pulled back through the vertex-dependent shear G α.
  let y2_00 : Fin m₂ → ℝ := y₂ v₀ (w₀ α)
  let L₂₁ : (Fin d₁ → ℝ) →ₗ[ℝ] (Fin m₂ → ℝ) :=
    interpLin y2_00 (fun i => y₂ (v₀ + M₁ (Pi.single i (1 : ℝ)))
      (w₀ α + G α (Pi.single i (1 : ℝ))))
  let L₂₂ : (Fin d₂ → ℝ) →ₗ[ℝ] (Fin m₂ → ℝ) :=
    interpLin y2_00 (fun j => y₂ v₀ (w₀ α + M₂ α (Pi.single j (1 : ℝ))))
  let B₂₁ : (Fin d₁ → ℝ) →ₗ[ℝ] (Fin m₂ → ℝ) := L₂₁.comp M₁.symm.toLinearMap
  let A₂₂ : (Fin d₂ → ℝ) →ₗ[ℝ] (Fin m₂ → ℝ) := L₂₂.comp (M₂ α).symm.toLinearMap
  let A₂₁ : (Fin d₁ → ℝ) →ₗ[ℝ] (Fin m₂ → ℝ) :=
    B₂₁ - (A₂₂.comp (G α)).comp M₁.symm.toLinearMap
  let a₂ : Fin m₂ → ℝ := y2_00 - A₂₁ v₀ - A₂₂ (w₀ α)
  refine ⟨a₂, A₂₁, A₂₂, fun s hs => ?_⟩
  rcases hs with ⟨hs1_nn, hs2_nn, hsum_le⟩
  let ξ₁ : Fin d₁ → ℝ := v₀ + M₁ s.1
  let ξ₂ : Fin d₂ → ℝ := w₀ α + G α s.1 + M₂ α s.2
  let ω₀ : ℝ := 1 - (∑ i : Fin d₁, s.1 i) - (∑ j : Fin d₂, s.2 j)
  have hω₀_nn : 0 ≤ ω₀ := by dsimp [ω₀]; linarith
  have hω_sum : ω₀ + (∑ i : Fin d₁, s.1 i) + (∑ j : Fin d₂, s.2 j) = 1 := by
    dsimp [ω₀]; ring
  -- Evaluate affine policies directly in corner-simplex coordinates (s.1, s.2).
  have hA₁_eval : a₁ + A₁ ξ₁ = y₁ v₀ + L₁ s.1 := by
    have hinv : M₁.symm (ξ₁ - v₀) = s.1 := by simp [ξ₁]
    have hmap : A₁ ξ₁ - A₁ v₀ = L₁ s.1 := by
      change L₁ (M₁.symm ξ₁) - L₁ (M₁.symm v₀) = L₁ s.1
      rw [← map_sub, ← map_sub, hinv]
    funext r
    have hpt := congrFun hmap r
    simp only [a₁, Pi.add_apply, Pi.sub_apply] at hpt ⊢
    linarith
  have hA₂_eval : a₂ + A₂₁ ξ₁ + A₂₂ ξ₂ = y2_00 + L₂₁ s.1 + L₂₂ s.2 := by
    have hinv1 : M₁.symm (ξ₁ - v₀) = s.1 := by simp [ξ₁]
    have hinv2 : (M₂ α).symm (ξ₂ - w₀ α - G α s.1) = s.2 := by
      have : ξ₂ - w₀ α - G α s.1 = M₂ α s.2 := by dsimp [ξ₂]; abel
      rw [this]; simp
    have hmap1 : A₂₁ ξ₁ - A₂₁ v₀ = L₂₁ s.1 - A₂₂ (G α s.1) := by
      change (L₂₁ (M₁.symm ξ₁) - A₂₂ (G α (M₁.symm ξ₁))) -
             (L₂₁ (M₁.symm v₀) - A₂₂ (G α (M₁.symm v₀))) = L₂₁ s.1 - A₂₂ (G α s.1)
      have hL : L₂₁ (M₁.symm ξ₁) - L₂₁ (M₁.symm v₀) = L₂₁ s.1 := by
        rw [← map_sub, ← map_sub, hinv1]
      have hG : A₂₂ (G α (M₁.symm ξ₁)) - A₂₂ (G α (M₁.symm v₀)) = A₂₂ (G α s.1) := by
        rw [← map_sub, ← map_sub, ← map_sub, hinv1]
      funext r
      have h1 := congrFun hL r
      have h2 := congrFun hG r
      simp only [Pi.sub_apply] at h1 h2 ⊢
      linarith
    have hmap2 : A₂₂ ξ₂ - A₂₂ (w₀ α) - A₂₂ (G α s.1) = L₂₂ s.2 := by
      change L₂₂ ((M₂ α).symm ξ₂) - L₂₂ ((M₂ α).symm (w₀ α)) - L₂₂ ((M₂ α).symm (G α s.1)) = L₂₂ s.2
      rw [← map_sub, ← map_sub, ← map_sub, ← map_sub, hinv2]
    funext r
    have h1 := congrFun hmap1 r
    have h2 := congrFun hmap2 r
    simp only [a₂, Pi.add_apply, Pi.sub_apply] at h1 h2 ⊢
    linarith
  -- Barycentric convex-combination identities over the 1 + d₁ + d₂ sheared corner vertices.
  have hξ₁_conv : ξ₁ =
      ω₀ • v₀ + (∑ i : Fin d₁, s.1 i • (v₀ + M₁ (Pi.single i (1 : ℝ)))) +
        (∑ j : Fin d₂, s.2 j • v₀) := by
    have hM1 : M₁ s.1 = ∑ i : Fin d₁, s.1 i • M₁ (Pi.single i (1 : ℝ)) := by
      conv_lhs => rw [vec_basis_decomp s.1]
      rw [map_sum]; simp_rw [map_smul]
    funext r
    have hM1r := congrFun hM1 r
    simp only [ξ₁, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hM1r ⊢
    rw [hM1r]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hωr : (ω₀ + ∑ i : Fin d₁, s.1 i + ∑ j : Fin d₂, s.2 j) * v₀ r = v₀ r := by
      rw [hω_sum, one_mul]
    linarith
  have hξ₂_conv : ξ₂ =
      ω₀ • (w₀ α) +
        (∑ i : Fin d₁, s.1 i • (w₀ α + G α (Pi.single i (1 : ℝ)))) +
        (∑ j : Fin d₂, s.2 j • (w₀ α + M₂ α (Pi.single j (1 : ℝ)))) := by
    have hG1 : G α s.1 = ∑ i : Fin d₁, s.1 i • G α (Pi.single i (1 : ℝ)) := by
      conv_lhs => rw [vec_basis_decomp s.1]
      rw [map_sum]; simp_rw [map_smul]
    have hM2 : M₂ α s.2 = ∑ j : Fin d₂, s.2 j • M₂ α (Pi.single j (1 : ℝ)) := by
      conv_lhs => rw [vec_basis_decomp s.2]
      rw [map_sum]; simp_rw [map_smul]
    funext r
    have hG1r := congrFun hG1 r
    have hM2r := congrFun hM2 r
    simp only [ξ₂, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hG1r hM2r ⊢
    rw [hG1r, hM2r]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hωr : (ω₀ + ∑ i : Fin d₁, s.1 i + ∑ j : Fin d₂, s.2 j) * w₀ α r = w₀ α r := by
      rw [hω_sum, one_mul]
    linarith
  have hy₁_conv : a₁ + A₁ ξ₁ =
      ω₀ • y₁ v₀ + (∑ i : Fin d₁, s.1 i • y₁ (v₀ + M₁ (Pi.single i (1 : ℝ)))) +
        (∑ j : Fin d₂, s.2 j • y₁ v₀) := by
    rw [hA₁_eval]
    funext r
    simp only [L₁, interpLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hωr : (ω₀ + ∑ i : Fin d₁, s.1 i + ∑ j : Fin d₂, s.2 j) * y₁ v₀ r = y₁ v₀ r := by
      rw [hω_sum, one_mul]
    linarith
  have hy₂_conv : a₂ + A₂₁ ξ₁ + A₂₂ ξ₂ =
      ω₀ • y2_00 +
        (∑ i : Fin d₁, s.1 i • y₂ (v₀ + M₁ (Pi.single i (1 : ℝ)))
          (w₀ α + G α (Pi.single i (1 : ℝ)))) +
        (∑ j : Fin d₂, s.2 j • y₂ v₀ (w₀ α + M₂ α (Pi.single j (1 : ℝ)))) := by
    rw [hA₂_eval]
    funext r
    simp only [L₂₁, L₂₂, interpLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hωr : (ω₀ + ∑ i : Fin d₁, s.1 i + ∑ j : Fin d₂, s.2 j) * y2_00 r = y2_00 r := by
      rw [hω_sum, one_mul]
    linarith
  -- Fetch global causal feasibility at the 1 + d₁ + d₂ sheared corner vertices in U.
  have hf_00 : FeasibleAt P v₀ (w₀ α) (y₁ v₀) y2_00 := by
    have hmem := hchart α (0, 0) (zero_mem_cornerSimplex d₁ d₂)
    simpa [map_zero, add_zero, y2_00] using
      hglobal (v₀, w₀ α) (by simpa [map_zero, add_zero] using hmem)
  have hf_1 : ∀ i : Fin d₁,
      FeasibleAt P (v₀ + M₁ (Pi.single i (1 : ℝ))) (w₀ α + G α (Pi.single i (1 : ℝ)))
        (y₁ (v₀ + M₁ (Pi.single i (1 : ℝ))))
        (y₂ (v₀ + M₁ (Pi.single i (1 : ℝ))) (w₀ α + G α (Pi.single i (1 : ℝ)))) := by
    intro i
    have hmem := hchart α (Pi.single i (1 : ℝ), 0) (single_fst_mem_cornerSimplex d₁ d₂ i)
    simpa [map_zero, add_zero] using
      hglobal (v₀ + M₁ (Pi.single i (1 : ℝ)), w₀ α + G α (Pi.single i (1 : ℝ)))
        (by simpa [map_zero, add_zero] using hmem)
  have hf_2 : ∀ j : Fin d₂,
      FeasibleAt P v₀ (w₀ α + M₂ α (Pi.single j (1 : ℝ)))
        (y₁ v₀) (y₂ v₀ (w₀ α + M₂ α (Pi.single j (1 : ℝ)))) := by
    intro j
    have hmem := hchart α (0, Pi.single j (1 : ℝ)) (single_snd_mem_cornerSimplex d₁ d₂ j)
    simpa [map_zero, add_zero] using
      hglobal (v₀, w₀ α + M₂ α (Pi.single j (1 : ℝ)))
        (by simpa [map_zero, add_zero] using hmem)
  -- Combine vertex feasibility row-by-row with nonnegative weights (ω₀, s.1, s.2).
  dsimp only
  intro row
  have hB₁ : P.B₁ (a₁ + A₁ ξ₁) row =
      ω₀ * P.B₁ (y₁ v₀) row +
        (∑ i : Fin d₁, s.1 i * P.B₁ (y₁ (v₀ + M₁ (Pi.single i (1 : ℝ)))) row) +
        (∑ j : Fin d₂, s.2 j * P.B₁ (y₁ v₀) row) := by
    rw [hy₁_conv]
    simp [map_add, map_smul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hB₂ : P.B₂ (a₂ + A₂₁ ξ₁ + A₂₂ ξ₂) row =
      ω₀ * P.B₂ y2_00 row +
        (∑ i : Fin d₁, s.1 i * P.B₂ (y₂ (v₀ + M₁ (Pi.single i (1 : ℝ)))
          (w₀ α + G α (Pi.single i (1 : ℝ)))) row) +
        (∑ j : Fin d₂, s.2 j * P.B₂ (y₂ v₀ (w₀ α + M₂ α (Pi.single j (1 : ℝ)))) row) := by
    rw [hy₂_conv]
    simp [map_add, map_smul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hH₁ : P.H₁ ξ₁ row =
      ω₀ * P.H₁ v₀ row +
        (∑ i : Fin d₁, s.1 i * P.H₁ (v₀ + M₁ (Pi.single i (1 : ℝ))) row) +
        (∑ j : Fin d₂, s.2 j * P.H₁ v₀ row) := by
    conv_lhs => rw [hξ₁_conv]
    simp [map_add, map_smul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add]
  have hH₂ : P.H₂ ξ₂ row =
      ω₀ * P.H₂ (w₀ α) row +
        (∑ i : Fin d₁, s.1 i * P.H₂ (w₀ α + G α (Pi.single i (1 : ℝ))) row) +
        (∑ j : Fin d₂, s.2 j * P.H₂ (w₀ α + M₂ α (Pi.single j (1 : ℝ))) row) := by
    conv_lhs => rw [hξ₂_conv]
    simp [map_add, map_smul, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add]
  have c0 : ω₀ * (P.B₁ (y₁ v₀) row + P.B₂ y2_00 row) ≤
      ω₀ * (P.h₀ row + P.H₁ v₀ row + P.H₂ (w₀ α) row) :=
    mul_le_mul_of_nonneg_left (hf_00 row) hω₀_nn
  have c1 : ∑ i : Fin d₁, s.1 i *
        (P.B₁ (y₁ (v₀ + M₁ (Pi.single i (1 : ℝ)))) row +
         P.B₂ (y₂ (v₀ + M₁ (Pi.single i (1 : ℝ))) (w₀ α + G α (Pi.single i (1 : ℝ)))) row) ≤
      ∑ i : Fin d₁, s.1 i *
        (P.h₀ row + P.H₁ (v₀ + M₁ (Pi.single i (1 : ℝ))) row +
         P.H₂ (w₀ α + G α (Pi.single i (1 : ℝ))) row) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf_1 i row) (hs1_nn i))
  have c2 : ∑ j : Fin d₂, s.2 j *
        (P.B₁ (y₁ v₀) row + P.B₂ (y₂ v₀ (w₀ α + M₂ α (Pi.single j (1 : ℝ)))) row) ≤
      ∑ j : Fin d₂, s.2 j *
        (P.h₀ row + P.H₁ v₀ row + P.H₂ (w₀ α + M₂ α (Pi.single j (1 : ℝ))) row) :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hf_2 j row) (hs2_nn j))
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at c1 c2
  have hh0 : (ω₀ + (∑ i : Fin d₁, s.1 i) + (∑ j : Fin d₂, s.2 j)) * P.h₀ row = P.h₀ row := by
    rw [hω_sum, one_mul]
  rw [hB₁, hB₂, hH₁, hH₂]
  simp_rw [← Finset.sum_mul]
  linarith

end Solution.MultiShearGluing
