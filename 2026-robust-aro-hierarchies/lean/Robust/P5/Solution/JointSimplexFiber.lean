import Robust.P5.Solution.MultiShearGluing

/-!
# Part II: Joint-Simplex `Δ_{d₁+d₂}` Global Causal Fiber Gluing

Applies `multi_shear_fiber_simplicial_gluing` to the non-product joint standard simplex
`cornerSimplex d₁ d₂ = {(ξ₁, ξ₂) ≥ 0 : ∑ ξ₁ + ∑ ξ₂ ≤ 1}` over `v₀ = 0`, where each
fiber vertex `(0, e_r)` requires a distinct nonzero shear `G_r(s₁) = -(∑ s₁) • e_r`.
The sheared corner-simplex charts cover the ENTIRE joint simplex globally (`ε = 1`).
-/

noncomputable section

open scoped BigOperators
open AroProofs.BridgeO1ADRExactness AroProofs.BridgeP5CausalLocalAffine Solution.MultiShearGluing

namespace Solution.JointSimplexFiber

/-- Involution re-indexing the standard `d₂`-simplex so `0 ↦ e_r`. -/
def cornerSwap {d : ℕ} (r : Fin d) : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) where
  toFun s i := if i = r then -(∑ j : Fin d, s j) else s i
  invFun t i := if i = r then -(∑ j : Fin d, t j) else t i
  map_add' u v := by
    funext i
    by_cases h : i = r
    · subst h; simp [Finset.sum_add_distrib]; ring
    · simp [h]
  map_smul' c u := by
    funext i
    by_cases h : i = r
    · subst h; simp [Finset.mul_sum]
    · simp [h]
  left_inv s := by
    funext i
    have hsum : ∑ j : Fin d, (if j = r then -(∑ l : Fin d, s l) else s j) = -s r := by
      have hsplit : ∑ j : Fin d, (if j = r then -(∑ l : Fin d, s l) else s j) =
          -(∑ l : Fin d, s l) + ∑ j ∈ Finset.univ.erase r, s j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        simp only [↓reduceIte]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        simp [Finset.ne_of_mem_erase hj]
      have htot : ∑ l : Fin d, s l = s r + ∑ j ∈ Finset.univ.erase r, s j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
      linarith
    by_cases h : i = r
    · subst h; simp [hsum]
    · simp [h]
  right_inv t := by
    funext i
    have hsum : ∑ j : Fin d, (if j = r then -(∑ l : Fin d, t l) else t j) = -t r := by
      have hsplit : ∑ j : Fin d, (if j = r then -(∑ l : Fin d, t l) else t j) =
          -(∑ l : Fin d, t l) + ∑ j ∈ Finset.univ.erase r, t j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        simp only [↓reduceIte]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        simp [Finset.ne_of_mem_erase hj]
      have htot : ∑ l : Fin d, t l = t r + ∑ j ∈ Finset.univ.erase r, t j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
      linarith
    by_cases h : i = r
    · subst h; simp [hsum]
    · simp [h]

/-- Vertex-dependent affine shear `G_r(s₁) = -(∑ i, s₁ i) • e_r` active at fiber vertex `(0, e_r)`. -/
def simplexFiberShear {d₁ d₂ : ℕ} (r : Fin d₂) :
    (Fin d₁ → ℝ) →ₗ[ℝ] (Fin d₂ → ℝ) where
  toFun s₁ j := if j = r then -(∑ i : Fin d₁, s₁ i) else 0
  map_add' u v := by
    funext j
    by_cases h : j = r
    · subst h; simp [Finset.sum_add_distrib]; ring
    · simp [h]
  map_smul' c u := by
    funext j
    by_cases h : j = r
    · subst h; simp [Finset.mul_sum]
    · simp [h]

/-- Forward chart containment: at fiber vertex `(0, e_r)`, the sheared chart maps
`cornerSimplex d₁ d₂` inside `cornerSimplex d₁ d₂`. -/
lemma sheared_chart_mem {d₁ d₂ : ℕ} (r : Fin d₂) (s : (Fin d₁ → ℝ) × (Fin d₂ → ℝ))
    (hs : s ∈ cornerSimplex d₁ d₂) :
    (s.1, Pi.single r (1 : ℝ) + simplexFiberShear r s.1 + cornerSwap r s.2) ∈
      cornerSimplex d₁ d₂ := by
  rcases hs with ⟨hs1, hs2, htot⟩
  refine ⟨hs1, fun j => ?_, ?_⟩
  · by_cases h : j = r
    · subst h
      simp only [Pi.add_apply, Pi.single_eq_same, simplexFiberShear, cornerSwap,
        LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk, ↓reduceIte]
      linarith
    · simp only [Pi.add_apply, Pi.single_eq_of_ne h, simplexFiberShear, cornerSwap,
        LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_mk, h, ↓reduceIte, zero_add]
      exact hs2 j
  · have hsum2 :
        ∑ j : Fin d₂, ((Pi.single r (1 : ℝ) : Fin d₂ → ℝ) + simplexFiberShear r s.1 + cornerSwap r s.2) j =
        1 - (∑ i : Fin d₁, s.1 i) - s.2 r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hr : ((Pi.single r (1 : ℝ) : Fin d₂ → ℝ) + simplexFiberShear r s.1 + cornerSwap r s.2) r =
          1 - (∑ i : Fin d₁, s.1 i) - (∑ l : Fin d₂, s.2 l) := by
        simp [simplexFiberShear, cornerSwap]; ring
      have her : ∑ j ∈ Finset.univ.erase r,
          ((Pi.single r (1 : ℝ) : Fin d₂ → ℝ) + simplexFiberShear r s.1 + cornerSwap r s.2) j =
          ∑ j ∈ Finset.univ.erase r, s.2 j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ r := Finset.ne_of_mem_erase hj
        simp [simplexFiberShear, cornerSwap, hne]
      have htot2 : ∑ l : Fin d₂, s.2 l = s.2 r + ∑ j ∈ Finset.univ.erase r, s.2 j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
      linarith
    rw [hsum2]
    linarith [hs2 r]

/-- Exact inverse of the sheared chart at fiber vertex `(0, e_r)` maps the ENTIRE
joint simplex `cornerSimplex d₁ d₂` back into `cornerSimplex d₁ d₂`. -/
lemma sheared_chart_surj {d₁ d₂ : ℕ} (r : Fin d₂) (p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ))
    (hp : p ∈ cornerSimplex d₁ d₂) :
    let s₂ := (cornerSwap r).symm (p.2 - Pi.single r (1 : ℝ) - simplexFiberShear r p.1)
    (p.1, s₂) ∈ cornerSimplex d₁ d₂ ∧
      Pi.single r (1 : ℝ) + simplexFiberShear r p.1 + cornerSwap r s₂ = p.2 := by
  rcases hp with ⟨hp1, hp2, htot⟩
  dsimp only
  let s₂ := (cornerSwap r).symm (p.2 - Pi.single r (1 : ℝ) - simplexFiberShear r p.1)
  have hcoord : ∀ j : Fin d₂,
      s₂ j = if j = r then 1 - (∑ i : Fin d₁, p.1 i) - (∑ l : Fin d₂, p.2 l) else p.2 j := by
    intro j
    change (cornerSwap r).symm (p.2 - Pi.single r (1 : ℝ) - simplexFiberShear r p.1) j = _
    by_cases h : j = r
    · subst h
      have hsum_single : ∑ l : Fin d₂, (Pi.single j (1 : ℝ) : Fin d₂ → ℝ) l = 1 := by
        simp [Pi.single_apply]
      have hsum_shear : ∑ l : Fin d₂, simplexFiberShear j p.1 l = -(∑ i : Fin d₁, p.1 i) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have her : ∑ l ∈ Finset.univ.erase j, simplexFiberShear j p.1 l = 0 := by
          apply Finset.sum_eq_zero
          intro l hl
          simp [simplexFiberShear, Finset.ne_of_mem_erase hl]
        rw [her, add_zero]
        simp [simplexFiberShear]
      simp only [cornerSwap, LinearEquiv.coe_symm_mk, ↓reduceIte, Pi.sub_apply,
        Finset.sum_sub_distrib, hsum_single, hsum_shear]
      ring
    · simp [cornerSwap, simplexFiberShear, h]
  refine ⟨⟨hp1, fun j => ?_, ?_⟩, ?_⟩
  · change 0 ≤ s₂ j
    rw [hcoord j]
    by_cases h : j = r
    · simp only [h, ↓reduceIte]; linarith
    · simp only [h, ↓reduceIte]; exact hp2 j
  · change (∑ i : Fin d₁, p.1 i) + (∑ j : Fin d₂, s₂ j) ≤ 1
    have hsum_s2 : ∑ j : Fin d₂, s₂ j = 1 - (∑ i : Fin d₁, p.1 i) - p.2 r := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      rw [hcoord r]; simp only [↓reduceIte]
      have her : ∑ j ∈ Finset.univ.erase r, s₂ j = ∑ j ∈ Finset.univ.erase r, p.2 j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [hcoord j]
        simp [Finset.ne_of_mem_erase hj]
      rw [her]
      have htot2 : ∑ l : Fin d₂, p.2 l = p.2 r + ∑ j ∈ Finset.univ.erase r, p.2 j :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ r)).symm
      linarith
    rw [hsum_s2]
    linarith [hp2 r]
  · simp

/-- **Joint-Simplex Global Causal Fiber Gluing Theorem:**
On the non-product joint standard simplex `cornerSimplex d₁ d₂`, global causal feasibility
implies `CausalFiberLocalAffineFeasible` across ALL `d₂ + 1` vertices of the full-dimensional
fiber over `v₀ = 0` on radius `1` (covering the entire simplex simultaneously). -/
theorem joint_simplex_fiber_gluing
    (d₁ d₂ m₁ m₂ k : ℕ) (P : ThreeStageFixedRecourse d₁ d₂ m₁ m₂ k)
    (hfeas : GlobalCausalFeasible P (cornerSimplex d₁ d₂)) :
    CausalFiberLocalAffineFeasible P (cornerSimplex d₁ d₂)
      {p | p.1 = 0 ∧ ∃ β : Option (Fin d₂), p.2 = simplexVertex d₂ β} 1 := by
  let w₀ : Option (Fin d₂) → (Fin d₂ → ℝ) := simplexVertex d₂
  let G : Option (Fin d₂) → ((Fin d₁ → ℝ) →ₗ[ℝ] (Fin d₂ → ℝ))
    | none => 0
    | some r => simplexFiberShear r
  let M₂ : Option (Fin d₂) → ((Fin d₂ → ℝ) ≃ₗ[ℝ] (Fin d₂ → ℝ))
    | none => LinearEquiv.refl ℝ (Fin d₂ → ℝ)
    | some r => cornerSwap r
  have hchart : ∀ (β : Option (Fin d₂)) (s : (Fin d₁ → ℝ) × (Fin d₂ → ℝ)),
      s ∈ cornerSimplex d₁ d₂ →
        ((0 : Fin d₁ → ℝ) + LinearEquiv.refl ℝ _ s.1, w₀ β + G β s.1 + M₂ β s.2) ∈
          cornerSimplex d₁ d₂ := by
    intro β s hs
    cases β with
    | none => simpa [w₀, G, M₂, simplexVertex] using hs
    | some r => simpa [w₀, G, M₂, simplexVertex] using sheared_chart_mem r s hs
  obtain ⟨a₁, A₁, hglue⟩ := multi_shear_fiber_simplicial_gluing d₁ d₂ m₁ m₂ k (Option (Fin d₂))
    P (cornerSimplex d₁ d₂) 0 (LinearEquiv.refl ℝ _) w₀ G M₂ hchart hfeas
  refine ⟨a₁, A₁, ?_⟩
  rintro ⟨v1, v2⟩ ⟨hv1, β, hv2⟩
  dsimp only at hv1 hv2
  subst hv1; subst hv2
  obtain ⟨a₂, A₂₁, A₂₂, hpatch⟩ := hglue β
  refine ⟨a₂, A₂₁, A₂₂, fun p hp => ?_⟩
  rcases hp with ⟨hp_mem, _⟩
  cases β with
  | none =>
    have h := hpatch p hp_mem
    simpa [w₀, G, M₂, simplexVertex] using h
  | some r =>
    obtain ⟨hs_mem, hs_eq⟩ := sheared_chart_surj r p hp_mem
    have h := hpatch (p.1, (cornerSwap r).symm (p.2 - Pi.single r (1 : ℝ) - simplexFiberShear r p.1))
      hs_mem
    simpa only [zero_add, LinearEquiv.refl_apply, w₀, G, M₂, simplexVertex, hs_eq] using h

end Solution.JointSimplexFiber
