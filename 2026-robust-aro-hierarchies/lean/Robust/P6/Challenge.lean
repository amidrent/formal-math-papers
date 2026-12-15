import AroProofs.P6SupportFrontier

/-!
# Track 1 Discovery 2 (P6): Exact Dense LDR Value & Quadratic Sparsity Breakdown under Shared Budget `Γ = 2`

Immutable Challenge specification resolving Program B Open Target `P6`
(`t1-p6-budget-ldr-sparsity`) inside the frozen `AroProofs.P6` budget-coupled durable
inventory model (`Adm T 2`, `Feasible T 2`, `J T c h`, `affine`, `support`, `Levels`, `Worst`):

For EVERY horizon `T ≥ 3` and EVERY strictly positive unit costs `0 < h < c`:
1. **Exact Closed-Form Dense LDR Value (Zero-Residual `[L, U]` Certificate):**
   `sInf (Levels T 2 c h DenseLDR) = 2*c + h*(T - 1) + h*(c - h)*(T - 3)/(c + h*(T - 1))`,
   and this infimum is attained (`denseLdrValue T c h ∈ Levels T 2 c h DenseLDR`).
2. **Strict Three-Way Separation (`T ≥ 4`):**
   `V*_adapt(T, 2) < V_LDR_dense(T, 2) < V_lag(T, 2)`, proving dense LDR strictly beats
   the `(T - 1)`-sparse lag rule yet suffers a strictly positive adaptivity gap
   `h*(c - h)*(T - 3)/(c + h*(T - 1))` relative to the nonlinear capped policy.
3. **Quadratic Sparsity Breakdown (`Ω(T²)` Minimum Support — Refuting Lu–Sturt Linear Sparsity):**
   EVERY feasible LDR `(a, A)` achieving worst-case cost `≤ denseLdrValue T c h` must satisfy
   `(support T A).card ≥ minOptimalSupport T`, where
   `minOptimalSupport T = T*(T-1)/2` for `T ∈ {3, 4}` and `T*(T-1)/2 - 2` for `T ≥ 5`.
4. **Exact Sharpness of the Sparsity Threshold:**
   There exists an explicit feasible LDR `(a, A)` attaining worst-case cost `denseLdrValue T c h`
   with exact support cardinality `(support T A).card = minOptimalSupport T`.
-/

noncomputable section

open AroProofs.P6

namespace Challenge

/-- Exact closed-form dense LDR optimum under shared cross-period budget `G = 2`. -/
def denseLdrValue (T : ℕ) (c h : ℝ) : ℝ :=
  2 * c + h * ((T : ℝ) - 1) + h * (c - h) * ((T : ℝ) - 3) / (c + h * ((T : ℝ) - 1))

/-- Exact minimum support cardinality required to attain `denseLdrValue T c h`:
`C(T, 2)` for `T ∈ {3, 4}`, and `C(T, 2) - 2` for every `T ≥ 5` (quadratic `Θ(T²)`). -/
def minOptimalSupport (T : ℕ) : ℕ :=
  if T ≤ 4 then T * (T - 1) / 2 else T * (T - 1) / 2 - 2

/-- The class of all strictly causal affine decision rules (dense LDR). -/
def DenseLDR (X : Policy) : Prop :=
  ∃ a A, X = affine a A

/-- Immutable target specification for Track 1 Discovery 2 (P6). -/
def p6_budget_coupled_ldr_quadratic_sparsity : Prop :=
  ∀ (T : ℕ) (c h : ℝ), 3 ≤ T → 0 < h → h < c →
    -- Part I: Exact closed-form dense LDR value and attainment
    (sInf (Levels T 2 c h DenseLDR) = denseLdrValue T c h ∧
     denseLdrValue T c h ∈ Levels T 2 c h DenseLDR) ∧
    -- Part II: Strict three-way separation V*_adapt < V_LDR_dense < V_lag for T ≥ 4
    (4 ≤ T →
      sInf (Levels T 2 c h (fun _ => True)) < denseLdrValue T c h ∧
      denseLdrValue T c h < c + h * (T : ℝ) + (c - h) * 2) ∧
    -- Part III: Quadratic sparsity breakdown — EVERY optimal LDR has ≥ minOptimalSupport T nonzeros
    (∀ (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ),
      Feasible T 2 (affine a A) →
      (∀ z, Adm T 2 z → J T c h (affine a A) z ≤ denseLdrValue T c h) →
      minOptimalSupport T ≤ (support T A).card) ∧
    -- Part IV: Exact sharpness — attained with equality at support = minOptimalSupport T
    (∃ (a : ℕ → ℝ) (A : ℕ → ℕ → ℝ),
      Feasible T 2 (affine a A) ∧
      Worst T 2 c h (affine a A) (denseLdrValue T c h) ∧
      (support T A).card = minOptimalSupport T)

end Challenge
