import AroProofs.BridgeO1ADRExactness

/-!
# Track 1 Discovery 5 (`t1-sherali-adams-lasserre-budget`):
Exact Sherali–Adams vs. Lasserre Collapse-Rank Separation for Two-Stage Robust Linear
Programming over Bertsimas–Sim Budgeted Uncertainty Polytopes

Immutable Challenge specification resolving the open Track 1 frontier target
`t1-sherali-adams-lasserre-budget` on the canonical `n`-dimensional two-stage fixed-recourse
robust linear program `(LP_{n,2})` over the Bertsimas–Sim budgeted uncertainty polytope
`U_{n,2} = {ξ ∈ [0, 1]^n | ∑_i ξ_i ≤ 2}`:

  min_{y(·), η} η   s.t.   ∀ ξ ∈ U_{n,2}:  y(ξ) ≥ 0,  y(ξ) ≥ 1 - ∑_i ξ_i,  y(ξ) + ξ_i ≤ η (∀ i).

All four parts hold with exact zero-residual attainment across every dimension `n`:
1. **Part I (Exact ARO vs. LDR Separation & Vertex-Exact QDR, `∀ n ≥ 2`):**
   - `sInf (aroLevelsN2 n) = 1` (attained on continuous `U_{n,2}` by `y*(ξ) = max 0 (1 - ∑ ξ_i)`),
   - `sInf (ldrLevelsN2 n) = 3/2` (attained by `y_LDR(ξ) = 1 - (1/2) ∑ ξ_i`),
   - The degree-2 (quadratic) polynomial decision rule `yQuadExact n = 1 - e₁ + e₂` attains
     exact optimal level `η = 1` on every extreme point `ξ ∈ ext(U_{n,2})`.
2. **Part II (Exact Closed-Form Sherali–Adams Value & `Θ(n)` Linear Collapse-Rank Barrier,
   `∀ n ≥ 3, ∀ k ≤ n - 1`):**
   Even allowing unrestricted (possibly non-symmetric) polynomial decision rules of arbitrary
   degree `≤ k + 1` certified in the level-`k` Sherali–Adams / RLT cone `InSACone n k`:
   - `sInf (saLevelsN2 n k) = saOptValue n k` (attained), where
     `saOptValue n k = (3*n - k) / (2*n)` for `0 ≤ k ≤ n - 2`, and `1` for `k = n - 1`.
   - Exact collapse-rank dichotomy: `sInf (saLevelsN2 n k) = 1 ↔ k = n - 1`, establishing
     an unavoidable linear-in-dimension Sherali–Adams rank `n - 1 = Θ(n)` despite constant
     budget `Γ = 2` and exact quadratic recourse.
3. **Part III (Exact Lasserre Level-2 Barrier on Quadratic Decision Rules, `∀ n ≥ 4`):**
   Over all (possibly non-symmetric) quadratic decision rules certified in the level-2
   Lasserre / Putinar SOS cone `InLasCone n 2`:
   - `sInf (lasLevelsN2 n 2 2) = 10 / 9` (attained by `y(ξ) = (4/9)(∑ ξ_i - 3/2)²`,
     matched by an explicit falling-factorial `s = 3/2` dual pseudo-moment witness with
     constructively PSD moment and localizing matrices for every `n ≥ 4`).
4. **Part IV (Exact Constant-Rank Lasserre Level-3 Collapse, `∀ n ≥ 3`):**
   At constant Lasserre / SOS level `d = 3` (independent of dimension `n`), quadratic
   decision rules collapse to exact `V*_ARO`:
   - `sInf (lasLevelsN2 n 3 2) = 1` (attained by `yQuadExact n = 1 - e₁ + e₂` via an
     explicit rational `O(n³)`-term Sum-of-Squares certificate), yielding an exact
     `Θ(n)`-vs-`O(1)` (`n - 1` vs. `3`) Sherali–Adams vs. Lasserre hierarchy separation.
-/

noncomputable section

open scoped BigOperators
open Set

namespace Challenge

/-! ## Section 1: Bertsimas–Sim Budgeted Uncertainty Polytope and `(LP_{n,2})` -/

/-- The `n`-dimensional Bertsimas–Sim budgeted uncertainty polytope
`U_{n,Γ} = {ξ ∈ [0, 1]^n | ∑_i ξ_i ≤ Γ}`. -/
def budgetedPolytope (n : ℕ) (Γ : ℝ) : Set (Fin n → ℝ) :=
  {ξ | (∀ i : Fin n, 0 ≤ ξ i ∧ ξ i ≤ 1) ∧ ∑ i : Fin n, ξ i ≤ Γ}

/-- Extreme points (binary vertices) of `U_{n,G}` for integer budget `G`. -/
def budgetedVertices (n G : ℕ) : Set (Fin n → ℝ) :=
  {ξ | (∀ i : Fin n, ξ i = 0 ∨ ξ i = 1) ∧ ∑ i : Fin n, ξ i ≤ (G : ℝ)}

/-- Pointwise feasibility of recourse `y ∈ ℝ` and epigraph level `η ∈ ℝ` at `ξ`
for the two-stage fixed-recourse robust linear program `(LP_{n,2})`. -/
def lpN2FeasibleAt (n : ℕ) (ξ : Fin n → ℝ) (y η : ℝ) : Prop :=
  0 ≤ y ∧ 1 - (∑ i : Fin n, ξ i) ≤ y ∧ ∀ i : Fin n, y + ξ i ≤ η

/-- Fully adaptive two-stage robust LP epigraph level set on continuous `U_{n,2}`. -/
def aroLevelsN2 (n : ℕ) : Set ℝ :=
  {η | ∀ ξ ∈ budgetedPolytope n 2, ∃ y : ℝ, lpN2FeasibleAt n ξ y η}

/-- Affine / Linear Decision Rule (LDR / AARC) epigraph level set on continuous `U_{n,2}`. -/
def ldrLevelsN2 (n : ℕ) : Set ℝ :=
  {η | ∃ (a : ℝ) (b : Fin n → ℝ),
    ∀ ξ ∈ budgetedPolytope n 2, lpN2FeasibleAt n ξ (a + ∑ i : Fin n, b i * ξ i) η}

/-! ## Section 2: Multilinear Boolean Polynomial Algebra `ℝ[x] / (x_i² - x_i)` -/

/-- Multilinear polynomial evaluation at `ξ : Fin n → ℝ`:
`evalPoly p ξ = ∑_S p(S) * ∏_{i ∈ S} ξ_i`. -/
def evalPoly {n : ℕ} (p : Finset (Fin n) → ℝ) (ξ : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), p S * ∏ i ∈ S, ξ i

/-- Boolean multilinear multiplication modulo `x_i² = x_i`:
`(mulPoly p q) U = ∑_{A ∪ B = U} p A * q B`. -/
def mulPoly {n : ℕ} (p q : Finset (Fin n) → ℝ) (U : Finset (Fin n)) : ℝ :=
  ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), if A ∪ B = U then p A * q B else 0

/-- Polynomial degree bound `deg(p) ≤ d`. -/
def hasDegLe {n : ℕ} (d : ℕ) (p : Finset (Fin n) → ℝ) : Prop :=
  ∀ S : Finset (Fin n), d < S.card → p S = 0

/-- Degree-`r` elementary symmetric multilinear polynomial `e_r(x) = ∑_{|S|=r} ∏_{i∈S} x_i`. -/
def elemSym (n r : ℕ) : Finset (Fin n) → ℝ :=
  fun S => if S.card = r then 1 else 0

/-- Single coordinate monomial `x_i`. -/
def singleVar (n : ℕ) (i : Fin n) : Finset (Fin n) → ℝ :=
  fun S => if S = {i} then 1 else 0

/-- Budget slack polynomial `g(x) = 2 - ∑_{i : Fin n} x_i`. -/
def budgetSlack (n : ℕ) : Finset (Fin n) → ℝ :=
  (2 : ℝ) • elemSym n 0 - elemSym n 1

/-- Vertex-exact quadratic decision rule `y_Q*(x) = 1 - e₁(x) + e₂(x)`. -/
def yQuadExact (n : ℕ) : Finset (Fin n) → ℝ :=
  elemSym n 0 - elemSym n 1 + elemSym n 2

/-! ## Section 3: Sherali–Adams (`SA_k`) and Lasserre (`Las_d`) Nonnegative Polynomial Cones -/

/-- Sherali–Adams basis atom `p_{I,J}(x) = ∏_{u ∈ I} x_u ∏_{v ∈ J} (1 - x_v)` expanded
in the multilinear basis for disjoint `I, J : Finset (Fin n)`. -/
def saAtom {n : ℕ} (I J : Finset (Fin n)) : Finset (Fin n) → ℝ :=
  fun S => if I ⊆ S ∧ S ⊆ I ∪ J then (-1 : ℝ) ^ (S \ I).card else 0

/-- Level-`k` Sherali–Adams / RLT nonnegative polynomial cone `SA_k*(U_{n,2})`:
conic hull of box atoms `p_{I,J}` (`|I| + |J| ≤ k + 1`) and budget-multiplied atoms
`p_{I,J} · (2 - ∑ x_i)` (`|I| + |J| ≤ k`). -/
inductive InSACone (n k : ℕ) : (Finset (Fin n) → ℝ) → Prop
  | atom (I J : Finset (Fin n)) (hd : Disjoint I J) (hc : I.card + J.card ≤ k + 1) :
      InSACone n k (saAtom I J)
  | budget (I J : Finset (Fin n)) (hd : Disjoint I J) (hc : I.card + J.card ≤ k) :
      InSACone n k (mulPoly (saAtom I J) (budgetSlack n))
  | zero : InSACone n k 0
  | add {f g : Finset (Fin n) → ℝ} :
      InSACone n k f → InSACone n k g → InSACone n k (f + g)
  | smul {c : ℝ} {f : Finset (Fin n) → ℝ} :
      0 ≤ c → InSACone n k f → InSACone n k (c • f)

/-- Epigraph levels of `(LP_{n,2})` certified by level-`k` Sherali–Adams over ALL
(possibly non-symmetric) polynomial decision rules of degree `≤ k + 1`. -/
def saLevelsN2 (n k : ℕ) : Set ℝ :=
  {η | ∃ y : Finset (Fin n) → ℝ,
    hasDegLe (k + 1) y ∧
    InSACone n k y ∧
    InSACone n k (y - (elemSym n 0 - elemSym n 1)) ∧
    ∀ i : Fin n, InSACone n k (η • elemSym n 0 - y - singleVar n i)}

/-- Exact closed-form level-`k` Sherali–Adams optimum for `(LP_{n,2})`. -/
def saOptValue (n k : ℕ) : ℝ :=
  if k ≤ n - 2 then (3 * (n : ℝ) - (k : ℝ)) / (2 * (n : ℝ)) else 1

/-- Level-`d` Lasserre / Putinar Sum-of-Squares cone `Las_d*(U_{n,2})` modulo `x_i² = x_i`:
conic hull of squares `p²` (`deg p ≤ d`) and budget-localized squares
`(2 - ∑ x_i) · q²` (`deg q ≤ d - 1`). -/
inductive InLasCone (n d : ℕ) : (Finset (Fin n) → ℝ) → Prop
  | sq (p : Finset (Fin n) → ℝ) (hp : hasDegLe d p) :
      InLasCone n d (mulPoly p p)
  | budgetSq (q : Finset (Fin n) → ℝ) (hq : hasDegLe (d - 1) q) :
      InLasCone n d (mulPoly (budgetSlack n) (mulPoly q q))
  | zero : InLasCone n d 0
  | add {f g : Finset (Fin n) → ℝ} :
      InLasCone n d f → InLasCone n d g → InLasCone n d (f + g)
  | smul {c : ℝ} {f : Finset (Fin n) → ℝ} :
      0 ≤ c → InLasCone n d f → InLasCone n d (c • f)

/-- Epigraph levels of `(LP_{n,2})` certified by level-`d` Lasserre / SOS over all
(possibly non-symmetric) polynomial decision rules of degree `≤ degY`. -/
def lasLevelsN2 (n d degY : ℕ) : Set ℝ :=
  {η | ∃ y : Finset (Fin n) → ℝ,
    hasDegLe degY y ∧
    InLasCone n d y ∧
    InLasCone n d (y - (elemSym n 0 - elemSym n 1)) ∧
    ∀ i : Fin n, InLasCone n d (η • elemSym n 0 - y - singleVar n i)}

/-! ## Section 4: Immutable Target Specification -/

/-- Immutable target specification for Track 1 Discovery 5 (`t1-sherali-adams-lasserre-budget`). -/
def sherali_adams_lasserre_budgeted_aro : Prop :=
  -- Part I: Exact ARO vs. LDR separation & vertex-exact quadratic decision rule (∀ n ≥ 2)
  (∀ n : ℕ, 2 ≤ n →
    (sInf (aroLevelsN2 n) = 1 ∧ (1 : ℝ) ∈ aroLevelsN2 n) ∧
    (sInf (ldrLevelsN2 n) = 3 / 2 ∧ (3 / 2 : ℝ) ∈ ldrLevelsN2 n) ∧
    (∀ ξ ∈ budgetedVertices n 2, lpN2FeasibleAt n ξ (evalPoly (yQuadExact n) ξ) 1)) ∧
  -- Part II: Exact closed-form Sherali–Adams optimum & linear Θ(n) collapse rank (∀ n ≥ 3, k ≤ n - 1)
  (∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, k ≤ n - 1 →
    sInf (saLevelsN2 n k) = saOptValue n k ∧
    saOptValue n k ∈ saLevelsN2 n k ∧
    (sInf (saLevelsN2 n k) = 1 ↔ k = n - 1)) ∧
  -- Part III: Exact Lasserre level-2 barrier (= 10/9) on quadratic decision rules (∀ n ≥ 4)
  (∀ n : ℕ, 4 ≤ n →
    sInf (lasLevelsN2 n 2 2) = 10 / 9 ∧ (10 / 9 : ℝ) ∈ lasLevelsN2 n 2 2) ∧
  -- Part IV: Exact constant-rank Lasserre level-3 collapse (= 1) on quadratic decision rules (∀ n ≥ 3)
  (∀ n : ℕ, 3 ≤ n →
    sInf (lasLevelsN2 n 3 2) = 1 ∧ (1 : ℝ) ∈ lasLevelsN2 n 3 2)

end Challenge
