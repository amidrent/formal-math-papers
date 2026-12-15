import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt

namespace Challenge

/-- Textbook continuous-domain definition of an `L`-Lipschitz monotone operator
    `F : E → E` on an arbitrary real inner product space `E`:
    global monotonicity `⟨F(x) - F(y), x - y⟩ ≥ 0` and global `L`-Lipschitzness
    `‖F(x) - F(y)‖² ≤ L² ‖x - y‖²` for all `x, y ∈ E`. -/
structure MonotoneLipschitzOn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (F : E → E) : Prop where
  L_pos : 0 < L
  monotone : ∀ x y : E, 0 ≤ @inner ℝ E _ (F x - F y) (x - y)
  lipschitz : ∀ x y : E, ‖F x - F y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2

/-- Exact all-`N` worst-case rate sequence `P(N)` of the novel increasing-stepsize
    Extragradient schedule:
    - `P(0) = 1`, `P(1) = 3/4`, `P(2) = 9/16`,
    - for `k ≥ 2`, `P(k + 1) = (1 + P(k) - √((1 - P(k))(1 + 3 P(k)))) / (2 P(k))`,
      uniquely solving `P(k) (1 - P(k+1) + P(k+1)²) = P(k+1)` in `(0, 1)`,
      hence satisfying `1 / P(k + 1) = 1 / P(k) + 1 - P(k + 1)` and `P(N) ~ 1 / N`. -/
noncomputable def egRate : ℕ → ℝ
  | 0 => 1
  | 1 => 3 / 4
  | 2 => 9 / 16
  | k + 3 =>
    let p := egRate (k + 2)
    (1 + p - Real.sqrt ((1 - p) * (1 + 3 * p))) / (2 * p)

/-- Squared dimensionless stepsize `u_k = g_k² ∈ [1/2, 1)` of the increasing-stepsize
    Extragradient schedule: `u_0 = u_1 = 1/2`, and `u_k = 1 - P(k + 1) > 1/2` for all `k ≥ 2`. -/
noncomputable def egStepSq (k : ℕ) : ℝ :=
  if k < 2 then 1 / 2 else 1 - egRate (k + 1)

/-- Dimensionless stepsize schedule `g_k = √(u_k) ∈ [1/√2, 1)` (monotonically increasing to `1`
    for `k ≥ 2`, strictly exceeding the classical Gorbunov–Loizou–Gidel `1/√2` stepsize). -/
noncomputable def egStep (k : ℕ) : ℝ :=
  Real.sqrt (egStepSq k)

/-- Korpelevich's Extragradient iteration with an arbitrary predetermined dimensionless
    stepsize schedule `g : ℕ → ℝ` on an arbitrary real inner product space `E`:
    `y_k = x_k - (g_k / L) F(x_k)`, `x_{k+1} = x_k - (g_k / L) F(y_k)`. -/
noncomputable def egIterate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (F : E → E) (g : ℕ → ℝ) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
    let xk := egIterate L F g x0 k
    let yk := xk - (g k / L) • F xk
    xk - (g k / L) • F yk

/-- Immutable target specification (Novelty Breakthrough A):
    Exact all-`N` worst-case performance of the increasing-stepsize Extragradient schedule
    `g_k = egStep k` and exact `N = 3` algebraic optima (`(25 - √301) / 18` and plastic-constant
    constant-stepsize optimum `1 / ψ³`) for `L`-Lipschitz monotone operators:
    (1) Universal all-`N` upper bound `‖F(x_N)‖² ≤ P(N) L² ‖x_0 - x*‖²` on arbitrary real
        inner product spaces `E` via a zero-slack (`rank(S) = 0`) telescoping potential.
    (2) Universal all-`N` matching 2D skew-symmetric lower bound on `ℂ ≅ ℝ²` achieving
        EXACT EQUALITY `‖F(x_N)‖² = P(N) L² R²` for every `N ≥ 1`, `L > 0`, `R ≥ 0`.
    (3) Exact reciprocal recurrence `1/P(k+1) = 1/P(k) + 1 - P(k+1)` (`k ≥ 2`), universal
        non-asymptotic domination `P(N) < 4 / (3 N)` and `P(N) < 4 / (N + 4)` (beating
        Gorbunov–Loizou–Gidel 2022 for all `N ≥ 1`), and exact asymptotic constant `1/N`
        (`∀ ε > 0, ∃ N0, ∀ N ≥ N0, N * P(N) < 1 + ε`, a full 4× asymptotic improvement).
    (4) Exact `N = 3` closed-form quadratic-root stepsize and worst-case constant:
        `u_2 = (√301 - 7) / 18` and `P(3) = (25 - √301) / 18`.
    (5) Exact `N = 3` plastic-constant constant-stepsize theorem: existence of the positive root
        `γ_p = 1/ψ` of `γ_p³ + γ_p² = 1`, exact two-sided `[L, U]` rate `γ_p³ L² ‖x_0 - x*‖²`
        for constant-step 3-step EG, and strict hierarchy `1/√2 < γ_p`, `P(3) < γ_p³ < 4/7`. -/
def pep_eg_increasing_exact : Prop :=
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (N : ℕ) (_hN : 1 ≤ N) (L : ℝ) (F : E → E) (_hF : MonotoneLipschitzOn L F)
      (x0 xStar : E) (_hzero : F xStar = 0),
      ‖F (egIterate L F egStep x0 N)‖ ^ 2 ≤ egRate N * L ^ 2 * ‖x0 - xStar‖ ^ 2) ∧
  (∀ (N : ℕ) (_hN : 1 ≤ N) (L R : ℝ) (_hL : 0 < L) (_hR : 0 ≤ R),
      ∃ (F : ℂ → ℂ) (x0 : ℂ),
        MonotoneLipschitzOn L F ∧
        F 0 = 0 ∧
        ‖x0‖ = R ∧
        ‖F (egIterate L F egStep x0 N)‖ ^ 2 = egRate N * L ^ 2 * R ^ 2) ∧
  ((∀ k : ℕ, 2 ≤ k → 1 / egRate (k + 1) = 1 / egRate k + 1 - egRate (k + 1)) ∧
   (∀ N : ℕ, 1 ≤ N → egRate N < 4 / (3 * (N : ℝ)) ∧ egRate N < 4 / ((N : ℝ) + 4)) ∧
   (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) * egRate N < 1 + ε)) ∧
  (egStepSq 2 = (Real.sqrt 301 - 7) / 18 ∧ egRate 3 = (25 - Real.sqrt 301) / 18) ∧
  ((∃ γp : ℝ, 0 < γp ∧ γp ^ 3 + γp ^ 2 = 1) ∧
   (∀ γp : ℝ, 0 < γp → γp ^ 3 + γp ^ 2 = 1 →
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          (L : ℝ) (F : E → E) (_hF : MonotoneLipschitzOn L F)
          (x0 xStar : E) (_hzero : F xStar = 0),
          ‖F (egIterate L F (fun _ => γp) x0 3)‖ ^ 2 ≤ γp ^ 3 * L ^ 2 * ‖x0 - xStar‖ ^ 2) ∧
      (∀ (L R : ℝ), 0 < L → 0 ≤ R →
          ∃ (F : ℂ → ℂ) (x0 : ℂ),
            MonotoneLipschitzOn L F ∧
            F 0 = 0 ∧
            ‖x0‖ = R ∧
            ‖F (egIterate L F (fun _ => γp) x0 3)‖ ^ 2 = γp ^ 3 * L ^ 2 * R ^ 2) ∧
      (1 / Real.sqrt 2 < γp ∧ egRate 3 < γp ^ 3 ∧ γp ^ 3 < 4 / 7)))

end Challenge
