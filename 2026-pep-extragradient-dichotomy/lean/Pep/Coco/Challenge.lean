import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Sqrt

open scoped BigOperators

namespace Challenge

/-- Textbook continuous-domain definition of a `(1 / L)`-cocoercive operator `F : E → E`
    on an arbitrary real inner product space `E`:
    `‖F(x) - F(y)‖² ≤ L ⟨F(x) - F(y), x - y⟩` for all `x, y ∈ E`.
    Equivalently, `T = I - (1 / L) F` is firmly nonexpansive and `R = I - (2 / L) F`
    is nonexpansive. -/
structure CocoerciveOn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (F : E → E) : Prop where
  L_pos : 0 < L
  cocoercive : ∀ x y : E, ‖F x - F y‖ ^ 2 ≤ L * @inner ℝ E _ (F x - F y) (x - y)

/-- Textbook continuous-domain definition of an `L`-smooth convex function `f : E → ℝ`
    with gradient `g : E → E` on an arbitrary real inner product space `E`. -/
structure SmoothConvexOn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : E → ℝ) (g : E → E) : Prop where
  L_pos : 0 < L
  convex : ∀ x y : E, f x + @inner ℝ E _ (g x) (y - x) ≤ f y
  smooth : ∀ x y : E, f y ≤ f x + @inner ℝ E _ (g x) (y - x) + (L / 2) * ‖y - x‖ ^ 2

/-- Forward-step (generalized Krasnosel'skii–Mann / gradient descent) iteration with an
    arbitrary predetermined real stepsize schedule `h : ℕ → ℝ` (allowing arbitrary long
    steps `h_k > 2`, Silver steps, or negative steps):
    `x_{k+1} = x_k - (h_k / L) F(x_k)`. -/
noncomputable def forwardIter {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (F : E → E) (h : ℕ → ℝ) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
    let xk := forwardIter L F h x0 k
    xk - (h k / L) • F xk

/-- Exact minimax optimal worst-case rate `N^N / (N + 1)^(N + 1)` (~ `1 / (e N)`)
    for `N` forward steps on `(1 / L)`-cocoercive operators. -/
noncomputable def cocoRate (N : ℕ) : ℝ :=
  (N : ℝ) ^ N / ((N : ℝ) + 1) ^ (N + 1)

/-- Optimal 3-step symmetric long-step gradient-norm schedule `h = (√2, 2, √2)`
    for `L`-smooth convex functions (reaching the `2 / L` stability boundary at step 2). -/
noncomputable def hGrad3 : ℕ → ℝ
  | 0 => Real.sqrt 2
  | 1 => 2
  | 2 => Real.sqrt 2
  | _ => 1

/-- Immutable target specification (Novelty Breakthrough B):
    All-`N` Quantitative No-Hedging Impossibility & Cyclic-Monotonicity Dichotomy for
    `(1 / L)`-Cocoercive Operators vs. `L`-Smooth Convex Gradients:
    (1) Universal All-`N` Quantitative No-Hedging Lower Bound & Strict Uniqueness of `h ≡ 1`:
        for EVERY horizon `N ≥ 1`, EVERY `L > 0`, `R > 0`, and EVERY predetermined real
        stepsize schedule `h : ℕ → ℝ` (including arbitrarily large long steps, Silver steps,
        and negative steps), there exists a `(1 / L)`-cocoercive linear operator `F : ℂ → ℂ`
        with `F 0 = 0` and `x0 : ℂ` with `‖x0‖ = R` attaining the exact penalized rate
          `‖F(x_N)‖² = (N^N / (N+1)^(N+1)) * (∏_{k=0}^{N-1} (1 + (1 - h_k)² / N)) * L² R²`,
        which is ALWAYS `≥ cocoRate N * L² R²` and STRICTLY GREATER whenever `∃ k < N, h k ≠ 1`.
    (2) Universal All-`N` Matching Upper Bound at Constant Unit Stepsize `h ≡ 1`:
        on EVERY real inner product space `E`, EVERY `(1 / L)`-cocoercive operator `F` with
        zero `x*`, and EVERY `N ≥ 1`, constant `h_k ≡ 1` achieves exact tightness
          `‖F(x_N)‖² ≤ cocoRate N * L² ‖x_0 - x*‖²`
        via an exact all-`N` closed-form telescoping potential.
    (3) Unconditional Baillon–Haddad Embedding: every gradient `g` of an `L`-smooth convex
        function `f` on any real inner product space `E` is `(1 / L)`-cocoercive.
    (4) Sharp Cyclic-Monotonicity Separation Witness at `N = 3`:
        for `L`-smooth convex functions (cyclically monotone `(1 / L)`-cocoercive gradients),
        the long-step schedule `h = (√2, 2, √2)` achieves
          `‖g(x_3)‖² ≤ (3 - 2√2)² L² ‖x_0 - x*‖²`
        via an exact rank-1 `ℚ(√2)` PEP Gram certificate `(3 - 2√2)² ‖L(x_3 - x*) - g_3‖²`,
        strictly beating the universal cocoercive lower bound `27 / 256` by more than `3.5×`
        (`(35 / 10) * (3 - 2√2)² < cocoRate 3`). -/
def pep_cocoercive_no_hedging_dichotomy : Prop :=
  (∀ (N : ℕ) (_hN : 1 ≤ N) (L R : ℝ) (_hL : 0 < L) (_hR : 0 < R) (h : ℕ → ℝ),
      ∃ (F : ℂ → ℂ) (x0 : ℂ),
        CocoerciveOn L F ∧
        F 0 = 0 ∧
        ‖x0‖ = R ∧
        ‖F (forwardIter L F h x0 N)‖ ^ 2 =
          cocoRate N * (∏ k ∈ Finset.range N, (1 + (1 - h k) ^ 2 / (N : ℝ))) * L ^ 2 * R ^ 2 ∧
        cocoRate N * L ^ 2 * R ^ 2 ≤ ‖F (forwardIter L F h x0 N)‖ ^ 2 ∧
        ((∃ k : ℕ, k < N ∧ h k ≠ 1) →
          cocoRate N * L ^ 2 * R ^ 2 < ‖F (forwardIter L F h x0 N)‖ ^ 2)) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (N : ℕ) (_hN : 1 ≤ N) (L : ℝ) (F : E → E) (_hF : CocoerciveOn L F)
      (x0 xStar : E) (_hzero : F xStar = 0),
      ‖F (forwardIter L F (fun _ => 1) x0 N)‖ ^ 2 ≤ cocoRate N * L ^ 2 * ‖x0 - xStar‖ ^ 2) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (L : ℝ) (f : E → ℝ) (g : E → E), SmoothConvexOn L f g → CocoerciveOn L g) ∧
  ((∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (L : ℝ) (f : E → ℝ) (g : E → E) (_hf : SmoothConvexOn L f g)
      (x0 xStar : E) (_hmin : g xStar = 0),
      ‖g (forwardIter L g hGrad3 x0 3)‖ ^ 2 ≤
        (3 - 2 * Real.sqrt 2) ^ 2 * L ^ 2 * ‖x0 - xStar‖ ^ 2) ∧
   ((35 / 10 : ℝ) * (3 - 2 * Real.sqrt 2) ^ 2 < cocoRate 3))

end Challenge
