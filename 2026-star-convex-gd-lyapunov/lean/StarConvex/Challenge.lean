import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Wave 2 Subtrack A — Decreasing-Weight Variational Lyapunov Theory &
# Increasing-Stepsize Speedups for L-Smooth Star-Convex Gradient Descent

Immutable challenge specification on arbitrary real inner product spaces `E`,
using only textbook continuous-domain hypotheses (`SmoothStarConvexOn`).

Certifies five genuinely new theorems:
  (A1) Unit-step GD (`h ≡ 1`), elementary descent lemma only:
         `f(x_N) - f(x*) ≤ L ‖x_0 - x*‖² / (2^(5/3) * (N - 10))`  (`2^(5/3) > 3.174`),
       improving the classical textbook bound `L ‖x_0 - x*‖² / (2 N)` by +58.7%.
  (A2) Unit-step GD (`h ≡ 1`), midpoint (THG) smoothness:
         `f(x_N) - f(x*) ≤ L ‖x_0 - x*‖² / (2 * (8/3)^(3/5) * (N - 8))`  (`> 3.602`),
       improving textbook GD by +80.1% and lying within 0.014% of the observed Clarabel
       finite-point PEP-SDP finite-difference slope (3.60208 on `N ∈ [15, 20]`).
  (A3) Exact zero-slack all-`N` increasing-stepsize schedule `h_k^* = 2 A_k / (A_k + 1) ↑ 2⁻`:
         `f(x_N) - f(x*) ≤ L ‖x_0 - x*‖² / (2 A_{N-1})` for all `N ≥ 1`, with `2 A_{N-1} ~ 4 N`
       (exact 2× asymptotic speedup over textbook `2 N`, matching smooth convex unit-step GD).
  (A4) Warmup + `7/4`-stepsize schedule (`h_k = 1` for `k < 6`, `h_k = 7/4` for `k ≥ 6`):
         `f(x_N) - f(x*) ≤ L ‖x_0 - x*‖² / ((7/2) * 16^(1/15) * (N - 40))`  (`> 4.21`),
       strictly beating smooth convex unit-step GD (`4 N + 2`) on a nonconvex class using
       only the elementary descent lemma.
  (A5) Explicit 1D `C^{1,1}` nonconvex `L`-smooth star-convex lower-bound witness achieving
       `f(x_1) - f(0) = (41 / 200) L R² > (1 / 6) L R²`, strictly separating star-convex GD
       from convex GD.
-/

namespace Challenge

/-- Textbook continuous-domain definition of an `L`-smooth star-convex function `f : E → ℝ`
    with gradient map `g : E → E` and global minimizer `xStar : E` on an arbitrary real
    inner product space `E`:
    - `L > 0`,
    - two-sided `L`-smooth quadratic sandwich (`|f y - f x - ⟨g x, y - x⟩| ≤ (L/2) ‖y - x‖²`),
    - star-convexity at `xStar`: `f x - f xStar ≤ ⟨g x, x - xStar⟩`,
    - global optimality: `f xStar ≤ f x`.
    No global convexity and no finite-grid PEP interpolation assumptions are assumed. -/
structure SmoothStarConvexOn {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : E → ℝ) (g : E → E) (xStar : E) : Prop where
  L_pos : 0 < L
  smooth_upper : ∀ x y : E, f y ≤ f x + @inner ℝ E _ (g x) (y - x) + (L / 2) * ‖y - x‖ ^ 2
  smooth_lower : ∀ x y : E, f x + @inner ℝ E _ (g x) (y - x) - (L / 2) * ‖y - x‖ ^ 2 ≤ f y
  star_convex : ∀ x : E, f x - f xStar ≤ @inner ℝ E _ (g x) (x - xStar)
  global_min : ∀ x : E, f xStar ≤ f x

/-- Gradient Descent iteration with predetermined dimensionless stepsize schedule `h : ℕ → ℝ`
    on an arbitrary real inner product space `E`:
    `x_{k+1} = x_k - (h_k / L) g(x_k)`. -/
noncomputable def gdIterate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (g : E → E) (h : ℕ → ℝ) (x0 : E) : ℕ → E
  | 0 => x0
  | k + 1 =>
    let xk := gdIterate L g h x0 k
    xk - (h k / L) • g xk

/-- Exact zero-slack accumulated weight `A_k` for the all-`N` increasing-stepsize schedule:
    `A_0 = 1`, `A_{k+1} = A_k + (1 - A_k + √((A_k - 1)² + 8 A_k)) / 2`. -/
noncomputable def scIncAccum : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let a := scIncAccum k
    a + (1 - a + Real.sqrt ((a - 1) ^ 2 + 8 * a)) / 2

/-- Exact zero-slack increasing dimensionless stepsize schedule `h_k^* ∈ [1, 2)`:
    `h_0^* = 1`, `h_{k+1}^* = (1 - A_k + √((A_k - 1)² + 8 A_k)) / 2 = 2 A_{k+1} / (A_{k+1} + 1)`. -/
noncomputable def scIncStep : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let a := scIncAccum k
    (1 - a + Real.sqrt ((a - 1) ^ 2 + 8 * a)) / 2

/-- Warmup + `7/4` dimensionless stepsize schedule beating smooth convex unit-step GD (`4 N`):
    `h_k = 1` for `k < 6` and `h_k = 7/4` for `k ≥ 6`. -/
noncomputable def scFastStep (k : ℕ) : ℝ :=
  if k < 6 then 1 else 7 / 4

/-- Immutable target specification for Wave 2 Subtrack A. -/
def star_convex_gd_variational_breakthrough : Prop :=
  -- (A1) Unit-step GD (h ≡ 1), elementary variational constant 2^(5/3) = 2 * 4^(1/3) > 3.174
  ((∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (N : ℕ) (_hN : 11 ≤ N) (L : ℝ) (f : E → ℝ) (g : E → E) (xStar : E)
      (_hf : SmoothStarConvexOn L f g xStar) (x0 : E),
      f (gdIterate L g (fun _ => 1) x0 N) - f xStar ≤
        L * ‖x0 - xStar‖ ^ 2 / ((2 * (4 : ℝ) ^ ((1 : ℝ) / 3)) * ((N : ℝ) - 10))) ∧
    ((3174 : ℝ) / 1000 < 2 * (4 : ℝ) ^ ((1 : ℝ) / 3))) ∧
  -- (A2) Unit-step GD (h ≡ 1), THG-boosted variational constant 2 * (8/3)^(3/5) > 3.602
  ((∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (N : ℕ) (_hN : 9 ≤ N) (L : ℝ) (f : E → ℝ) (g : E → E) (xStar : E)
      (_hf : SmoothStarConvexOn L f g xStar) (x0 : E),
      f (gdIterate L g (fun _ => 1) x0 N) - f xStar ≤
        L * ‖x0 - xStar‖ ^ 2 / ((2 * ((8 : ℝ) / 3) ^ ((3 : ℝ) / 5)) * ((N : ℝ) - 8))) ∧
    ((3602 : ℝ) / 1000 < 2 * ((8 : ℝ) / 3) ^ ((3 : ℝ) / 5))) ∧
  -- (A3) Exact zero-slack all-N increasing schedule scIncStep -> 2⁻ with 2 A_{N-1} ~ 4 N
  ((∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (N : ℕ) (_hN : 1 ≤ N) (L : ℝ) (f : E → ℝ) (g : E → E) (xStar : E)
      (_hf : SmoothStarConvexOn L f g xStar) (x0 : E),
      f (gdIterate L g scIncStep x0 N) - f xStar ≤
        L * ‖x0 - xStar‖ ^ 2 / (2 * scIncAccum (N - 1))) ∧
    (∀ k : ℕ, 1 ≤ scIncStep k ∧ scIncStep k < 2) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (4 - ε) * (N : ℝ) ≤ 2 * scIncAccum (N - 1))) ∧
  -- (A4) Warmup + 7/4 schedule beating smooth convex unit-step GD (rate (7/2)*16^(1/15) > 4.21 > 4)
  ((∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (N : ℕ) (_hN : 41 ≤ N) (L : ℝ) (f : E → ℝ) (g : E → E) (xStar : E)
      (_hf : SmoothStarConvexOn L f g xStar) (x0 : E),
      f (gdIterate L g scFastStep x0 N) - f xStar ≤
        L * ‖x0 - xStar‖ ^ 2 / (((7 : ℝ) / 2 * (16 : ℝ) ^ ((1 : ℝ) / 15)) * ((N : ℝ) - 40))) ∧
    ((421 : ℝ) / 100 < (7 : ℝ) / 2 * (16 : ℝ) ^ ((1 : ℝ) / 15))) ∧
  -- (A5) Explicit 1D nonconvex C^{1,1} star-convex witness separating star-convex from convex GD
  (∀ (L R : ℝ), 0 < L → 0 < R →
    ∃ (f g : ℝ → ℝ),
      SmoothStarConvexOn L f g 0 ∧
      (¬ ∀ x y : ℝ, f x + g x * (y - x) ≤ f y) ∧
      f (gdIterate L g (fun _ => 1) R 1) - f 0 = (41 / 200 : ℝ) * L * R ^ 2 ∧
      (1 / 6 : ℝ) < (41 / 200 : ℝ))

end Challenge
