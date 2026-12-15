import Pep.EG.Solution.Main
import Pep.Coco.Solution.Main

/-! The propositions below are the complete conjunctions in the two Challenge files.
Go to definition on either proposition to see all quantifiers and hypotheses. -/
namespace Statements

-- Theorem 3.2. Monotone Lipschitz operators on real inner product spaces.
-- Exact squared residual, planar attainment, reciprocal recurrence, N = 3 constants.
export Challenge (MonotoneLipschitzOn egRate egStepSq egStep egIterate)

theorem increasingEG : Challenge.pep_eg_increasing_exact :=
  Solution.Main.pep_eg_increasing_exact

-- Theorem 4.2. Predetermined real steps, N ≥ 1 and positive radius for the lower bound.
-- Unit-step upper bound, strict penalty, gradient embedding and three-step witness.
export Challenge (CocoerciveOn SmoothConvexOn forwardIter cocoRate hGrad3)

theorem noHedging : Challenge.pep_cocoercive_no_hedging_dichotomy :=
  Solution.Main.pep_cocoercive_no_hedging_dichotomy

-- Two consequences used in the figures. The locked propositions above give
-- the eventual upper estimate and the weaker numerical separation of 3.5.
theorem scaledEG (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 < (n : ℝ) * egRate n ∧ (n : ℝ) * egRate n < 1 + ε := by
  obtain ⟨N, hN⟩ := Solution.Schedule.egRate_asymp_one ε hε
  refine ⟨max 2 N, fun n hn => ⟨?_, hN n (le_trans (le_max_right _ _) hn)⟩⟩
  apply (div_lt_iff₀ (Solution.Schedule.egRate_pos n)).mp
  have h : 2 ≤ n := le_trans (le_max_left _ _) hn
  clear hn
  induction n, h using Nat.le_induction with
  | base => norm_num [Challenge.egRate]
  | succ k hk ih =>
    rw [Solution.Schedule.egRate_inv_rec hk, Nat.cast_succ]
    linarith [Solution.Schedule.egRate_pos (k + 1)]

theorem separation358 :
    (358 / 100 : ℝ) * (3 - 2 * Real.sqrt 2) ^ 2 < cocoRate 3 := by
  have h : (1414213 / 1000000 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1414213 / 1000000 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  norm_num [Challenge.cocoRate]
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Statements
