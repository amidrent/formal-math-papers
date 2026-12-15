import Robust.P6.Challenge
import Robust.P6.Solution.PrimalPolicy
import Robust.P6.Solution.DualCertificate
import Robust.P6.Solution.QuadraticSparsity

/-!
# Target Proof Assembly for Track 1 Discovery 2 (P6)

Assembles the primal telescoping & minimal-support LDR policies (`PrimalPolicy`),
the zero-residual parametric dual certificate (`DualCertificate`), and the
complementary-slackness quadratic support lower bound (`QuadraticSparsity`)
into the locked `Challenge.p6_budget_coupled_ldr_quadratic_sparsity` specification.
-/

namespace Solution

/-- Verified proof of the locked `Challenge.p6_budget_coupled_ldr_quadratic_sparsity`
theorem establishing the exact dense LDR optimum and `Ω(T²)` quadratic sparsity
breakdown under shared cross-period budget coupling `Γ = 2`. -/
theorem p6_budget_coupled_ldr_quadratic_sparsity :
    Challenge.p6_budget_coupled_ldr_quadratic_sparsity := by
  intro T c h hT hh hc
  obtain ⟨hval, hsep⟩ := Solution.DualCertificate.exact_value_and_separation hT hh hc
  exact ⟨hval, hsep,
    fun a A hf hopt => Solution.QuadraticSparsity.optimal_ldr_quadratic_support_lower hT hh hc hf hopt,
    Solution.PrimalPolicy.exists_sharp_optimal_ldr hT hh hc⟩

end Solution
