import Pep.EG.Challenge
import Pep.EG.Solution.Schedule
import Pep.EG.Solution.Potential
import Pep.EG.Solution.LowerBound

namespace Solution.Main

open Challenge Solution.Schedule Solution.Potential Solution.LowerBound

/-- Main target theorem matching `Challenge.pep_eg_increasing_exact` with zero statement drift:
    certifies the all-`N` increasing-stepsize Extragradient schedule `g_k = egStep k`
    (universal Hilbert-space upper bound, exact 2D skew-symmetric lower bound, exact recurrence
    and `4 / (3 N)` / `1 / N` domination over Gorbunov–Loizou–Gidel 2022), the exact `N = 3`
    closed-form optimum `(25 - √301) / 18`, and the exact `N = 3` plastic-constant constant-stepsize
    theorem (`γ_p³ + γ_p² = 1`, rate `γ_p³ = 1/ψ³`). -/
theorem pep_eg_increasing_exact : Challenge.pep_eg_increasing_exact := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _ N hN L F hF x0 xStar hzero
    exact eg_increasing_upper_bound N hN L F hF x0 xStar hzero
  · intro N hN L R hL hR
    exact eg_increasing_exact_lower_bound N hN L R hL hR
  · refine ⟨?_, ?_, ?_⟩
    · intro k hk
      exact egRate_inv_rec hk
    · intro N hN
      exact egRate_nonasymptotic_domination N hN
    · intro ε hε
      exact egRate_asymp_one ε hε
  · exact egRate_three_exact
  · refine ⟨plastic_reciprocal_exists, ?_⟩
    intro γp hγ0 hγeq
    refine ⟨?_, ?_, ?_⟩
    · intro E _ _ L F hF x0 xStar hzero
      exact eg_plastic_n3_upper_bound hγ0 hγeq L F hF x0 xStar hzero
    · intro L R hL hR
      exact eg_plastic_n3_lower_bound hγ0 hγeq L R hL hR
    · exact eg_plastic_n3_hierarchy hγ0 hγeq

end Solution.Main
