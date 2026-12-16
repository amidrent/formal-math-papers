import StarConvex.Challenge
import StarConvex.Solution.MasterVariational
import StarConvex.Solution.LyapunovProofs
import StarConvex.Solution.NonconvexWitness

namespace Solution.Main

open Challenge Solution.MasterVariational Solution.LyapunovProofs Solution.NonconvexWitness

/-- Main target theorem matching `Challenge.star_convex_gd_variational_breakthrough`
    with zero statement drift and zero `sorry`. -/
theorem star_convex_gd_variational_breakthrough :
    Challenge.star_convex_gd_variational_breakthrough := by
  refine ⟨⟨?_, const_A1_gt⟩, ⟨?_, const_A2_gt⟩, ⟨?_, scIncStep_bounds, theorem_A3_asymp⟩,
    ⟨?_, const_A4_gt⟩, nonconvex_star_convex_separation⟩
  · intro E _ _ N hN L f g xStar hf x0
    exact theorem_A1 N hN L f g xStar hf x0
  · intro E _ _ N hN L f g xStar hf x0
    exact theorem_A2 N hN L f g xStar hf x0
  · intro E _ _ N hN L f g xStar hf x0
    exact theorem_A3_upper N hN L f g xStar hf x0
  · intro E _ _ N hN L f g xStar hf x0
    exact theorem_A4 N hN L f g xStar hf x0

end Solution.Main
