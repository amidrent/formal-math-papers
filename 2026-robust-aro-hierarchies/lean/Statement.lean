import Robust.Hierarchy.Solution.Solution
import Robust.P6.Solution.Solution
import Robust.P5.Solution.Solution
import Robust.Lifting.Solution.Solution
import Robust.Regret.Solution.Solution

/-! Each type below is the entire proposition in the corresponding Challenge file.
The exports point to the original definitions. No model or hypothesis is copied. -/
namespace Statements

-- Theorem 3.2. Continuous ARO and LDR, then Boolean vertex certificates.
export Challenge (budgetedPolytope budgetedVertices lpN2FeasibleAt aroLevelsN2
  ldrLevelsN2 evalPoly mulPoly hasDegLe elemSym singleVar budgetSlack yQuadExact
  saAtom InSACone saLevelsN2 saOptValue InLasCone lasLevelsN2)

theorem hierarchy : Challenge.sherali_adams_lasserre_budgeted_aro :=
  Solution.sherali_adams_lasserre_budgeted_aro

-- Theorem 4.1. Budget two, T ≥ 3, 0 < h < c. Sharp support in raw coordinates.
export AroProofs.P6 (Adm Feasible J affine support Levels Worst)
export Challenge (DenseLDR denseLdrValue minOptimalSupport)

theorem inventory : Challenge.p6_budget_coupled_ldr_quadratic_sparsity :=
  Solution.p6_budget_coupled_ldr_quadratic_sparsity

-- Theorem 5.1. Joint-simplex gluing and a three-constraint counterexample.
export Challenge (p5Tetrahedron p5TetraOrigin p5TetraVertPos p5TetraVertNeg)

theorem gluing : Challenge.p5_tetrahedron_collapse_and_fiber_gluing :=
  Solution.p5_tetrahedron_collapse_and_fiber_gluing

-- Theorems 6.1, 6.4 and Benchmark 6.2. Parity, knots and diagonal dynamics.
export Challenge (bridgeRank1Data OrderLtFunction SparseDictionary bridgeOk
  bridgeCost fullSumDict parabolaOk parabolaCost parabolaUniformDict BlockBoxOK
  multiStagePrefixState multiStageTerminal weightedL1Cost openLoopLevelsND
  causalMinimaxLevelsND prefixMaximinLevelsND fullMaximinLevelsND
  terminalDrift prefixGainSum suffixGainSum)

theorem lifting : Challenge.p7_o8_causal_lifting_collapse_and_multistage_gap :=
  Solution.p7_o8_causal_lifting_collapse_and_multistage_gap

-- Theorem 7.1. Universal causal lower bound, SOS attainment, linear feedback boundary.
export Challenge (switchedState switchedCost clairvoyantOptCost StrictlyCausal
  modeGain prefixEnergy suffixEnergy totalEnergy bottleneckRegret minimaxDynamicRegret
  markovState markovPolicy lqrPolicy2)

theorem regret : Challenge.sos_sdp_switched_linear_dynamic_regret :=
  Solution.sos_sdp_switched_linear_dynamic_regret

end Statements
