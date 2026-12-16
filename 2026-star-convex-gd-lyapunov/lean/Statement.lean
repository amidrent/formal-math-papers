import StarConvex.Solution.Main

/-! The proposition below is the complete five-part conjunction (Theorems A1--A5)
in `StarConvex/Challenge.lean`. Go to definition on `star_convex_gd_variational_breakthrough`
to inspect every quantifier and hypothesis. -/
namespace Statements

export Challenge (SmoothStarConvexOn gdIterate scIncAccum scIncStep scFastStep)

-- Theorems A1--A5: L-smooth star-convex gradient descent on arbitrary real inner product spaces.
-- (A1) Unit-step GD, elementary descent lemma: 2^(5/3) > 3.174.
-- (A2) Unit-step GD, THG midpoint smoothness: 2 * (8/3)^(3/5) > 3.602.
-- (A3) Exact zero-slack all-N increasing schedule h_k^* = 2 A_k / (A_k + 1) -> 2^-, 2 A_{N-1} ~ 4 N.
-- (A4) 6-step unit warmup + h = 7/4 schedule: (7/2) * 16^(1/15) > 4.21 > 4.
-- (A5) Explicit 1D C^{1,1} nonconvex star-convex witness: f(x_1) - f(0) = (41/200) L R^2 > (1/6) L R^2.
theorem variationalStarConvexGD : Challenge.star_convex_gd_variational_breakthrough :=
  Solution.Main.star_convex_gd_variational_breakthrough

end Statements
