"""Standalone Clarabel finite-point PEP-SDP benchmark reproducing Table 2 of the preprint.

Optional dependencies (not required for ./verify.sh or numerical_check.py):
  pip install cvxpy clarabel numpy

Note: Because no global continuous-domain star-convex interpolation theorem is proved
for these finite-point constraints, these numbers are computational relaxation benchmarks
outside the Lean 4 certificate.
"""

from __future__ import annotations

import math
import cvxpy as cp
import numpy as np


def solve_star_convex_pep_sdp(steps: list[float], L: float = 1.0) -> tuple[float, str]:
    """Primal finite-point Gram-SDP relaxation with pairwise THG smoothness,
    star-convexity at x_*, and global minimality f(x_i) >= f(x_*)."""
    N = len(steps)
    dim = N + 2
    G = cp.Variable((dim, dim), symmetric=True)
    f = cp.Variable(N + 1)

    xs = []
    for k in range(N + 1):
        v = np.zeros(dim)
        v[0] = 1.0
        for j in range(k):
            v[1 + j] = -steps[j] / L
        xs.append(v)
    xs.append(np.zeros(dim))  # x_*
    gs = [np.eye(dim)[1 + k] for k in range(N + 1)] + [np.zeros(dim)]

    def f_expr(idx: int):
        return 0.0 if idx == N + 1 else f[idx]

    constraints = [G >> 0, G[0, 0] <= 1.0]
    for i in range(N + 2):
        for j in range(N + 2):
            if i == j:
                continue
            dx = xs[i] - xs[j]
            dg = gs[i] - gs[j]
            sg = gs[i] + gs[j]
            M = (
                -0.25 * (np.outer(sg, dx) + np.outer(dx, sg))
                - (1.0 / (4.0 * L)) * np.outer(dg, dg)
                + (L / 4.0) * np.outer(dx, dx)
            )
            constraints.append(f_expr(i) - f_expr(j) + cp.sum(cp.multiply(M, G)) >= 0)

    for i in range(N + 1):
        M_sc = 0.5 * (np.outer(gs[i], xs[i]) + np.outer(xs[i], gs[i]))
        constraints.append(cp.sum(cp.multiply(M_sc, G)) - f[i] >= 0)
        constraints.append(f[i] >= 0)

    prob = cp.Problem(cp.Maximize(f[N]), constraints)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10, tol_feas=1e-10)
    assert prob.status in (cp.OPTIMAL, cp.OPTIMAL_INACCURATE), f"Clarabel failed: {prob.status}"
    return float(prob.value), str(prob.status)


def silver_steps(N: int) -> list[float]:
    """Altschuler-Parrilo silver stepsize schedule for N = 2^k - 1."""
    rho = 1.0 + math.sqrt(2.0)
    out = []
    for i in range(1, N + 1):
        v, m = 0, i
        while m % 2 == 0:
            v += 1
            m //= 2
        out.append(1.0 + (rho ** (v - 1)))
    return out


def main() -> None:
    print("Clarabel finite-point star-convex PEP-SDP benchmarks (tol=1e-10):")
    print("\n--- Unit-step (h ≡ 1) ---")
    unit_vals = {}
    for N in [1, 2, 3, 5, 8, 10, 15, 20]:
        val, status = solve_star_convex_pep_sdp([1.0] * N)
        unit_vals[N] = 1.0 / val
        print(f"  N={N:2d}: P={val:.6f}  1/P={1.0/val:9.4f}  status={status}")
    slope = (unit_vals[20] - unit_vals[15]) / 5.0
    print(f"  Finite-difference slope [15,20]: {slope:.5f}")

    print("\n--- Shifted-THG increasing schedule (h_k = 2 - 2/(k+2)) ---")
    for N in [1, 2, 3, 5, 8, 10, 15, 20]:
        steps = [2.0 - 2.0 / (k + 2.0) for k in range(N)]
        val, status = solve_star_convex_pep_sdp(steps)
        print(f"  N={N:2d}: P={val:.6f}  1/P={1.0/val:9.4f}  status={status}")

    print("\n--- Altschuler-Parrilo Silver stepsizes (h_k > 2) ---")
    for N in [1, 3, 7, 15]:
        val, status = solve_star_convex_pep_sdp(silver_steps(N))
        print(f"  N={N:2d}: P={val:.6f}  status={status}")


if __name__ == "__main__":
    main()
