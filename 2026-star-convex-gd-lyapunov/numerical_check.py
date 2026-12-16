"""Exact certificate checks and high-precision cross-checks for L-smooth star-convex GD."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
import math

if not __debug__:
    raise RuntimeError("Run without Python optimization so assertions are enabled")


def check_constants_and_ode():
    # Exact algebraic constants for Theorems A1, A2, A4:
    # A1: 2 * 4^(1/3) > 3.174  <=>  (3174/2000)^3 < 4
    assert Q(3174, 2000) ** 3 < 4 < Q(3175, 2000) ** 3
    # A2: 2 * (8/3)^(3/5) > 3.602  <=>  (3602/2000)^5 < (8/3)^3
    assert Q(3602, 2000) ** 5 < Q(8, 3) ** 3 < Q(3603, 2000) ** 5
    # A4: (7/2) * 16^(1/15) > 4.21  <=>  (421/350)^15 < 16
    assert Q(421, 350) ** 15 < 16 < Q(4211, 3500) ** 15

    # Verify discrete Master Variational MVT induction bound recA(kappa, N, N) >= (N - c) * (4/kappa)^(kappa/(4-kappa))
    for kappa, c, n_min, label in [
        (1.0, 10, 11, "A1 (kappa=1)"),
        (1.5, 8, 9, "A2 (kappa=3/2)"),
        (0.25, 34, 35, "A4 Phase 2 (kappa=1/4)"),
    ]:
        m = (4.0 - 2.0 * kappa) / (4.0 - kappa)
        target_amp = (4.0 / kappa) ** (kappa / (4.0 - kappa))

        def W_var(s):
            z = 4.0 - (4.0 - kappa) * s
            return (4.0 ** (2.0 - m) / (4.0 - kappa)) * (z ** (m - 1.0) - kappa * z ** (m - 2.0))

        def a_var(s):
            z = 4.0 - (4.0 - kappa) * s
            return (4.0 ** (1.0 - m) / (4.0 - kappa)) * (4.0 * z ** (m - 1.0) - z ** m)

        assert abs(W_var(0.0) - 1.0) < 1e-14 and abs(W_var(1.0)) < 1e-14
        assert abs(a_var(0.0)) < 1e-14 and abs(a_var(1.0) - target_amp) < 1e-13

        for N in (n_min, n_min + 5, 50, 100, 200):
            A = 0.0
            for k in range(N):
                w_k = W_var(k / N)
                w_next = W_var((k + 1) / N)
                assert w_k >= w_next - 1e-15
                A = A + w_next + math.sqrt(max(0.0, kappa * (w_k - w_next) * A))
                assert A >= (N - c) * a_var((k + 1) / N) - 1e-11
            assert A >= (N - c) * target_amp - 1e-11
        print(f"MasterVariational passed · {label} · amp={target_amp:.6f}")


def check_increasing_schedule_a3():
    # High-precision verification of Theorem A3:
    # A_0 = 1, h_{k+1}^* = (1 - A_k + sqrt((A_k - 1)^2 + 8 A_k)) / 2, A_{k+1} = A_k + h_{k+1}^*
    with localcontext() as ctx:
        ctx.prec = 60
        A = D(1)
        h = D(1)
        assert A * (2 - h) == h
        for k in range(1, 1001):
            h = (D(1) - A + ((A - D(1)) ** 2 + D(8) * A).sqrt()) / D(2)
            A = A + h
            assert D(1) <= h < D(2)
            assert abs(A * (D(2) - h) - h) < D("1e-52")
            assert abs(h - (D(2) * A) / (A + D(1))) < D("1e-52")
        ratio = (D(2) * A) / D(1001)
        assert D("3.98") < ratio < D("4.00")
        print(f"Theorem A3 passed · N=1..1001 · h_1000={h:.8f} · 2 A_{{N-1}} / N = {ratio:.6f}")


def check_nonconvex_witness_a5():
    # Exact rational verification of Theorem A5 1D C^{1,1} witness on unit scale L = R = 1:
    # g_unit(t) = t on [0, 1/2], 1 - t on [1/2, 7/10], 3/10 on [7/10, inf), odd extension.
    def g_pos(t: Q) -> Q:
        if t <= Q(1, 2):
            return t
        if t <= Q(7, 10):
            return 1 - t
        return Q(3, 10)

    def f_pos(t: Q) -> Q:
        if t <= Q(1, 2):
            return t * t / 2
        if t <= Q(7, 10):
            return Q(1, 8) + (t - Q(1, 2)) - (t * t - Q(1, 4)) / 2
        return Q(41, 200) + Q(3, 10) * (t - Q(7, 10))

    def g(x: Q) -> Q:
        return g_pos(x) if x >= 0 else -g_pos(-x)

    def f(x: Q) -> Q:
        return f_pos(abs(x))

    # Continuity at breakpoints
    assert f_pos(Q(1, 2)) == Q(1, 8)
    assert f_pos(Q(7, 10)) == Q(41, 200)
    assert g(Q(1)) == Q(3, 10)

    # Exact 1-step unit GD landing from x_0 = 1: x_1 = 1 - 3/10 = 7/10, f(x_1) - f(0) = 41/200 > 1/6
    x1 = Q(1) - g(Q(1))
    assert x1 == Q(7, 10)
    assert f(x1) - f(Q(0)) == Q(41, 200), f"got {f(x1)}"
    assert Q(1, 6) < Q(41, 200)

    # Strict nonconvexity between a = 1/2 and b = 7/10:
    assert f(Q(7, 10)) < f(Q(1, 2)) + g(Q(1, 2)) * (Q(7, 10) - Q(1, 2))

    # Dense rational grid check of two-sided L-smoothness sandwich & star-convexity
    grid = [Q(i, 20) for i in range(-30, 31)]
    for x in grid:
        assert f(x) >= 0
        assert f(x) - f(Q(0)) <= g(x) * x
        for y in grid:
            rem = f(y) - f(x) - g(x) * (y - x)
            bound = (y - x) ** 2 / 2
            assert -bound <= rem <= bound
    print("Theorem A5 witness passed · exact 41/200 > 1/6 · 3,721 rational sandwich pairs")


if __name__ == "__main__":
    check_constants_and_ode()
    check_increasing_schedule_a3()
    check_nonconvex_witness_a5()
