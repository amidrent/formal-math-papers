"""Exact certificate checks and finite-horizon cross-checks, independent of Lean."""
from decimal import Decimal as D, localcontext
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from math import prod

if not __debug__:
    raise RuntimeError("Run without Python optimization so assertions are enabled")


def extragradient():
    # At N = 3 the rate solves 9p² - 25p + 9 = 0. Work in Q[√301].
    a, b = Q(25, 18), -Q(1, 18)
    assert 9 * (a*a + 301*b*b) - 25*a + 9 == 0 and 18*a*b == 25*b
    assert 17**2 < 301 < 18**2  # selects the smaller root
    # In Q[g]/(g³+g²-1), 1-g²+g⁴ = g. Thus three skew steps give g³.
    # Isolate g and separate its cube from P(3) with rational endpoints.
    lo, hi = Q(75487, 100000), Q(75488, 100000)
    assert lo**3 + lo**2 < 1 < hi**3 + hi**2 and 2*lo**2 > 1
    assert (25 - 18*lo**3)**2 < 301 and hi**3 < Q(4, 7)
    # Reduce the skew multiplier cubed modulo the defining cubic.
    coeff = [1]
    for _ in range(3):
        out = [0]*(len(coeff)+4)
        for i, term in enumerate(coeff):
            out[i] += term
            out[i+2] -= term
            out[i+4] += term
        coeff = out
    while len(coeff) > 3:
        t = coeff.pop()
        coeff[-1] -= t
        coeff[-3] += t
    assert coeff == [1, 0, -1]
    # Numerically iterate the rationalized root and the planar EG map separately.
    with localcontext() as ctx:
        ctx.prec = 60
        p = x = D(1)
        y = D(0)
        for n in range(1, 1001):
            prev = p
            if n <= 2:
                p, u = 3*p/4, D("0.5")
            else:
                p = 2*p / (1+p+((1-p)*(1+3*p)).sqrt())
                u = 1-p
                assert abs(1/p - 1/prev - u) < D("1e-54")
            g = u.sqrt()
            x, y = (1-u)*x + g*y, (1-u)*y - g*x
            assert abs(x*x + y*y - p) < D("1e-54")
            assert p < min(D(4)/(3*n), D(4)/(n+4))
            if n == 3:
                assert abs(p - (25-D(301).sqrt())/18) < D("1e-58")
        print(f"EG passed · N = 1…1000 · final N P(N) = {n*p:.8f}")


def rotations():
    # λ = (1 + i√N)/(N+1). Store x + i√N y as two rationals.
    for n in range(1, 17):
        for steps in ([1]*n, [0]+[1]*(n-1), [Q((-1)**k*(k+3), 2) for k in range(n)]):
            x, y = Q(1), Q(0)
            for h in steps:
                b = Q(h, n+1)
                x, y = (1-b)*x + n*b*y, (1-b)*y - b*x
            residual = (x*x+n*y*y)/(n+1)
            floor = Q(n**n, (n+1)**(n+1))
            assert residual == floor * prod(1+Q((1-h)**2, n) for h in steps)
            assert (residual == floor) == all(h == 1 for h in steps)
            assert residual >= floor
    assert Q(3**3, 4**4) == Q(27, 256)
    # Ratio = 27(17+12√2)/256. Both endpoints follow by squaring.
    lower, upper = [(v*256/27-17)/12 for v in (Q(358, 100), Q(3583, 1000))]
    assert 0 < lower < upper and lower**2 < 2 < upper**2
    print("Cocoercivity passed · 48 planar trajectories · 3.58 < ratio < 3.583")


def gram():
    # Evaluate the degree-two identity on a polarization basis. Each evaluation
    # is a cubic in r. Interpolate its two remainder coefficients mod r² - 2.
    def gap(r, v):
        d, *rest = v
        g, f = rest[:4]+[0], rest[4:]+[0]
        x = [d, d-r*g[0], d-r*g[0]-2*g[1], d-r*(g[0]+g[2])-2*g[1], 0]
        weights = {(0, 1): 1+r, (1, 0): 1, (1, 2): 2+r, (1, 3): 1+r,
                   (2, 3): 7+5*r, (3, 1): 1+r, (3, 2): 5+3*r, (3, 4): 3+2*r,
                   (4, 0): r, (4, 1): 2, (4, 2): r, (4, 3): 1}
        total = sum(w*(2*(f[i]-f[j]-g[j]*(x[i]-x[j]))-(g[i]-g[j])**2)
                    for (i, j), w in weights.items())
        return total + (x[3]-g[3])**2 - d*d + (17+12*r)*g[3]**2

    for i, j in combinations_with_replacement(range(9), 2):
        v = [int(k in (i, j)) for k in range(9)]
        z, pos, neg, two = (gap(r, v) for r in (0, 1, -1, 2))
        # Constant and linear remainder of a + b*r + c*r² + d*r³.
        c = Q(pos+neg, 2)-z
        bd = Q(pos-neg, 2)
        cubic = (two-z-4*c-2*bd)/6
        assert z+2*c == bd+cubic == 0
    print("Gradient certificate passed · all 45 basis tests · zero remainder")


if __name__ == "__main__":
    extragradient()
    rotations()
    gram()
