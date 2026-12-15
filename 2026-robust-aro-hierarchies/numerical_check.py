"""Small exact witnesses for all five results. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod

if not __debug__:
    raise RuntimeError("Run without Python optimization so assertions are enabled")


def psd(matrix):
    """Exact symmetric elimination, including singular moment matrices."""
    while matrix:
        pivot, *row = matrix[0]
        assert pivot >= 0
        if pivot == 0:
            assert not any(row)
            matrix = [r[1:] for r in matrix[1:]]
        else:
            matrix = [[x - a*b/pivot for x, b in zip(r[1:], row)]
                      for r, a in zip(matrix[1:], row)]


def hierarchies():
    for n in range(4, 9):
        for k in range(n-1):
            # SA dual functional supported on zero and unit vectors.
            p, beta = Q(2, n+k), Q(n+k, 2*n)
            assert beta*p == Q(1, n)
            assert min(1-j*p for j in range(k+2)) >= 0
            assert min(2-(n+j)*p for j in range(k+1)) == 0
            assert 1 < 1+(1-beta) == Q(3*n-k, 2*n)
        # Boolean moments at fractional Hamming weight 3/2.
        m = [Q(1)]
        for i in range(4):
            m.append(m[-1]*(Q(3, 2)-i)/(n-i))
        basis = [set(s) for k in range(3) for s in combinations(range(n), k)]
        psd([[m[len(a | b)] for a in basis] for b in basis])
        for j in range(3):
            assert (2-j)*m[j]-(n-j)*m[j+1] == m[j]/2
        # Average of 2/3 point mass at e_i and 1/3 on pairs containing i.
        assert [Q(8, 9)*m[i]+Q(i == 0, 9) for i in range(3)] == [
            1, Q(4, 3*n), Q(2, 3*n*(n-1))]
        for weight in range(n+1):
            # Test the level-three SOS identity on the entire Boolean cube.
            y = 1-weight+comb(weight, 2)
            assert y == Q(2-weight, 2)*(weight-1)**2 + 3*comb(weight, 3)
            if weight <= 2:
                bound = int(weight > 0)
                assert y >= max(0, 1-weight) and y+bound <= 1
                assert 1-Q(weight, 2)+bound <= Q(3, 2)
                assert Q(4, 9)*(weight-Q(3, 2))**2+bound <= Q(10, 9)
    print("Hierarchy passed · SA dual · PSD moments · Las₂ = 10/9, Las₃ = 1")


def inventory(t, c, h):
    # Build an optimal affine policy in raw demand coordinates.
    den = c+(t-1)*h
    value = 2*c+h*(t-1)+Q(h*(c-h)*(t-3), den)
    if t >= 4:
        assert 2*c+h*(t-1) < value < c+h*t+2*(c-h)

    def r(d):
        return Q((c-h)*(c+2*h), (c+d*h)*(c+(d+1)*h))

    a = [1, 0, r(t-2)] + [r(t-i)-r(t-i+1) for i in range(3, t)]
    if t >= 5:
        a[2] = Q((c-h)*(c+2*h), (c+(t-3)*h)*den)
        a[3], a[4] = 0, r(t-4)-a[2]
    slopes = [[], [1], [-a[2], 1-a[2]]]
    for i in range(3, t):
        row = [Q(-a[i], 2)]*(i-1) + [1-r(t-i)]
        if t >= 5 and i == 3:
            row = [0, 0, 1-a[2]]
        if t >= 5 and i == 4:
            row = [-a[4]/3, -a[4]/3, -2*a[4]/3, 1-r(t-4)]
        slopes.append(row)
    assert sum(bool(x) for row in slopes for x in row) == comb(t, 2)-2*(t >= 5)
    for k in range(3):
        for demand in combinations(range(t), k):
            stock = orders = carry = 0
            for i, row in enumerate(slopes):
                order = a[i]+sum(row[j] for j in demand if j < i)
                orders += order
                stock += order - int(i in demand)
                assert min(order, stock) >= 0
                carry += stock
            assert c*orders+h*carry == value-h*(t-1 in demand)
    if t == 3:
        return
    # Check coefficients of the dual identity on a basis of ALL affine rules.
    # The path 0,2,...,m,1 has endpoint degrees 1,1 and internal degrees 2.
    def edges(m):
        path = [0, *range(2, m+1), 1]
        return list(zip(path, path[1:]))

    a = [0]*t
    b = [[0]*i for i in range(t)]
    w = [c+(t-i)*h for i in range(t)]
    mu = Q(h, den)
    last = Q(c+2*h, den)
    assert (t-3)*mu+last == 1

    def order(i, demand):
        return a[i]+sum(b[i][j] for j in demand if j < i)

    def cost(demand):
        return sum(w[i]*order(i, demand) for i in range(t))-sum(h*(t-j) for j in demand)

    def residual():
        lhs = mu*sum(cost(e) for e in edges(t-3))+last*cost([t-2])
        beta = mu*w[2]
        rhs = value+(h+beta)*(a[0]-1)+beta*a[1]+h*mu*(sum(a[:2])+b[1][0]-2)
        rhs += beta*(2*sum(a[:3])+b[1][0]+sum(b[2])-4)
        for i in range(3, t):
            marginal = last if i == t-1 else 2*mu
            rhs += w[i]*marginal*(sum(a[:i+1])+b[i][i-1]-2)
            rhs += w[i]*mu*sum(order(i, e) for e in edges(i-2))
        return lhs-rhs

    assert residual() == 0
    for row in [a, *b]:
        for j in range(len(row)):
            row[j] = 1
            assert residual() == 0
            row[j] = 0


def geometry():
    # The endpoints at a fixed t force u=t, while the midpoint with w=t forces u=0.
    for t in [Q(1), Q(1, 8), Q(1, 1024)]:
        forced = []
        for x, w in [(-t, 0), (0, t), (t, 0)]:
            assert abs(x) == t-w
            forced.append(t-w)
        assert forced[0]+forced[2] != 2*forced[1]
    for d in range(2, 8):
        vertices = list(product((-1, 1), repeat=d))
        costs = []
        for x in vertices:
            u = 2-max(0, sum(x)-(d-2))
            assert all(1 <= u+xi <= 3 for xi in x)
            costs.append(d*u+sum(x)+d)
        assert max(costs) == 4*d-2
        assert sum(prod(x)*max(0, sum(x)-(d-2)) for x in vertices) == 2
        for i in range(d):
            assert sum(prod(x)*max(0, sum(x)-x[i]) for x in vertices) == 0
    for drift, p, r, s, f in product(range(4), repeat=5):
        causal = max(0, max(0, drift-p)+r-s)+f
        prefix = max(0, drift+r-p-s)+f
        assert causal-prefix == min(max(0, r-s), max(0, p-drift))
    print("Geometry passed · apex obstruction · parity · 1024 modal gap tests")


def regret(modes, q):
    # Check the two-state SOS factorization as an identity of quadratic forms.
    t = len(modes)
    gains = [prod(modes[i+1:]) for i in range(t)]
    total = sum(a*a for a in gains)
    suffix = [sum(a*a for a in gains[i:]) for i in range(t+1)]
    scale = 1+q*total
    gamma = max(q*q*(total-sn)*s/(scale*(1+q*sn)) for s, sn in zip(suffix, suffix[1:]))
    if all(a == 1 for a in modes):
        assert (gamma == q*q*t/scale) == (q*t >= t-2)
    if t == 2:
        assert gamma == q*q*total/scale*max(1, modes[1]**2/(1+q))

    def delta(s):
        return gamma*scale*(1+q*s)-q*q*s*(total-s)

    for i, j in combinations_with_replacement(range(t), 2):
        x = y = effort = sos = 0
        weights = []
        for k, a in enumerate(gains):
            w = int(k in (i, j))
            s, sn = suffix[k:k+2]
            u = -a*q*((gamma*scale+q*s)*x-q*s*y)/delta(s)
            weight = gamma*(gamma*scale*(1+q*sn)-q*q*(total-sn)*s)/(delta(sn)*delta(s)**2)
            weights.append(weight)
            sos += weight*(-delta(s)*w+a*q*(scale*x-(1+q*s)*y))**2
            x += a*(u+w)
            y += a*w
            effort += u*u
        assert min(weights) == 0
        assert gamma*len({i, j})-(effort+q*x*x-q*y*y/scale) == sos


if __name__ == "__main__":
    hierarchies()
    for horizon in range(3, 10):
        inventory(horizon, 5, 2)
    print("Inventory passed · T = 3…9 · sharp support · primal and dual residuals zero")
    geometry()
    for sequence in ([1], [1, 1], [1, 3], [1]*4, [2, -1, 0, 3, -2]):
        for penalty in (Q(1, 4), Q(1, 2), Q(2)):
            regret(sequence, penalty)
    print("Regret passed · 15 systems · exact SOS residuals zero")
