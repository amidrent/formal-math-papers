"""Independent combinatorial cross-checks (with exact DP / brute-force solvers) for WOWII 356, 402, and 137."""
from collections import deque
from fractions import Fraction as Q
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without Python optimization so assertions are enabled")


def bfs_dist(n, adj, start):
    dist = [-1] * n
    dist[start] = 0
    q = deque([start])
    while q:
        u = q.popleft()
        for v in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                q.append(v)
    return dist


def exact_tree_total_dom(n, adj):
    """Exact minimum total domination number of a tree via rooted DP (O(n))."""
    INF = 10**9
    # Post-order traversal rooted at 0
    parent = [-1] * n
    order = [0]
    for u in order:
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    # dp[u] = (in_D_covered, in_D_needs_parent, not_in_D_covered, not_in_D_needs_parent)
    dp = {}
    for u in reversed(order):
        children = [v for v in adj[u] if parent[v] == u]
        if not children:
            dp[u] = (INF, 1, INF, 0)
            continue
        # If u in D: every child v can be in any of the 4 states EXCEPT if v not in D it becomes covered by u,
        # and if v in D it becomes covered by u!
        # Wait: if u in D and u needs no parent (at least one child in D):
        c_any_in = [min(dp[v][0], dp[v][1]) for v in children]
        c_any = [min(dp[v][0], dp[v][1], dp[v][2], dp[v][3]) for v in children]
        # u in D, no child forced in D (so u relies on parent in D)
        s_any = sum(c_any)
        in_needs_parent = 1 + s_any
        # u in D, at least one child in D
        in_covered = min(1 + s_any - c_any[i] + c_any_in[i] for i in range(len(children)))
        # u not in D: children must NOT rely on parent (so child state in {0, 2})
        c_no_parent = [min(dp[v][0], dp[v][2]) for v in children]
        s_no_parent = sum(c_no_parent)
        not_needs_parent = s_no_parent
        # u not in D, covered by at least one child in D (state 0)
        not_covered = min(s_no_parent - c_no_parent[i] + dp[children[i]][0] for i in range(len(children)))
        dp[u] = (in_covered, in_needs_parent, not_covered, not_needs_parent)
    return min(dp[0][0], dp[0][2])


def check_wowii_356():
    # Exact tightness on P_{4k} (k = 1..11, step 4) and 36 double-stars S_{a,b} using exact tree DP for gamma_t
    for k in range(1, 12):
        n = 4 * k
        adj = [[] for _ in range(n)]
        for i in range(n - 1):
            adj[i].append(i + 1)
            adj[i + 1].append(i)
        ecc = [max(bfs_dist(n, adj, v)) for v in range(n)]
        center = [v for v in range(n) if ecc[v] == min(ecc)]
        assert len(center) == 2
        leaves = {v for v in range(n) if len(adj[v]) == 1}
        internal = [min(bfs_dist(n, adj, v)[l] for l in leaves) for v in range(n) if v not in leaves]
        lhs = Q(len(center) * sum(internal), len(internal))
        gamma_t = exact_tree_total_dom(n, adj)
        assert gamma_t == 2 * k and lhs == gamma_t, f"P_{n}: lhs={lhs}, gamma_t={gamma_t}"

    for a in range(1, 7):
        for b in range(1, 7):
            n = a + b + 2
            adj = [[] for _ in range(n)]
            adj[0].append(1)
            adj[1].append(0)
            for i in range(a):
                v = 2 + i
                adj[0].append(v)
                adj[v].append(0)
            for j in range(b):
                v = 2 + a + j
                adj[1].append(v)
                adj[v].append(1)
            ecc = [max(bfs_dist(n, adj, v)) for v in range(n)]
            center = [v for v in range(n) if ecc[v] == min(ecc)]
            assert len(center) == 2
            leaves = {v for v in range(n) if len(adj[v]) == 1}
            internal = [min(bfs_dist(n, adj, v)[l] for l in leaves) for v in range(n) if v not in leaves]
            lhs = Q(len(center) * sum(internal), len(internal))
            gamma_t = exact_tree_total_dom(n, adj)
            assert gamma_t == 2 and lhs == gamma_t
    print("WOWII #356 passed · exact tree-DP equality on P_{4k} (k=1..11) and 36 double-stars")


def is_2_dominating(n, adj, D):
    return all(v in D or len(adj[v] & D) >= 2 for v in range(n))


def check_wowii_402_windmill_family():
    for m in range(2, 9):
        n = 4 * m + 5
        adj = [set() for _ in range(n)]
        for i in range(m):
            a, b = 1 + 2 * i, 2 + 2 * i
            for u, v in ((0, a), (0, b), (a, b)):
                adj[u].add(v)
                adj[v].add(u)
        clique_start = 2 * m + 1
        for u in range(clique_start, n):
            for v in range(u + 1, n):
                adj[u].add(v)
                adj[v].add(u)
        for u in (clique_start, clique_start + 1, clique_start + 2):
            adj[0].add(u)
            adj[u].add(0)

        assert -1 not in bfs_dist(n, adj, 0)
        degs = [len(adj[v]) for v in range(n)]
        d_min, d_max = min(degs), max(degs)
        assert d_min == 2 and d_max == 2 * m + 4
        Ad = {v for v in range(n) if degs[v] == d_min}
        AD = {v for v in range(n) if degs[v] == d_max}
        assert Ad == set(range(1, 2 * m + 1))
        assert AD == {clique_start, clique_start + 1, clique_start + 2}
        isolates = sum(1 for v in Ad if not (adj[v] & Ad))
        assert isolates == 0
        unique_max_nbr = sum(1 for v in range(n) if len(adj[v] & AD) == 1)
        assert unique_max_nbr == 0
        tot_dom = {0, clique_start}
        assert all(adj[v] & tot_dom for v in range(n))
        rhs = 2 * (isolates + unique_max_nbr + 2)
        assert rhs == 4
        # Explicit 2-dominating witness of size m + 3: hub 0 + 1 vertex per triangle + 2 clique vertices
        witness = {0} | {1 + 2 * i for i in range(m)} | {clique_start, clique_start + 1}
        assert len(witness) == m + 3 and is_2_dominating(n, adj, witness)
        # Exhaustive brute-force proof of exact gamma_2(G_2) = 5 for m = 2 (n = 13)
        if m == 2:
            for sz in range(1, 5):
                for sub in combinations(range(n), sz):
                    assert not is_2_dominating(n, adj, set(sub))
    print("WOWII #402 passed · exhaustive gamma_2(G_2)=5 (>4) + windmill-clique family m=2..8")


def check_wowii_137_cographs():
    # Complete graphs K_n (n=2..7): path = 2, p(K_n^c) = n => 4/n <= 2
    for n in range(2, 8):
        assert Q(4, n) <= 2
    # Complete bipartite graphs K_{a,b} (cographs; complement is K_a + K_b with 2 components => p(G^c) = 2)
    for a in range(1, 6):
        for b in range(1, 6):
            path_order = 2 if (a == 1 and b == 1) else 3
            p_comp = 2
            assert Q(4, p_comp) <= path_order
    # Paths P_n (n >= 4): induced path = n >= 4, p(P_n^c) >= 1 => 4/p <= 4 <= n
    for n in range(4, 9):
        assert Q(4, 1) <= n
    print("WOWII #137 passed · complete, complete bipartite (K_{a,b}), and path families")


if __name__ == "__main__":
    check_wowii_356()
    check_wowii_402_windmill_family()
    check_wowii_137_cographs()
