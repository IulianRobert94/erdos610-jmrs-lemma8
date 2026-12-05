#!/usr/bin/env python3
"""Independent referee check: generic JMRS Algorithm 1 run on G1(D).

Generic: lists L_w, T_{w,c}, L^v_u, flaws B/Z, order (all B before all Z, by label), ranges
(B: dist<=2, Z: dist<=3) are computed from the adjacency only, not from G1's structure.
Recursion = explicit stack of centres. Validity checked against maximal cliques found by
Bron-Kerbosch (own implementation). Colour 0 = Blank, colours 1..q.

usage: python3 -I check_g1.py D EPS LTEST START(s0|blank) TRIALS SEED CAP
"""
import math, random, sys
from collections import deque


def g1(D):
    p = (D - 2) // 2
    m = D - p
    a, v = 0, 1
    X = list(range(2, 2 + m)); Y = list(range(2 + m, 2 + m + p)); Yp = list(range(2 + m + p, 2 + m + 2 * p))
    n = 2 + m + 2 * p
    adj = [set() for _ in range(n)]
    def e(s, t):
        adj[s].add(t); adj[t].add(s)
    for x in X:
        e(a, x); e(v, x)
        for y in Y + Yp:
            e(x, y)
    for y in Y: e(v, y)
    for y in Yp: e(a, y)
    return adj, X, Y, Yp


def maximal_cliques(adj):
    out = []
    def bk(R, P, Xs):
        if not P and not Xs:
            out.append(frozenset(R)); return
        u = max(P | Xs, key=lambda w: len(adj[w] & P))
        for w in list(P - adj[u]):
            bk(R | {w}, P & adj[w], Xs & adj[w]); P = P - {w}; Xs = Xs | {w}
    bk(set(), set(range(len(adj))), set())
    return out


def dists(adj, s, r):
    d = {s: 0}; dq = deque([s])
    while dq:
        u = dq.popleft()
        if d[u] == r: continue
        for w in adj[u]:
            if w not in d: d[w] = d[u] + 1; dq.append(w)
    return d


def run(D, eps, Ltest, start, seed, cap, check_cliques):
    rng = random.Random(seed)
    adj, X, Y, Yp = g1(D)
    n = len(adj)
    q = int((1 + eps) * D / math.log(D))
    C = set(range(1, q + 1))
    L = D ** (eps / 2) if Ltest is None else Ltest
    assert max(len(s) for s in adj) == D
    sig = [0] * n
    if start == "s0":
        assert len(Y) >= q
        for i, y in enumerate(Y): sig[y] = 1 + i % q
        for i, y in enumerate(Yp): sig[y] = 1 + i % q
    cl = maximal_cliques(adj) if check_cliques else None
    d3 = [dists(adj, s, 3) for s in range(n)]

    def Lw(w):
        return {0} | (C - {sig[u] for u in adj[w]})

    def flaws_in_range(c):
        Ls = [Lw(w) for w in range(n)]
        Bs = sorted(w for w, d in d3[c].items() if d <= 2 and len(Ls[w]) < L)
        if Bs: return ("B", Bs[0])
        for w in sorted(w for w, d in d3[c].items() if d <= 3):
            S = sum(1 for u in adj[w] if sig[u] == 0 for col in Ls[w] if col != 0 and col in Ls[u])
            if S > L * len(Ls[w]) / 10: return ("Z", w)
        return None

    def is_flaw(f):
        Ls = [Lw(w) for w in range(n)]
        t, w = f
        if t == "B": return len(Ls[w]) < L
        S = sum(1 for u in adj[w] if sig[u] == 0 for col in Ls[w] if col != 0 and col in Ls[u])
        return S > L * len(Ls[w]) / 10

    def step(c):
        new = {}
        for u in adj[c]:
            out = (adj[u] - adj[c])  # N(u) - N(c), contains c itself
            lst = sorted({0} | (C - {sig[w] for w in out}))
            new[u] = rng.choice(lst)
        for u, col in new.items(): sig[u] = col
        if cl is not None:
            for K in cl:
                cols = {sig[w] for w in K}
                assert not (len(cols) == 1 and 0 not in cols), "invalid colouring"

    # root flaw: first flaw of the start colouring in the global order
    allB = [("B", w) for w in range(n) if is_flaw(("B", w))]
    allZ = [("Z", w) for w in range(n) if is_flaw(("Z", w))]
    f = (allB + allZ)[0]
    stack = [f[1]]; step(f[1]); steps = 1; seq = [f]
    maxdepth = 1
    while stack and steps < cap:
        g = flaws_in_range(stack[-1])
        if g is None:
            stack.pop(); continue
        stack.append(g[1]); step(g[1]); steps += 1; seq.append(g)
        maxdepth = max(maxdepth, len(stack))
    n_returns = steps - maxdepth  # each pop before reaching max depth
    names = {0: "a", 1: "v"}
    centres = "".join(names.get(w, "o") for _, w in seq[:30])
    kinds = "".join(t for t, _ in seq[:30])
    return dict(n=n, q=q, L=round(L, 2), steps=steps, cap=cap, depth=len(stack), maxdepth=maxdepth,
                terminated=not stack, root=f, first_centres=centres, first_kinds=kinds,
                other_centres=sum(1 for _, w in seq if w not in (0, 1)))


if __name__ == "__main__":
    D = int(sys.argv[1]); eps = float(sys.argv[2])
    Lt = None if sys.argv[3] == "-" else float(sys.argv[3])
    start = sys.argv[4]; trials = int(sys.argv[5]); seed = int(sys.argv[6]); cap = int(sys.argv[7])
    for t in range(trials):
        print(run(D, eps, Lt, start, seed + t, cap, check_cliques=(D <= 60)), flush=True)
