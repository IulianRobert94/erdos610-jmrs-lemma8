#!/usr/bin/env python3
"""Flip-flop runs of JMRS Algorithm 1 (EJC 28(3) P3.51), written from the definitions in the paper.

G1(D): vertices a (label 0), v (label 1), X (m, independent), Y (p), Y' (p), p = (D-2)//2, m = D-p.
       Edges: a ~ X u Y', v ~ X u Y, X complete to Y and to Y'.
       Maximal cliques: {a,x,y'}, {v,x,y}.
G2(D): as G1 with p = m = (D-4)//2, plus w ~ a, X, Y and w' ~ v, X, Y'.
       Maximal cliques: {a,x,y'}, {a,x,w}, {v,x,y}, {v,x,w'}, {x,y,w}, {x,y',w'}.

Recolouring modes: "jmrs" = lists L^v_u (paper); "mo" = product of 'unconstrained' lists M°_u
(colour c is excluded at u iff some maximal clique K containing u has K minus N(centre) nonempty
and entirely coloured c).  Both keep partial clique colourings valid (checked at every step).

Flaws B_w (|L_w| < L), Z_w (sum_{c in L_w} |T_{w,c}| > L|L_w|/10), order: all B before all Z, each
by label; while-loop ranges B: dist <= 2, Z: dist <= 3; recursion simulated with an explicit stack.

Usage: python3 -I flipflop.py GRAPH MODE EPS D TRIALS SEED [STEPCAP|-] [L_OVERRIDE]
(L_OVERRIDE: test threshold for moderate D; with L = D^(eps/2) such D are far below the range
 where the paper's Lemma 6 holds, since that needs q e^{-D/q} > 2L.)
"""
import math
import random
import sys
from collections import deque


def build(D, graph):
    if graph == "G1":
        p = (D - 2) // 2
        m = D - p
    else:
        p = m = (D - 4) // 2
    a, v = 0, 1
    X = list(range(2, 2 + m))
    Y = list(range(2 + m, 2 + m + p))
    Yp = list(range(2 + m + p, 2 + m + 2 * p))
    n = 2 + m + 2 * p
    extra = []
    if graph == "G2":
        w, wp = n, n + 1
        extra = [w, wp]
        n += 2
    adj = [set() for _ in range(n)]

    def e(s, t):
        adj[s].add(t)
        adj[t].add(s)
    for x in X:
        e(a, x)
        e(v, x)
        for y in Y:
            e(x, y)
        for y in Yp:
            e(x, y)
    for y in Y:
        e(v, y)
    for y in Yp:
        e(a, y)
    cl = [frozenset((a, x, y)) for x in X for y in Yp] + [frozenset((v, x, y)) for x in X for y in Y]
    if graph == "G2":
        w, wp = extra
        e(a, w)
        e(v, wp)
        for x in X:
            e(w, x)
            e(wp, x)
        for y in Y:
            e(w, y)
        for y in Yp:
            e(wp, y)
        cl += [frozenset((a, x, w)) for x in X] + [frozenset((v, x, wp)) for x in X]
        cl += [frozenset((x, y, w)) for x in X for y in Y] + [frozenset((x, y, wp)) for x in X for y in Yp]
    return n, adj, a, v, cl


def bron_kerbosch(adj):
    out = []

    def bk(R, P, Xs):
        if not P and not Xs:
            if len(R) >= 2:
                out.append(frozenset(R))
            return
        u = max(P | Xs, key=lambda z: len(adj[z] & P))
        for z in list(P - adj[u]):
            bk(R | {z}, P & adj[z], Xs & adj[z])
            P = P - {z}
            Xs = Xs | {z}
    bk(set(), set(range(len(adj))), set())
    return out


def ball(adj, src, r):
    dist = {src: 0}
    dq = deque([src])
    while dq:
        u = dq.popleft()
        if dist[u] == r:
            continue
        for z in adj[u]:
            if z not in dist:
                dist[z] = dist[u] + 1
                dq.append(z)
    return sorted(dist)


def popcount(x):
    return bin(x).count("1")


def run(graph, mode, eps, D, seed, stepcap, Lover=None):
    rng = random.Random(seed)
    n, adj, a, v, cliques = build(D, graph)
    if D <= 120:
        assert set(bron_kerbosch(adj)) == set(cliques), "clique structure mismatch"
    Delta = max(len(s) for s in adj)
    q = int(math.floor((1 + eps) * Delta / math.log(Delta)))
    Lthr = Delta ** (eps / 2) if Lover is None else Lover
    FULL = ((1 << (q + 1)) - 1) & ~1          # bits 1..q
    bit = [0] + [1 << c for c in range(1, q + 1)]
    sigma = [0] * n
    nbr = [sorted(s) for s in adj]
    cl_of = [[] for _ in range(n)]
    for K in cliques:
        for u in K:
            cl_of[u].append(K)
    r2, r3, outnb = {}, {}, {}

    def free_mask(z):
        m_ = 0
        for u in nbr[z]:
            m_ |= bit[sigma[u]]
        return FULL & ~m_

    def B(z):
        return popcount(free_mask(z)) + 1 < Lthr

    def Z(z):
        fz = free_mask(z)
        s = 0
        for u in nbr[z]:
            if sigma[u] == 0:
                s += popcount(fz & free_mask(u))
        return s > Lthr * (popcount(fz) + 1) / 10.0

    def first_flaw(c):
        if c not in r2:
            r2[c], r3[c] = ball(adj, c, 2), ball(adj, c, 3)
        for z in r2[c]:
            if B(z):
                return ("B", z)
        for z in r3[c]:
            if Z(z):
                return ("Z", z)
        return None

    def valid():
        for K in cliques:
            cols = {sigma[u] for u in K}
            if len(cols) == 1 and 0 not in cols:
                return False
        return True

    def lists_for(c):
        Nc = adj[c]
        res = {}
        if mode == "jmrs":
            if c not in outnb:
                outnb[c] = {u: [z for z in nbr[u] if z not in Nc] for u in nbr[c]}
            for u, outs in outnb[c].items():
                m_ = 0
                for z in outs:
                    m_ |= bit[sigma[z]]
                res[u] = FULL & ~m_
        else:
            for u in nbr[c]:
                m_ = 0
                for K in cl_of[u]:
                    S = [z for z in K if z not in Nc]
                    if S:
                        cols = {sigma[z] for z in S}
                        if len(cols) == 1 and 0 not in cols:
                            m_ |= bit[cols.pop()]
                res[u] = FULL & ~m_
        return res

    def recolour(c):
        lists = lists_for(c)
        nout = sum(1 for u in lists if sigma[u] != 0 and not (lists[u] >> sigma[u]) & 1)
        for u, fm in lists.items():
            cols = [0] + [k for k in range(1, q + 1) if (fm >> k) & 1]
            sigma[u] = rng.choice(cols)
        return nout

    root = None
    for z in range(n):
        if B(z):
            root = ("B", z)
            break
    if root is None:
        for z in range(n):
            if Z(z):
                root = ("Z", z)
                break
    seq, stack = [], []
    steps = Mfail = maxout = 0
    returned = False
    f = root
    while True:
        if f is not None:
            nout = recolour(f[1])
            steps += 1
            Mfail += nout > 0
            maxout = max(maxout, nout)
            assert valid(), "invalid partial clique colouring"
            seq.append(f)
            stack.append(f[1])
            if steps >= stepcap:
                break
        g = first_flaw(stack[-1])
        if g is None:
            stack.pop()
            if not stack:
                returned = True
                break
            f = None
        else:
            f = g
    names = {a: "a", v: "v"}
    cnt = {}
    for t, z in seq:
        k = "%s_%s" % (t, names.get(z, "other"))
        cnt[k] = cnt.get(k, 0) + 1
    mid = ["%s_%s" % (t, names.get(z, str(z))) for t, z in seq[len(seq) // 2:len(seq) // 2 + 6]]
    return dict(n=n, Delta=Delta, q=q, L=Lthr, root=root, steps=steps, returned=returned,
                depth=len(stack), Mfail=Mfail, maxout=maxout, mid=" ".join(mid), counts=sorted(cnt.items()))


def main():
    graph, mode = sys.argv[1], sys.argv[2]
    eps, D, trials, seed = float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
    cap = int(sys.argv[7]) if len(sys.argv) > 7 and sys.argv[7] != "-" else None
    Lover = float(sys.argv[8]) if len(sys.argv) > 8 else None
    for t in range(trials):
        n = build(D, graph)[0]
        stepcap = cap if cap else 2 * n + 2
        r = run(graph, mode, eps, D, seed + t, stepcap, Lover)
        print("%s/%s eps=%.2f D=%d n=%d q=%d L=%.2f root=%s steps=%d (cap %d; 2n=%d) returned=%s "
              "stack depth=%d steps with (M) failing=%d max #out-of-list=%d mid-run: %s counts=%s"
              % (graph, mode, eps, r["Delta"], r["n"], r["q"], r["L"], r["root"], r["steps"], stepcap,
                 2 * r["n"], r["returned"], r["depth"], r["Mfail"], r["maxout"], r["mid"], r["counts"]))
        sys.stdout.flush()


if __name__ == "__main__":
    main()
