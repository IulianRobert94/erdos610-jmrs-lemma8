"""
Explicit check of the step that fails in the JMRS (EJC 28(3) P3.51) adaptation of
Molloy's entropy-compression proof.

Graph G (max degree Delta):  vertices y=1, v=2, u=3, w=4, pendants p_j (j=1..Delta-1)
at v, and k = ceil(L/10)+1 pendants a_i at y (so that Z_y holds initially).
edges: y-u, y-w, u-w (triangle), v-u, v-p_j, y-a_i.
Labels = vertex numbers (flaw order: all B-flaws before all Z-flaws, each by label).

We follow JMRS Algorithm 1 exactly:
  * start from the all-Blank colouring; the least flaw is Z_y -> root call FIX(Z_y).
  * line 3: each x in N(y) gets a colour from L^y_x; we take the (positive-probability)
    outcome  sigma(u) = sigma(w) = 1.
  * line 4-6: the least flaw B_x (dist<=2) / Z_x (dist<=3) is Z_v -> recursive FIX(Z_v).
  * In FIX(Z_v) the proof records "COLOURS = l" with beta(l, L) = colouring of N(v),
    L = {L^v_x : x in N(v)}.  We check that sigma(u) is NOT in L^v_u, i.e. the colouring
    of N(v) is not an assignment from the lists, so it is not in B(L) u Z(L).
Run:  python3 -I jmrs_gap_check.py
"""
import math, sys

BLANK = 0

def run(eps, Delta):
    q = int(math.floor((1 + eps) * Delta / math.log(Delta)))
    Lthr = Delta ** (eps / 2)
    C = frozenset(range(1, q + 1))
    y, v, u, w = 1, 2, 3, 4
    pend = list(range(5, 5 + Delta - 1))
    k = int(math.ceil(Lthr / 10)) + 1
    apend = list(range(5 + Delta - 1, 5 + Delta - 1 + k))
    adj = {y: {u, w, *apend}, v: {u, *pend}, u: {y, w, v}, w: {y, u}}
    for p in pend:
        adj[p] = {v}
    for a in apend:
        adj[a] = {y}
    V = sorted(adj)
    assert max(len(adj[x]) for x in V) == Delta

    def Lx(sig, x):
        return (C - {sig[z] for z in adj[x]}) | {BLANK}

    def Lvx(sig, cen, x):  # JMRS list L^cen_x: colours of C_x not on N(x)-N(cen), plus Blank
        return (C - {sig[z] for z in adj[x] - adj[cen]}) | {BLANK}

    def flawB(sig, x):
        return len(Lx(sig, x)) < Lthr

    def flawZ(sig, x):
        Lv_ = Lx(sig, x)
        tot = 0
        for z in adj[x]:
            if sig[z] == BLANK:
                tot += len((Lx(sig, z) & Lv_) - {BLANK})
        return tot > Lthr * len(Lv_) / 10

    def dist_from(s):
        d = {s: 0}; fr = [s]
        while fr:
            nf = []
            for a in fr:
                for b in adj[a]:
                    if b not in d:
                        d[b] = d[a] + 1; nf.append(b)
            fr = nf
        return d

    def maximal_cliques():
        out = []
        def bk(R, P, X):
            if not P and not X:
                out.append(R); return
            piv = max(P | X, key=lambda z: len(adj[z] & P))
            for z in list(P - adj[piv]):
                bk(R | {z}, P & adj[z], X & adj[z]); P = P - {z}; X = X | {z}
        bk(frozenset(), set(V), set())
        return out

    def is_partial_clique_colouring(sig, mcs):
        for K in mcs:
            if len(K) >= 2:
                cols = {sig[z] for z in K}
                if len(cols) == 1 and BLANK not in cols:
                    return False
        return True

    mcs = maximal_cliques()
    sig = {x: BLANK for x in V}
    # initial flaws
    Bs = [x for x in V if flawB(sig, x)]
    Zs = [x for x in V if flawZ(sig, x)]
    first = ('B', Bs[0]) if Bs else ('Z', Zs[0])
    assert first == ('Z', y), first
    # root call FIX(Z_y): recolour N(y) from lists L^y_x
    Lyu, Lyw = Lvx(sig, y, u), Lvx(sig, y, w)
    assert 1 in Lyu and 1 in Lyw
    prob = 1.0 / (len(Lyu) * len(Lyw))
    sig[u] = 1; sig[w] = 1
    for i, a in enumerate(apend):      # pendants of y get distinct non-blank colours 2,3,...
        assert (2 + i) in Lvx(sig, y, a)
        sig[a] = 2 + i
        prob /= len(Lvx({x: BLANK for x in V}, y, a))
    assert is_partial_clique_colouring(sig, mcs)
    # while loop of FIX(Z_y): least flaw B_x (dist<=2) or Z_x (dist<=3)
    d = dist_from(y)
    candB = [x for x in V if d.get(x, 99) <= 2 and flawB(sig, x)]
    candZ = [x for x in V if d.get(x, 99) <= 3 and flawZ(sig, x)]
    g = ('B', min(candB)) if candB else ('Z', min(candZ))
    assert g == ('Z', v), g
    # recursive call FIX(Z_v): the colouring of N(v) must be an element of prod L^v_x
    Lvu = Lvx(sig, v, u)
    in_lists = all(sig[x] in Lvx(sig, v, x) for x in adj[v])
    return dict(eps=eps, Delta=Delta, q=q, k=k, L=round(Lthr, 3), prob_outcome=prob,
                Z_v_holds=flawZ(sig, v), sigma_u=sig[u], colour1_in_Lv_u=(1 in Lvu),
                old_colouring_of_N_v_in_product_of_lists=in_lists)

if __name__ == "__main__":
    for eps, D in [(0.5, 2000), (0.5, 20000), (0.1, 20000), (0.9, 5000)]:
        print(run(eps, D))
