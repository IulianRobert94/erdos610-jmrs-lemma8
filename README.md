# A counterexample to Lemma 8 of Joret–Micek–Reed–Smid, and what it means for Erdős Problem #610

**Iulian Robert Andrei**, Independent researcher, Bucharest, Romania · 5 December 2026

## Summary

Joret, Micek, Reed and Smid [JMRS] prove that graphs of maximum degree Δ have clique chromatic number at most
(1+ε)Δ/ln Δ (their Theorem 1), by adapting Molloy's entropy-compression proof for triangle-free graphs [M].
Their Corollary 2 (χ_c(G) = O(√(n/log n))) is the result that erdosproblems.com uses for the bound
τ(G) ≤ n − c√(n log n) in [Erdős Problem #610](https://www.erdosproblems.com/610).

The proof of Theorem 1 in [JMRS] rests on their **Lemma 8**. Lemma 8 says that for every partial clique
colouring σ and every flaw f of σ, the call FIX(f, σ) makes at least 2n recolouring steps with probability at
most Δ^{−n/2}, where n = |V(G)|.

**Result.** Lemma 8 is false. For every ε > 0 and every large Δ there is a graph G1(Δ) with n ≤ 2Δ
vertices, maximum degree Δ, and a flaw f of a partial clique colouring σ₀ such that

  P(FIX(f, σ₀) makes at least 2n steps) ≥ 1 − exp(−Δ^{1/(2+2ε)+o(1)}).

Indeed FIX(f, σ₀) makes at least ½·exp(Δ^{1/(2+2ε)}) steps with probability at least ¼. For ε < 1 the very first
call of the JMRS proof, made from the all-Blank colouring, makes at least 2n steps with probability at least
1 − 3Δ^{−4} (Theorem 2).

**What this does and does not mean.**

* **Not refuted.** Theorem 1 and Corollary 2 of [JMRS] are not refuted. The graphs G1(Δ) are 2-clique-colourable.
* **The gap.** The published deduction of Theorem 1 from Lemma 8 is not valid. That deduction says that, with
  probability at least 1 − 2nΔ^{−n/2}, each of the ≤ 2n root calls makes fewer than 2n steps. As far as we
  know, Theorem 1, Corollary 2 and the bound used for #610 currently have no complete published proof. The
  bound for #610 is τ(G) ≤ n − c√(n log n).
* **What a repair would need.** Theorem 1 needs only that FIX terminates with positive probability. G1
  shows that FIX can be very slow, not that it fails to terminate. A repair that keeps Algorithm 1 must
  therefore prove termination without a polynomial bound on the number of steps. Entropy-compression or
  counting arguments of the type in [M, Lemma 9] give such bounds, and Theorem 2 shows they cannot hold
  for Algorithm 1.
* **Positive result.** For graphs without an induced diamond, the bounds hold by a short independent
  argument (Section 4). In fact, in this class τ(G) ≤ n − f(n), where f(n) is the triangle-free
  independence function. This is the inequality Erdős, Gallai and Tuza speculated about.

**Context.** On 26 Aug 2026 a comment on the [#610 forum thread](https://www.erdosproblems.com/forum/thread/610)
reported that GPT-5.6 had found a gap in the proof of Theorem 1 of [JMRS]. The details were not public. A later
comment on that thread says the authors had been contacted. The counterexample below is a stronger statement:
it shows that the probability bound of Lemma 8 itself fails, not only its proof. We think Theorem 1 may well
be true. The aim of this note is to make the status of the proof precise.

An earlier public audit concluded that the reduction to Molloy's proof is valid
([firesh/jmrs-clique-chromatic-audit](https://github.com/firesh/jmrs-clique-chromatic-audit), 18 Sep 2026).
Its proof of the reconstruction step (Lemma 4.1(ii) of its `notes/audit-note.md`) states that the old
colouring σ_{i−1}|N(v) is an assignment from the lists L^v_u. That is exactly the property discussed in
Remark 3 below, and it fails in the runs of Theorem 2.

## 1. Setup (as in [JMRS], Section 2)

* **Colours.** Fix ε > 0. Put q = ⌊(1+ε)Δ/ln Δ⌋ and C = {1, …, q}. Colour 0 is called *Blank*.
* **Partial clique colouring.** This is a map σ : V → {Blank} ∪ C such that no maximal clique of size
  ≥ 2 is monochromatic with a non-Blank colour.
* **Lists.**
  * L_w = {Blank} ∪ (C ∖ σ(N(w))).
  * For a centre v and u ∈ N(v): L^v_u = {Blank} ∪ (C ∖ σ(N(u) ∖ N(v))).
  * T_{w,c} = {u ∈ N(w) : σ(u) = Blank, c ∈ L_u}.
* **Flaws.** With L = Δ^{ε/2}:
  * B_w holds if |L_w| < L.
  * Z_w holds if Σ_{c ∈ L_w} |T_{w,c}| > L·|L_w|/10.
  * Flaws are ordered with every B-flaw before every Z-flaw, and each kind by a fixed vertex order.
* **Algorithm 1, FIX(f, σ).**
  * Let v = v(f).
  * Every u ∈ N(v) gets an independent uniform colour from L^v_u. This is one *step*.
  * Then, while some B_w with dist(w, v) ≤ 2 or some Z_w with dist(w, v) ≤ 3 holds, call FIX on the first
    such flaw.
  * Return.

Recolouring from the lists L^v_u keeps σ a partial clique colouring [JMRS, p. 4].

## 2. The graph G1(Δ)

Let Δ ≥ 6, p = ⌊(Δ−2)/2⌋ and m = Δ − p.

* **Vertices.** a, v, X = {x_1, …, x_m}, Y = {y_1, …, y_p} and Y' = {y'_1, …, y'_p}. In the vertex order,
  a comes first, v second, and all others after.
* **Edges.** a ~ X ∪ Y' and v ~ X ∪ Y. Every x is adjacent to every y and every y'. There are no other
  edges, so X, Y and Y' are independent sets.
* **Size.** The degrees are deg a = deg v = Δ, deg x = 2 + 2p ≤ Δ and deg y = deg y' = m + 1 ≤ Δ. The number of
  vertices is n = 2 + m + 2p ≤ 2Δ.

**Lemma 1.**
(i) The maximal cliques of G1 are exactly the triangles {a, x, y'} and {v, x, y}.
(ii) Every colouring in which a and v are Blank is a partial clique colouring.
(iii) Suppose a and v are Blank.
  * For centre a: L^a_x = {Blank} ∪ (C ∖ σ(Y)) and L^a_{y'} = {Blank} ∪ C.
  * For centre v: L^v_x = {Blank} ∪ (C ∖ σ(Y')) and L^v_y = {Blank} ∪ C.
  * A step at a or v never recolours a or v.

*Proof.* (i) A clique has at most one vertex from each of the independent sets X, Y, Y' and {a, v}. The pairs
Y–Y', a–Y and v–Y' are non-edges, and every edge lies in one of the listed triangles. (ii) follows from (i).
(iii) We have N(x) ∖ N(a) = {a, v} ∪ Y, N(y') ∖ N(a) = {a}, N(x) ∖ N(v) = {a, v} ∪ Y' and
N(y) ∖ N(v) = {v}. Neither a nor v lies in N(a) ∪ N(v). ∎

So while all centres are a or v, Algorithm 1 is the following Markov chain.

* **a-step.** Y' gets i.i.d. uniform colours from {Blank} ∪ C. X gets i.i.d. uniform colours from
  {Blank} ∪ (C ∖ σ(Y)).
* **v-step.** The same, with Y and Y' exchanged.

The point is an *adaptive covering* effect. An a-step makes X avoid exactly the colours that Y already places
on N(v) = X ∪ Y. So X fills in the few colours Y misses, and N(v) ends up using every colour. Then
L_v = {Blank}, so B_v holds, and the next call is FIX(B_v). The v-step then does the same to N(a), and so on.
The recursion goes one level deeper at every step and never returns.

## 3. The estimate and the theorem

For a colouring σ and a set S, let F(S) = |C ∖ σ(S)| be the number of colours missed by S. Put
μ = q(1 − 1/(q+1))^p.

**Lemma 2.**
(a) Give p vertices i.i.d. uniform colours from {Blank} ∪ C, and let F be the number of colours of C they
miss. Then P(F ≥ 2μ) ≤ (e/4)^μ.
(b) Fix σ(Y) with F(Y) = F ≤ 2μ, and give X i.i.d. uniform colours from {Blank} ∪ (C ∖ σ(Y)). Then
P(X misses some colour of C ∖ σ(Y)) ≤ F·e^{−m/(F+1)} ≤ 2μ·e^{−m/(2μ+1)}. On the complementary event,
L_v = {Blank}, so B_v holds (as L > 1). The same holds with (a, Y) replaced by (v, Y').
(c) For fixed ε > 0 and Δ ≥ Δ₀(ε), η := (e/4)^μ + 2μ·e^{−m/(2μ+1)} ≤ exp(−Δ^{1/(2+2ε)}).

*Proof.* (a) Write F = Σ_c I_c, where I_c is the indicator that colour c is missed; E F = μ. These are
empty-bin indicators of a balls-in-bins experiment, so they are negatively associated [DR]. Hence the
Chernoff bound P(F ≥ 2μ) ≤ (e/4)^μ holds.

(b) A fixed colour of C ∖ σ(Y) is missed by all m vertices with probability (1 − 1/(F+1))^m ≤ e^{−m/(F+1)}.
Take a union bound over the F colours. The map F ↦ F·e^{−m/(F+1)} is increasing, which gives the second
inequality. If no colour is missed, then σ(X ∪ Y) = C and L_v = {Blank}.

(c) Use 1 − 1/(q+1) ≥ e^{−1/q}, p ≥ Δ/2 − 2, m ≥ Δ/2 and q = (1+o(1))(1+ε)Δ/ln Δ. Then
μ ≥ (1−o(1))·q·Δ^{−1/(2+2ε)} ≥ Δ^{1−1/(2+2ε)}/ln Δ and m/(2μ+1) ≥ Δ^{1/(2+2ε)}·ln Δ/(6(1+ε)).
Since 1 − 1/(2+2ε) > 1/(2+2ε), both terms of η are at most ½·exp(−Δ^{1/(2+2ε)}) for large Δ. ∎

The size of these numbers is shown by `scripts/regime_bounds.py`: for ε = 0.5 and Δ = 10^30,
μ ≈ 2.2·10^18, m/(2μ+1) ≈ 1.2·10^11 and ln η ≤ −1.1·10^11.

**Theorem 2 (Lemma 8 of [JMRS] is false).** Fix ε > 0, let Δ ≥ Δ₀(ε), G = G1(Δ), and let η be as in Lemma 2.

(a) Let σ₀ be the colouring in which a, v and X are Blank, and Y and Y' each use every colour of C (possible
since p ≥ q). Then σ₀ is a partial clique colouring and B_a is a flaw of σ₀. For every T,

  P(FIX(B_a, σ₀) makes at least T steps) ≥ 1 − T·η.

(b) Let ε < 1. In the all-Blank colouring the first flaw is Z_a, and

  P(FIX(Z_a, all-Blank) makes at least T steps) ≥ 1 − 2Δ^{−4} − T·η.

**Consequences.** Take T = 2n ≤ 4Δ: the probability is at least 1 − 3Δ^{−4}, while Lemma 8 claims at most
Δ^{−n/2}. Take T = ⌊½·exp(Δ^{1/(2+2ε)})⌋: the probability is still at least ¼.

*Proof.* As long as every centre is a or v, the following hold by Lemma 1:
* a and v stay Blank;
* every colouring is valid;
* the run is the chain described after Lemma 1.

Since a and v are the first two vertices in the order, B-flaws come first, and dist(a, v) = 2, we have:

(★) If B_a or B_v holds after a step at a or v, the next call is FIX(B_a) or FIX(B_v). The recursion goes
one level deeper and no call returns.

(a) σ₀(N(a)) ⊇ σ₀(Y') = C, so L_a = {Blank} and B_a is a flaw.

* **Step 1** is an a-step. Since L^a_x = {Blank}, X stays Blank. Since σ(Y) = C still, B_v holds after
  step 1.
* **Later steps.** By (★) the run continues as long as B_a or B_v holds after each step. Consider an a-step
  t ≥ 2; v-steps are symmetric. Here σ(Y) is the colouring drawn at the last v-step s < t.
  * At step s, Y drew i.i.d. uniform colours from {Blank} ∪ C, independently of the past.
  * Let G_s be the event F(Y) ≤ 2μ. By Lemma 2(a), P(not G_s) ≤ (e/4)^μ.
  * Condition on the whole history before the draw at step t. Then X is i.i.d. uniform on
    {Blank} ∪ (C ∖ σ(Y)).
  * On G_s, Lemma 2(b) gives P(B_v fails after step t) ≤ 2μ·e^{−m/(2μ+1)}.
* **Union bound.** Each step is charged at most once for a G-event and once for a B-event. So
  P(the run stops before step T) ≤ T·η.

(b) In the all-Blank colouring all lists are full (q + 1 ≥ L), so there is no B-flaw. Z_a holds, since
Σ_c |T_{a,c}| ≥ qΔ > L(q+1)/10. As a is first in the order, the root call is FIX(Z_a).

* **Step 1.** X and Y' get i.i.d. uniform colours from {Blank} ∪ C. By [JMRS, Lemma 6] (= [M, Lemma 7]),
  each of B_a and Z_a fails with probability at least 1 − Δ^{−4}. This is the forward bound for a product
  measure; it is correct as stated.
* **No B-flaw in range.** Assume both fail. For every w with dist(w, a) ≤ 2, the coloured vertices of N(w)
  lie in N(a) = X ∪ Y'. Hence |L_w| ≥ |L_a| ≥ L, and no B-flaw is in range.
* **Z_v holds.** Y is Blank and L_y = {Blank} ∪ (C ∖ σ(X)) = L_v for every y ∈ Y. So
  Σ_{c ∈ L_v} |T_{v,c}| ≥ p(|L_v| − 1) > L|L_v|/10.
* **Step 2 is FIX(Z_v).** Z_a fails and v is next in the order.
* **From here on**, the argument of (a) applies verbatim. At step 2, σ(Y') is the full-list colouring
  drawn at step 1.

Adding the two Δ^{−4} terms gives (b). ∎

**Remarks.**

1. **Scope of (b).** Lemma 8 is stated for every σ and every flaw of σ, so (a) already refutes it, for
   every ε > 0. Part (b) shows that the failure also occurs in the very first root call of the proof of
   Theorem 1. That holds if, as in [M], the root call fixes the first flaw in the order; [JMRS] do not
   specify this order.
2. **Theorem 1 holds for G1.** Give a and v colour 1 and all other vertices colour 2. What fails is
   Lemma 8, not Theorem 1.
3. **Where the original argument breaks.** Molloy's reconstruction step ([M, Lemma 8] = [JMRS, Lemma 7])
   encodes the old colouring of N(v) as one of the flawed *assignments from the lists*. This presupposes
   σ(x) ∈ L^v_x for every x ∈ N(v), which holds automatically in triangle-free graphs. For partial clique
   colourings it can fail.
   * `scripts/jmrs_gap_check.py` gives a small explicit run where it fails.
   * In the runs of Theorem 2 it fails at almost every step, for example at 1192 of 1204 steps in
     `logs/flipflop_G1_D400.txt`.
4. **Changing the parameters does not help.** The same argument works for q = ⌊KΔ/ln Δ⌋ with any constant
   K ≥ 1 and any threshold L > 1. Then η ≤ exp(−Δ^{c(K)}).

### Computer checks

Two independent implementations of Algorithm 1 were written from the definitions in [JMRS]. They do not use
the special structure of G1.

* **`scripts/flipflop.py`.** Lists, flaws, order, ranges and recursion. Validity is checked against all
  maximal cliques.
* **`scripts/check_g1.py`.** A separate re-implementation with its own Bron–Kerbosch clique check.

For moderate Δ, Lemma 6 of [JMRS] needs Δ far beyond what can be simulated. We therefore use the test
threshold L = 3.

| run | start | steps (cap) | returned | centres |
|---|---|---|---|---|
| `flipflop.py G1 jmrs 0.9 400 2 5 - 3` | all-Blank | 1204 (1204), both runs | no | Z_a, then alternating B_a/B_v |
| `check_g1.py 200 0.9 3 s0 2 1 450` | σ₀ | 450 (450), both runs | no | a, v alternating |
| `check_g1.py 200 0.9 3 blank 2 2 450` | all-Blank | 450 (450), both runs | no | only a and v |

Outputs are in `logs/`. Each run takes a few seconds with Python 3.

## 4. A positive result: graphs with no induced diamond

A *diamond* is K₄ minus an edge.

**Lemma 3.** G has no induced diamond iff every edge lies in exactly one maximal clique. In that case, choose
one edge e_K in every maximal clique K of size ≥ 2. The resulting graph R = (V, {e_K}) is triangle-free.

*Proof.*
* **Forward.** Suppose an edge ab lies in two maximal cliques K ≠ K'. Pick c ∈ K ∖ K' and d ∈ K' ∖ K with
  cd ∉ E. Such c and d exist, since otherwise K ∪ K' would be a clique. Then {a, b, c, d} is an induced
  diamond.
* **Converse.** The middle edge of an induced diamond lies in two maximal cliques.
* **R is triangle-free.** Suppose abc is a triangle of R with ab = e_{K1}, bc = e_{K2} and ac = e_{K3}. The
  triangle abc lies in some maximal clique K. Since ab lies only in K, K1 = K, and likewise K2 = K3 = K. Then
  e_K would be three different edges. ∎

**Theorem 4.** Let G be a graph on n vertices with no induced diamond.
(i) τ(G) ≤ n − f(n), where f(n) is the least independence number of a triangle-free graph on n vertices.
Hence τ(G) ≤ n − (1/√2 − o(1))·√(n ln n).
(ii) For every ε > 0 there is Δ_ε such that if Δ(G) ≥ Δ_ε, then χ_c(G) ≤ (1+ε)Δ/ln Δ.

*Proof.* Every maximal clique of size ≥ 2 contains both ends of its edge e_K ∈ R.
* **Part (i).** An independent set U of R therefore contains no such clique, so V ∖ U meets all of them.
  R is triangle-free on n vertices, so we can take |U| = α(R) ≥ f(n). The bound
  f(n) ≥ (1/√2 − o(1))√(n ln n) is Shearer's [S].
* **Part (ii).** A proper colouring of R is a clique colouring of G, and Δ(R) ≤ Δ. Apply Molloy's theorem
  [M] to R. If Δ(R) < Δ_ε, use χ(R) ≤ Δ_ε + 1 instead. ∎

Part (i) is the inequality τ(G) ≤ n − f(n) that Erdős, Gallai and Tuza speculated about (see the #610 page).
Here it holds in the class of induced-diamond-free graphs. The argument is elementary, and we make no claim of
novelty for it. It does not use Algorithm 1 and is not affected by Section 3. Molloy's proof for
triangle-free graphs is also not affected, because there the reconstruction property holds.

## Files

* `scripts/flipflop.py`: Algorithm 1 on G1, plus the graph G2 and a "safer list" variant, which are not
  discussed here. Usage is in the file header.
* `scripts/check_g1.py`: independent re-implementation.
  Usage: `python3 -I scripts/check_g1.py D EPS L START TRIALS SEED CAP`.
* `scripts/regime_bounds.py`: evaluates η of Lemma 2 for huge Δ in log-space.
* `scripts/jmrs_gap_check.py`: the small explicit run of Remark 3.
* `logs/`: outputs of the commands above.

## References

* [JMRS] G. Joret, P. Micek, B. Reed, M. Smid, *Tight bounds on the clique chromatic number*, Electron. J.
  Combin. 28(3) (2021), #P3.51; arXiv:2006.11353.
* [M] M. Molloy, *The list chromatic number of graphs with small clique number*, J. Combin. Theory Ser. B 134
  (2019) 264–284; arXiv:1701.09133.
* [DR] D. Dubhashi, D. Ranjan, *Balls and bins: a study in negative dependence*, Random Structures Algorithms
  13 (1998) 99–124.
* [S] J. Shearer, *A note on the independence number of triangle-free graphs*, Discrete Math. 46 (1983)
  83–87.
* [EGT] P. Erdős, T. Gallai, Zs. Tuza, *Covering the cliques of a graph with vertices*, Discrete Math. 108
  (1992) 279–289.
* Erdős Problem #610, https://www.erdosproblems.com/610, and its forum thread.

## Author

Iulian Robert Andrei. Claude (Anthropic) assisted with the analysis, the proofs and the programs. A separate
Claude session re-checked the definitions, Lemmas 1–2 and Theorem 2 against [JMRS] and [M], using its own
simulator (`scripts/check_g1.py`). Corrections are welcome as GitHub issues.
