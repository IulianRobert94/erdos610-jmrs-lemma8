#!/usr/bin/env python3
"""Evaluate, in log-space, the explicit bounds of Theorem 1.1 (README) for huge D.

For eps and D = 10^k: q = floor((1+eps) D / ln D), L = D^(eps/2), p = (D-2)//2, m = D - p.
 lemma6_margin = ln(q e^{-D/q}) - ln(2L)   (> 0 is Molloy's/JMRS's condition E|L_v| > 2L)
 mu_lo, mu_hi  : bounds on mu = q (q/(q+1))^p = E(#colours missed by Y)
 ln eta        : ln of per-step failure bound (e/4)^mu_lo + 2 mu_hi exp(-m/(2 mu_hi + 1))
Usage: python3 -I regime_bounds.py EPS K1 K2 ...
"""
import math
import sys


def logsumexp(a, b):
    mx = max(a, b)
    return mx + math.log(math.exp(a - mx) + math.exp(b - mx))


def main():
    eps = float(sys.argv[1])
    for k in sys.argv[2:]:
        k = int(k)
        lnD = k * math.log(10)
        D = 10.0 ** k
        q = math.floor((1 + eps) * D / lnD)
        p = (D - 2) // 2
        m = D - p
        lnL = (eps / 2) * lnD
        margin = math.log(q) - D / q - (math.log(2) + lnL)
        # (1 - 1/(q+1))^p between exp(-p/q) and exp(-p/(q+1))
        ln_mu_lo = math.log(q) - p / q
        ln_mu_hi = math.log(q) - p / (q + 1)
        mu_lo, mu_hi = math.exp(ln_mu_lo), math.exp(ln_mu_hi)
        t1 = mu_lo * math.log(math.e / 4)
        t2 = math.log(2 * mu_hi) - m / (2 * mu_hi + 1)
        lneta = logsumexp(t1, t2)
        print("eps=%.2f D=1e%d: q=%.3e L=%.3e lemma6 margin(ln)=%.2f mu in [%.3e, %.3e] "
              "m/(2mu+1)=%.3e  ln(eta) <= %.3e  (2n <= 4D: ln(4D*eta) <= %.3e)"
              % (eps, k, q, math.exp(lnL), margin, mu_lo, mu_hi, m / (2 * mu_hi + 1), lneta,
                 math.log(4 * D) + lneta))


if __name__ == "__main__":
    main()
