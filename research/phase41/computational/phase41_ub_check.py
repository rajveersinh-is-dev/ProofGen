#!/usr/bin/env python3
"""Phase 41 S1 computational check: Bad_l, weighted sums, TailSq/TailAll,
FinMain finite square and FinPass, at X=200000 for k=36,18,10,6,-30.

Stdlib only. Definitions (see PHASE41_UB_THEORY.md):
  t=(p-1)/2 odd prime p not dividing k.
  J4 = t/ord_p(4) (ord|t since 4^t=1); Jk = t/ord_p(k) if k^t=1 else None.
  Bad_a_l  <=> l | J_a.  w(p) = 2^{omega(J4)} * (2^{omega(Jk)} if Jk else 0).
  TailSq = sum_p #{sqf (m,n): m|J4, n|Jk, max>y0}
  TailAll= sum_p #{all (m,n): m|J4, n|Jk, max>y0}
  FinMain_y0 = sum_p (sum_{m|J4,m<=y0} mu(m))(sum_{n|Jk,n<=y0} mu(n))
  FinPass_y0 = #{p: no prime factor <=y0 in J4 or Jk}
"""
import json, math, sys
from itertools import combinations

X = 200000
KS = [36, 18, 10, 6, -30]
Y0S = [3, 5, 10, 20]
BAD_LS = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

def sieve_spf(n):
    spf = list(range(n + 1))
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            step = i
            start = i * i
            spf[start:n + 1:step] = [min(v, i) for v in spf[start:n + 1:step]] if False else spf[start:n + 1:step]
            for j in range(start, n + 1, step):
                if spf[j] == j:
                    spf[j] = i
    return spf

def primes_upto(n):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i*i:n+1:i] = b"\x00" * ((n - i*i)//i + 1)
    return [i for i in range(2, n + 1) if sieve[i]]

def factorize(n, spf):
    out = {}
    while n > 1:
        q = spf[n]
        c = 0
        while n % q == 0:
            n //= q; c += 1
        out[q] = c
    return out

def order_mod(a, mod, t, fac_t):
    # assumes a^t = 1 mod mod, ord | t
    o = t
    for q in fac_t:
        while o % q == 0 and pow(a, o // q, mod) == 1:
            o //= q
    return o

def sqf_divisors(prime_factors):
    divs = [(1, 0)]  # (value, popcount)
    for q in prime_factors:
        divs += [(v * q, c + 1) for (v, c) in divs]
    return divs

def all_divisors(fac):
    divs = [1]
    for q, e in fac.items():
        divs = [d * (q ** i) for d in divs for i in range(e + 1)]
    return divs

def main():
    spf = sieve_spf(X)
    primes = primes_upto(X)
    pi = len(primes)
    odd_primes = [p for p in primes if p > 2]
    Z = math.sqrt(X) * math.log(X)
    results = {"X": X, "pi": pi, "Z_sqrtXlogX": Z, "per_k": {}}
    # precompute t factorisations
    t_info = {}
    for p in odd_primes:
        t = (p - 1) // 2
        fac = factorize(t, spf) if t > 1 else {}
        t_info[p] = (t, fac)
    for k in KS:
        # per prime J4, Jk(fac, distinct primes or None), epsk
        Js = {}  # p -> (facJ4, facJk or None, t)
        for p in odd_primes:
            if k % p == 0:
                continue
            t, fac_t = t_info[p]
            if t == 1:
                Js[p] = ({}, {}, t); continue
            o4 = order_mod(4 % p, p, t, fac_t)
            J4 = t // o4
            facJ4 = factorize(J4, spf) if J4 > 1 else {}
            if pow(k % p, t, p) != 1:
                facJk = None
            else:
                ok = order_mod(k % p, p, t, fac_t)
                Jk = t // ok
                facJk = factorize(Jk, spf) if Jk > 1 else {}
            Js[p] = (facJ4, facJk, t)
        sector = sum(1 for (f4, fk, t) in Js.values() if not f4 and fk is not None and not fk)
        # full Mobius identity check: sum_p prod_a (sum_{d|Ja} mu(d)) == sector
        full = 0
        for (f4, fk, t) in Js.values():
            if fk is None:
                continue
            s4 = sum((-1) ** c for (_, c) in sqf_divisors(list(f4.keys())))
            sk = sum((-1) ** c for (_, c) in sqf_divisors(list(fk.keys())))
            full += s4 * sk
        assert full == sector, (k, full, sector)
        entry = {"sector_over_pi": sector / pi, "identity_check": full == sector}
        # Bad_l rates
        bad = {}
        for ell in BAD_LS:
            b4 = sum(1 for (f4, fk, t) in Js.values() if ell in f4)
            bk = sum(1 for (f4, fk, t) in Js.values() if fk is not None and ell in fk)
            bun = sum(1 for (f4, fk, t) in Js.values() if ell in f4 or (fk is not None and ell in fk))
            bad[str(ell)] = {"Bad4_over_pi": b4 / pi, "Badk_over_pi": bk / pi,
                             "BadUnion_over_pi": bun / pi,
                             "model_each": 1.0 / (ell * (ell - 1)),
                             "model_union": (2 * ell - 1) / (ell * ell * (ell - 1))}
        entry["bad"] = bad
        per_y0 = {}
        for y0 in Y0S:
            sumBad = sumW = wUnion = tailSq = tailAll = finMain = finPass = 0
            sumBad_mid = sumBad_large = 0
            for (f4, fk, t) in Js.values():
                if fk is None:
                    # w=0, no (m,n) pairs, no finpass/finmain contribution;
                    # Bad4 still defined (J4 exists) and counted in sumBad via f4 below
                    w = 0
                    om4_gt = sum(1 for q in f4 if q > y0)
                    sumBad += om4_gt
                    sumBad_mid += sum(1 for q in f4 if y0 < q <= Z)
                    sumBad_large += sum(1 for q in f4 if q > Z)
                    continue
                p4 = list(f4.keys()); pk = list(fk.keys())
                w4 = 2 ** len(p4); wk = 2 ** len(pk); w = w4 * wk
                om4_gt = sum(1 for q in p4 if q > y0)
                omk_gt = sum(1 for q in pk if q > y0)
                sumBad += om4_gt + omk_gt
                sumBad_mid += sum(1 for q in p4 if y0 < q <= Z) + sum(1 for q in pk if y0 < q <= Z)
                sumBad_large += sum(1 for q in p4 if q > Z) + sum(1 for q in pk if q > Z)
                sumW += (om4_gt + omk_gt) * w
                if om4_gt or omk_gt:
                    wUnion += w
                d4 = sqf_divisors(p4); dk = sqf_divisors(pk)
                vals4 = [v for (v, _) in d4]; valsk = [v for (v, _) in dk]
                tailSq += sum(1 for a in vals4 for b in valsk if max(a, b) > y0)
                a4 = all_divisors(f4); ak = all_divisors(fk)
                tailAll += sum(1 for a in a4 for b in ak if max(a, b) > y0)
                s4 = sum(((-1) ** c) for (v, c) in d4 if v <= y0)
                sk = sum(((-1) ** c) for (v, c) in dk if v <= y0)
                finMain += s4 * sk
                if all(q > y0 for q in p4) and all(q > y0 for q in pk):
                    finPass += 1
            per_y0[str(y0)] = {
                "sumBad_over_pi": sumBad / pi,
                "sumBad_mid_over_pi": sumBad_mid / pi,
                "sumBad_large_over_pi": sumBad_large / pi,
                "weightedSummed_over_pi": sumW / pi,
                "weightedUnion_over_pi": wUnion / pi,
                "tailSq_over_pi": tailSq / pi,
                "tailAll_over_pi": tailAll / pi,
                "finMain_over_pi": finMain / pi,
                "finPass_over_pi": finPass / pi,
                "ratio_tailSq_to_sumBad": (tailSq / sumBad) if sumBad else None,
                "ratio_weighted_to_sumBad": (sumW / sumBad) if sumBad else None,
            }
        entry["per_y0"] = per_y0
        # moments
        sw2 = sw = stau = stau2 = som_t = 0
        for p, (f4, fk, t) in Js.items():
            w = 0 if fk is None else (2 ** len(f4)) * (2 ** len(fk))
            sw2 += w * w; sw += w
            fac_t = t_info[p][1]
            tau_t = 1
            for e in fac_t.values(): tau_t *= (e + 1)
            stau += tau_t; stau2 += tau_t * tau_t
            som_t += (2 ** len(fac_t)) if t > 1 else 1
        entry["moments_over_pi"] = {
            "mean_w": sw / pi, "mean_w2": sw2 / pi,
            "mean_tau_t": stau / pi, "mean_tau_t_sq": stau2 / pi,
            "mean_2omega_t": som_t / pi,
        }
        results["per_k"][str(k)] = entry
        print(k, "sector/pi=%.5f" % entry["sector_over_pi"],
              " ".join(f"y0={y0}:finMain={per_y0[str(y0)]['finMain_over_pi']:.4f},"
                       f"tailSq={per_y0[str(y0)]['tailSq_over_pi']:.4f},"
                       f"sumBad={per_y0[str(y0)]['sumBad_over_pi']:.4f},"
                       f"W={per_y0[str(y0)]['weightedSummed_over_pi']:.4f}"
                       for y0 in Y0S))
    out = "research/phase41/computational/phase41_ub_check.json"
    with open(out, "w") as f:
        json.dump(results, f, indent=1)
    print("wrote", out)

if __name__ == "__main__":
    main()
