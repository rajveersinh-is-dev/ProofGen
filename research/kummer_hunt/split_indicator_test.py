#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Does splitIndicator/AP counts determine S_j?  Three computations.

EVIDENCE ONLY, NEVER PROOF.  Exact integer arithmetic for all counts/tests;
float only to display norms of algebraic integers built from exact counts.

M1: full dlog_{g0(p)}(a) mod p, reduced mod 2l  (canonical counts c_t).
M2: quotient dlog: eta = g0^{(p-1)/(2l)} mod p (order 2l in F_p^*),
    target = a^{(p-1)/(2l)} mod p; find t<2l with eta^t = target.
    (This is the Phase-187 BSGS *idea* specialised to a quotient group of
     order 2l -- no full discrete log is needed, and no factoring.)
M3: intrinsic data only: split test pow(a,(p-1)/(2l),p)==1 and, more
    generally, order of chi_p(a) via pow tests a^{m(p-1)/(2l)}==1.
Checks:
  * M1 == M2 counts, every case.
  * splitCount = c_0 = (1/(2l)) * sum_j S_j  (exact integer identity).
  * Parseval: sum_j |S_j|^2 = 2l * sum_t c_t^2  (LHS float rounded, RHS int).
  * NON-DETERMINATION: canonical vs adversarial twist (l=3,a=4) have
    IDENTICAL M3 data (same N, same splitCount, same order-class counts)
    but wildly different sum_j ||S_j||.  Hence AP totals + intrinsic
    power tests do NOT determine ||S_j||; the refined c_t (i.e. a definite
    generator/character choice per p) is essential additional data.
  * Phase-187's own table a_p = dlog_4(k) mod p is a different object:
    it exists only when k in <4> mod p; we count how often it exists on AP
    primes and note it is not t_p(a) mod 2l.
"""
from __future__ import annotations
import cmath, json, math, time
from pathlib import Path
from kummer_survey import sieve, least_prim_root, full_dlog

OUT = Path(__file__).with_name("split_indicator_results.json")
XMAX = 10_000
CHECKPOINT_X = 10000

def quotient_t(g0v, a, p, l):
    m = (p - 1)//(2*l)
    eta = pow(g0v, m, p)
    target = pow(a % p, m, p)
    x = 1
    for t in range(2*l):
        if x == target: return t
        x = x * eta % p
    return None

def main():
    t_start = time.time()
    is_p = sieve(XMAX)
    cases = []
    mismatches = 0
    time_m1 = time_m2 = 0.0
    for (a, l) in [(4,3),(4,5),(4,7),(4,11),(4,13),(6,3),(6,5),(6,13),(10,3),(10,5)]:
        c1 = [0]*(2*l); c2 = [0]*(2*l)
        order_counts = {}   # order of chi_p(a) in divisor lattice of 2l : by gcd(t,2l)
        split = 0; N = 0
        t0 = time.time()
        primes_ap = []
        for p in range(3, CHECKPOINT_X+1):
            if is_p[p] and (p-1) % (2*l) == 0 and a % p != 0:
                primes_ap.append(p)
        t_m1_data = {}
        for p in primes_ap:
            g = least_prim_root(p)
            tf = full_dlog(g, a, p)
            t_m1_data[p] = tf % (2*l)
        time_m1 += time.time() - t0
        t0 = time.time()
        for p in primes_ap:
            g = least_prim_root(p)
            t_q = quotient_t(g, a, p, l)
            if t_q != t_m1_data[p]: mismatches += 1
            c1[t_m1_data[p]] += 1; c2[t_q] += 1; N += 1
            if pow(a % p, (p-1)//(2*l), p) == 1: split += 1
            # order class: smallest d | 2l with chi^d=1  <=> a^{d*(p-1)/(2l)}==1
            ordv = 2*l
            for d in range(1, 2*l+1):
                if (2*l) % d == 0 and pow(a % p, d*(p-1)//(2*l), p) == 1:
                    ordv = d; break
            order_counts[ordv] = order_counts.get(ordv, 0) + 1
        time_m2 += time.time() - t0
        assert c1 == c2
        z = cmath.exp(2j*math.pi/(2*l))
        Sj = [sum(ct * z**((j*t) % (2*l)) for t, ct in enumerate(c1) if ct) for j in range(2*l)]
        sumSj = sum(Sj)
        parseval_lhs = sum(abs(s)**2 for s in Sj)
        parseval_rhs = 2*l * sum(ct*ct for ct in c1)
        cases.append(dict(a=a, l=l, X=CHECKPOINT_X, N=N, c_t=c1, splitCount_pow=split,
                          c0=c1[0], sumSj_over_2l_real=sumSj.real/(2*l), sumSj_over_2l_imag=sumSj.imag/(2*l),
                          parseval_lhs_rounded=int(round(parseval_lhs)), parseval_rhs=parseval_rhs,
                          parseval_abs_err=abs(parseval_lhs-parseval_rhs),
                          order_counts={str(kk): vv for kk, vv in sorted(order_counts.items())},
                          sumNorms_excl=sum(abs(Sj[j]) for j in range(2*l) if j != 0),
                          ))
        print(f"a={a} l={l} N={N} split={split} c0={c1[0]} parseval {int(round(parseval_lhs))}=={parseval_rhs} orders={order_counts}")

    # non-determination exhibit: l=3, a=4, canonical vs adversarial
    l, a = 3, 4
    ev = []
    for p in range(3, CHECKPOINT_X+1):
        if is_p[p] and (p-1) % 6 == 0:
            t = full_dlog(least_prim_root(p), 4, p) % 6
            ev.append((p, t))
    def stats(twist):
        z = cmath.exp(2j*math.pi/6)
        S = {j: sum(z**((j*twist(t)*t) % 6) for (_, t) in ev) for j in range(6)}
        return dict(sumNorms_excl_jl=sum(abs(S[j]) for j in range(6) if j not in (0,3)),
                    norm1=abs(S[1]), dev4=sum(abs(S[j]) for j in range(6) if j not in (0,3))/6)
    canon = stats(lambda t: 1); adv = stats(lambda t: 5 if t == 4 else 1)
    oc = {}
    for (_, t) in ev:
        o = 6//math.gcd(t, 6) if t else 1
        oc[o] = oc.get(o, 0)+1
    nondet = dict(l=3, a=4, X=CHECKPOINT_X, N=len(ev),
                  order_counts={str(k): v for k, v in oc.items()},
                  splitCount=sum(1 for (_, t) in ev if t == 0),
                  canonical=canon, adversarial=adv)
    print("\nNON-DETERMINATION l=3 a=4:", nondet)

    # Phase187-style a_p = dlog_4(k) existence on AP primes (k=6, l=3 and 5)
    p187 = {}
    for (k, l) in [(6,3),(6,5),(10,3)]:
        tot = exist = 0
        for p in range(3, CHECKPOINT_X+1):
            if is_p[p] and (p-1) % (2*l) == 0 and k % p != 0:
                tot += 1
                # k in <4> mod p iff k^((p-1)/ord_p(4))==1; use subgroup test via order of 4:
                # cheaper: exists e with 4^e=k iff k^{(p-1)/gcd... } -- use full BSGS-free check:
                # <4> is unique subgroup of order ord_p(4); test k^{ord}... use: pow(k, ord4, p)==1 is necessary;
                # sufficiency: also check pow(k, (p-1)//d?) -- do brute dlog base4 (p<=10000 fine)
                x = 1; found = False
                for e in range(p-1):
                    if x == k % p: found = True; break
                    x = x*4 % p
                exist += 1 if found else 0
        p187[f"k={k},l={l}"] = dict(AP_primes=tot, dlog4_exists=exist)
    print("Phase187-style dlog_4(k) existence on AP primes:", p187)

    payload = dict(label="EVIDENCE ONLY; exact integer counts/tests, norms from exact counts",
                   cases=cases, mismatches_M1_M2=mismatches,
                   time_M1_events_s=round(time_m1,3), time_M2_events_s=round(time_m2,3),
                   nondetermination=nondet, phase187_dlog4_existence=p187,
                   runtime_s=round(time.time()-t_start,2))
    OUT.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
    print(f"\nmismatches M1/M2 = {mismatches}; written {OUT}; runtime {payload['runtime_s']}s")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
