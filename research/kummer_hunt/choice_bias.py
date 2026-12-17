#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Why canonical (least primitive root) a=4 fails to cancel; intrinsic data.

EVIDENCE ONLY, NEVER PROOF.

1) Decompose AP primes by least primitive root g0(p).  If g0(p)=2 then
   dlog_2(4)=2 exactly, so t_p(4) = 2 (mod 2l) for EVERY l.  2 is the least
   primitive root for a positive proportion of primes (Artin-type), so the
   class c_2 receives a macroscopic excess for a=4 -- linear, not sqrt,
   non-cancellation in every S_j.  For a=6,10 no such small-base identity
   holds and c_t look equidistributed (control).
2) Intrinsic (choice-free) statistics: splitCount c_0 and order-class counts.
   Their deviations from the equidistributed main term are ~sqrt(N)-sized
   (see table), i.e. the intrinsic split deviation DOES cancel where the
   norm-sum with least-root labelling does not.  The signed sum
   sum_{j} S_j = 2l*c_0 is intrinsic; bounding sum_j ||S_j|| throws away
   the cancellation between conjugate j's.
3) Generic choice: per-p random unit u_p mod (p-1), generator g0^{u_p}
   (ONE generator per p for all l simultaneously, as in Lean's construction
   where g is chosen from (ZMod p)^x alone).  Recompute the full
   level-range sum for several seeds.
"""
from __future__ import annotations
import cmath, json, math, random
from pathlib import Path
from kummer_survey import sieve, least_prim_root, full_dlog, prime_factors_distinct

OUT = Path(__file__).with_name("choice_bias.json")
XMAX = 10000

def main():
    is_p = sieve(XMAX)
    primes = [p for p in range(3, XMAX+1) if is_p[p]]
    g0 = {p: least_prim_root(p) for p in primes}
    tfull = {}
    for p in primes:
        for a in (4, 6, 10):
            tfull[(a, p)] = full_dlog(g0[p], a, p)

    report = {}

    # ---- 1) decomposition for l=3,5 a=4 ; controls a=6
    decomp = {}
    for (a, l) in [(4,3),(4,5),(4,7),(6,3)]:
        by_g = {}
        ct = [0]*(2*l)
        for p in primes:
            if (p-1) % (2*l) or a % p == 0: continue
            t = tfull[(a,p)] % (2*l); ct[t] += 1
            by_g.setdefault(g0[p], [0]*(2*l))[t] += 1
        top = {}
        for g in sorted(by_g)[:6]:
            top[str(g)] = dict(count=sum(by_g[g]), c_t=by_g[g])
        decomp[f"a={a},l={l}"] = dict(N=sum(ct), c_t=ct, by_least_root_top6=top,
                                      frac_g0_eq_2=by_g.get(2,[0])[0] and sum(by_g[2])/sum(ct) if 2 in by_g else 0)
        print(f"a={a} l={l} N={sum(ct)} c_t={ct}")
        for g in sorted(by_g)[:6]:
            print(f"   g0={g}: n={sum(by_g[g]):>4} c_t={by_g[g]}")
    report["decomposition"] = decomp

    # ---- 2) intrinsic deviations at X=10000, l small
    intrinsic = []
    for k, a in [(6,4),(6,6),(10,10)]:
        for l in [3,5,7,11,13]:
            ct = [0]*(2*l); ordc = {}
            N = 0
            for p in primes:
                if (p-1) % (2*l) or a % p == 0: continue
                t = tfull[(a,p)] % (2*l); ct[t] += 1; N += 1
                o = (2*l)//math.gcd(t, 2*l) if t else 1
                ordc[o] = ordc.get(o,0)+1
            # expected split fraction: a=4 -> 1/l ; a=k (generic) -> 1/(2l)
            denom = l if a == 4 else 2*l
            exp_split = N/denom
            intrinsic.append(dict(k=k, a=a, l=l, N=N, split=ct[0], expected_split=exp_split,
                                  split_dev=ct[0]-exp_split, split_dev_over_sqrtN=(ct[0]-exp_split)/math.sqrt(N) if N else None,
                                  order_counts={str(kk): vv for kk, vv in sorted(ordc.items())},
                                  c_t=ct))
            print(f"k={k} a={a} l={l} N={N} split={ct[0]} exp={exp_split:.1f} dev={ct[0]-exp_split:+.1f} dev/sqrtN={(ct[0]-exp_split)/math.sqrt(N):+.2f} orders={ordc}")
    report["intrinsic_X10000"] = intrinsic

    # ---- 3) generic random generator choice (one u_p per p), full level range
    # events with full t (not reduced) per (a,l): list of (p, tfull)
    events_full = {}
    for p in primes:
        for l in prime_factors_distinct((p-1)//2):
            if l < 3: continue
            for a in (4,6,10):
                t = tfull[(a,p)]
                if t is None: continue
                events_full.setdefault((a,l), []).append((p,t))

    def sumdev_random(k, X, seed):
        rng = random.Random(seed)
        u = {}
        for p in primes:
            if p > X: break
            while True:
                uu = rng.randrange(1, p-1)
                if math.gcd(uu, p-1) == 1: break
            u[p] = uu
        Lmax = int(math.sqrt(X)*math.log(X))
        tot4 = totk = 0.0
        for l in range(3, Lmax+1):
            if not is_p[l]: continue
            for a, which in [(4,'4'), (k,'k')]:
                c = [0]*(2*l)
                for (p,t) in events_full.get((a,l), []):
                    if p > X: break
                    v = pow(u[p] % (2*l), -1, 2*l) if math.gcd(u[p], 2*l)==1 else 1
                    c[(t*v) % (2*l)] += 1
                z = cmath.exp(2j*math.pi/(2*l))
                norms = []
                for j in range(2*l):
                    s = sum(ct*z**((j*tt)%(2*l)) for tt,ct in enumerate(c) if ct)
                    norms.append(abs(s))
                if which == '4':
                    tot4 += sum(norms[j] for j in range(2*l) if j not in (0,l))/(2*l)
                else:
                    totk += sum(norms[j] for j in range(2*l) if j != 0)/(2*l)
        return tot4, totk

    rand = []
    for (X, seeds) in [(1000,[1,2,3]), (10000,[1,2,3])]:
        for seed in seeds:
            t4, tk = sumdev_random(6, X, seed)
            tot = t4+tk; bound = X/(math.log(X)**2)
            rand.append(dict(k=6, X=X, seed=seed, sumDev4=t4, sumDevk=tk, sumDev=tot,
                             X_over_log2=bound, ratio=tot/bound))
            print(f"RANDOM-CHOICE k=6 X={X} seed={seed}: sumDev4={t4:.1f} sumDevk={tk:.1f} total={tot:.1f} X/log^2={bound:.1f} ratio={tot/bound:.2f}")
    report["random_choice_levelrange"] = rand
    OUT.write_text(json.dumps(report, indent=1)+"\n", encoding="utf-8")
    print(f"written {OUT}")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
