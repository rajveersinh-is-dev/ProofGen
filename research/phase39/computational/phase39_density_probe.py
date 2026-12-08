#!/usr/bin/env python3
"""Phase 39 S1: P_k density probe (base 4).

Computes, stdlib only:
 1. Level-l local factors L_l (independent-symbol model) for odd l, product.
 2. L_2(k) under 2-adic model: p odd, e=v2(p-1)~P(e)=2^-e (e>=1),
    S_q = log_g q uniform mod 2^(e-1) independent (q=2,3,5), sign term for -1.
    alpha = min(e, v2(2*S_2)), beta = min(e, v2(v)) with v the analogous
    log_g k expression mod 2^e (only residues mod 2^(e-1) matter for capped
    valuations, plus the deterministic log_g(-1)=2^(e-1) mod 2^e term).
    Exact enumeration over residues mod 2^(e-1) for e<=10, tail bound 2^-10.
    Also naive independent-geometric L_2 for comparison.
 3. Empirical densities #{P_k <= X}/pi(X) for k in {36,18,10,6,-30}
    at X up to 2e6 (sieve + spf orders), R(X)=sum 1/p slopes,
    fixed-d sector counts (d<=60 total count up to Xmax, and max d),
    index-j shares, and per-level-l empirical success rates
    (v_l(ord_p(4)) == v_l(ord_p(k))) for l in {2,3,5,7,11,13}.
Output: phase39_density_probe.json next to this script.
"""
import json, math, os, time
from fractions import Fraction
from itertools import product as iproduct

KS = [36, 18, 10, 6, -30]
XMAX = 2_000_000
CHECKPOINTS = [10**4, 10**5, 5*10**5, 10**6, 2*10**6]
LEVELS = [2, 3, 5, 7, 11, 13]

def primes_upto(n):
    spf = list(range(n+1))
    for i in range(2, int(n**0.5)+1):
        if spf[i] == i:
            for j in range(i*i, n+1, i):
                if spf[j] == j:
                    spf[j] = i
    is_p = bytearray(b"\x01")*(n+1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(n**0.5)+1):
        if is_p[i]:
            is_p[i*i:n+1:i] = b"\x00"*(((n - i*i)//i)+1)
    return [i for i in range(2, n+1) if is_p[i]], spf

def factorize(n, spf):
    f = {}
    while n > 1:
        q = spf[n]; e = 0
        while n % q == 0:
            n //= q; e += 1
        f[q] = e
    return f

def order_mod(a, p, fac):
    a %= p
    if a == 0: return 0
    o = p-1
    for q, e in fac.items():
        for _ in range(e):
            if pow(a, o//q, p) == 1: o //= q
            else: break
    return o

def v_p_int(n, l):
    c = 0
    while n % l == 0 and n != 0:
        n //= l; c += 1
    return c

# ---------- 1. odd local factors (independent model) ----------
def L_odd(l):
    # derived in report: 1 - 2/(l^2-1) + 2/((l+1)(l^3-1))
    return 1.0 - 2.0/(l*l-1) + 2.0/((l+1)*(l**3-1))

def odd_product(upto=100000):
    # primes up to upto via simple sieve
    sieve = bytearray(b"\x01")*(upto+1); sieve[0:2]=b"\x00\x00"
    for i in range(2, int(upto**0.5)+1):
        if sieve[i]: sieve[i*i:upto+1:i]=b"\x00"*(((upto-i*i)//i)+1)
    prod = 1.0; parts=[]
    for l in range(3, upto+1):
        if sieve[l]:
            f = L_odd(l); prod *= f
            if l <= 13: parts.append((l, f))
    return prod, parts

# ---------- 2. L_2(k) 2-adic enumeration ----------
# model vars S2,S3,S5 uniform mod 2^(e-1) (e>=2; e=1 special: mod 1 = trivial,
# capped valuations are min(1, v2(.)): alpha'=1 always (2*S2 even),
# beta' = 1 iff v even i.e. beta>=1 iff log_g k even; with e=1, p=3 mod4,
# log_g(-1)=(p-1)/2 odd, primes logs mod2 are the Legendre symbols - handled
# by enumeration mod 2^1=2 for safety by treating residues mod 2^e below.)
# Cleaner: enumerate Si uniform mod 2^e, compute v2 of expressions as integers
# in [0,2^e), cap at e (v2(0):=e). For e<=8, 256^3 too big for -30; restrict
# variables actually appearing in k. e<=7 =>128^3=2M per k worst, ok borderline;
# use e<=6 exact + tail-weighted estimate with Monte Carlo for e=7..12 seeded.
import random
def cap_v2(x, mod_exp):
    # x in [0, 2^mod_exp); capped valuation min(mod_exp, v2(x)), v2(0)=mod_exp
    if x % (1 << mod_exp) == 0: return mod_exp
    return (x & -x).bit_length()-1

def exprs(k):
    # returns dict var->coeff for log_g k in terms of S2,S3,S5, plus sign flag
    if k == 36:  return {(2,):2,(3,):2}, False
    if k == 18:  return {(2,):1,(3,):2}, False
    if k == 10:  return {(2,):1,(5,):1}, False
    if k == 6:   return {(2,):1,(3,):1}, False
    if k == -30: return {(2,):1,(3,):1,(5,):1}, True
    raise ValueError(k)

def L2_model(k, emax_exact=6, seed=12345):
    coeffs, sign = exprs(k)
    vars_ = sorted({v[0] for v in coeffs})
    total = 0.0; tail_w = 0.0
    per_e = {}
    for e in range(1, emax_exact+1):
        mod = 1 << e
        cnt = 0; ok = 0
        for tup in iproduct(range(mod), repeat=len(vars_)):
            S = dict(zip(vars_, tup))
            u = (2*S[2]) % mod
            v = sum(c*S[q] for (q,), c in coeffs.items()) % mod
            if sign: v = (v + (1 << (e-1))) % mod  # log_g(-1) = 2^(e-1) mod 2^e
            a = cap_v2(u, e); b = cap_v2(v, e)
            cnt += 1; ok += (a == b)
        p_e = 2.0**(-e)
        per_e[e] = ok/cnt
        total += p_e * (ok/cnt)
        tail_w += p_e
    # tail e>emax: Monte Carlo
    rng = random.Random(seed)
    trials = 400000; ok = 0
    for _ in range(trials):
        # sample e with P(e)=2^-e conditioned e>emax: e=emax+Geom
        e = emax_exact + 1
        while rng.random() < 0.5: e += 1
        mod = 1 << e
        S = {q: rng.randrange(mod) for q in vars_}
        u = (2*S[2]) % mod
        v = sum(c*S[q] for (q,), c in coeffs.items()) % mod
        if sign: v = (v + (1 << (e-1))) % mod
        ok += (cap_v2(u, e) == cap_v2(v, e))
    tail_p = 1.0 - tail_w  # = 2^-emax
    tail_rate = ok/trials
    total += tail_p * tail_rate
    return {"L2_2adic_model": total, "per_e_exact": {str(e): per_e[e] for e in per_e},
            "tail_e_gt": emax_exact, "tail_weight": tail_p, "tail_rate_mc": tail_rate,
            "tail_rate_mc_se": math.sqrt(tail_rate*(1-tail_rate)/trials)}

def L2_naive_indep(k):
    # alpha>=1 geom P(a)=2^-(a-1) (a>=1, capped), beta: if k square: same;
    # else P(b=0)=1/2, P(b)=2^-(b+1) b>=1. Enumerate e,a,b exact series numerically.
    square = (k == 36)
    tot = 0.0
    for e in range(1, 80):
        pe = 2.0**(-e)
        # P(alpha=a)=2^-a for 1<=a<e; P(alpha>=e)=2^-(e-1) (alpha=1+v2(S))
        pa = {a: 2.0**(-a) for a in range(1, e)}; pa[e] = 2.0**(-(e-1)) if e >= 1 else 1.0
        if square:
            pb = dict(pa)
        else:
            pb = {0: 0.5}
            for b in range(1, e): pb[b] = 2.0**(-(b+1))
            pb[e] = 2.0**(-e)
        s = sum(pa[a]*pb.get(a, 0.0) for a in pa)
        tot += pe * s
    return tot

def main():
    t0 = time.time()
    odd_prod, odd_parts = odd_product(100000)
    print("odd product (<=1e5):", odd_prod, odd_parts, flush=True)
    l2 = {}
    for k in KS:
        r = L2_model(k); r["L2_naive_indep"] = L2_naive_indep(k)
        r["delta_model_2adic"] = r["L2_2adic_model"] * odd_prod
        r["delta_model_naive"] = r["L2_naive_indep"] * odd_prod
        l2[str(k)] = r
        print(k, r, flush=True)

    primes, spf = primes_upto(XMAX)
    pi_at = {}; c = 0; pset = set(primes)
    # checkpoint pi via pointer
    cp = {}
    idx = 0
    for X in CHECKPOINTS:
        while idx < len(primes) and primes[idx] <= X: idx += 1
        cp[X] = idx

    tracks = {k: {"cnt":0, "R":0.0, "snaps":[], "dcount_le60":0, "dmax_seen":0,
                  "index_counts":{1:0,2:0,3:0,4:0}, "index_le10":0,
                  "level_ok":{l:0 for l in LEVELS}, "level_tot":{l:0 for l in LEVELS}}
              for k in KS}
    recip_all = {}
    for X in CHECKPOINTS:
        recip_all[X] = sum(1.0/p for p in primes[:cp[X]])
    prime_data = []
    for p in primes:
        if p < 3: continue
        fac = factorize(p-1, spf)
        prime_data.append((p, fac))
    cp_i = 0
    def snap_all():
        X = CHECKPOINTS[cp_i]
        for k in KS:
            t = tracks[k]
            t["snaps"].append({"X":X, "pi":cp[X], "adm":t["cnt"],
                               "density": t["cnt"]/cp[X] if cp[X] else 0,
                               "R": t["R"], "R_over_loglog": t["R"]/math.log(math.log(X)) if X>3 else 0})
    for (p, fac) in prime_data:
        while cp_i < len(CHECKPOINTS) and p > CHECKPOINTS[cp_i]:
            snap_all(); cp_i += 1
        o4 = order_mod(4, p, fac)
        oks = {k: (k % p != 0 and order_mod(k, p, fac) == o4) for k in KS}
        for k in KS:
            if not oks[k]: continue
            t = tracks[k]; t["cnt"] += 1; t["R"] += 1.0/p
            if o4 <= 60: t["dcount_le60"] += 1
            t["dmax_seen"] = max(t["dmax_seen"], o4)
            j = (p-1)//o4 if o4 else 0
            if j in t["index_counts"]: t["index_counts"][j] += 1
            if j <= 10: t["index_le10"] += 1
        # level rates over all odd primes p not dividing k (per k differs only by p|k)
        for k in KS:
            if k % p == 0: continue
            t = tracks[k]; okk = order_mod(k, p, fac)
            for l in LEVELS:
                t["level_tot"][l] += 1
                if v_p_int(o4, l) == v_p_int(okk, l): t["level_ok"][l] += 1
    while cp_i < len(CHECKPOINTS):
        snap_all(); cp_i += 1

    out_tracks = {}
    for k in KS:
        t = tracks[k]
        xs = [math.log(math.log(s["X"])) for s in t["snaps"]]
        ys = [s["R"] for s in t["snaps"]]
        # slope last two checkpoints
        slope_last = (ys[-1]-ys[-2])/(xs[-1]-xs[-2]) if len(ys) >= 2 else 0
        out_tracks[str(k)] = {
            "final": t["snaps"][-1],
            "R_slope_last_segment": slope_last,
            "snaps": t["snaps"],
            "count_d_le_60_up_to_XMAX": t["dcount_le60"],
            "dmax_seen": t["dmax_seen"],
            "index_counts_1_2_3_4": {str(j): t["index_counts"][j] for j in (1,2,3,4)},
            "index_le10_count": t["index_le10"],
            "level_success_rate": {str(l): t["level_ok"][l]/t["level_tot"][l] for l in LEVELS},
            "level_model_L": {str(l): (L2_model if False else None) for l in []},
        }
        out_tracks[str(k)]["level_model_L_odd"] = {str(l): L_odd(l) for l in LEVELS if l != 2}
        out_tracks[str(k)]["level_model_L2"] = l2[str(k)]["L2_2adic_model"]
        print(k, out_tracks[str(k)]["final"], "slope", slope_last,
              "levels", out_tracks[str(k)]["level_success_rate"], flush=True)

    out = {"meta":{"XMAX":XMAX, "checkpoints":CHECKPOINTS, "pi_at":cp,
                   "recip_all_at":recip_all, "runtime_s": time.time()-t0},
           "odd_product_le_1e5_indep_model": odd_prod,
           "odd_parts": odd_parts,
           "l2_models": l2,
           "tracks": out_tracks}
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "phase39_density_probe.json")
    with open(path, "w") as f: json.dump(out, f, indent=1)
    print("wrote", path, "runtime", time.time()-t0)

if __name__ == "__main__":
    main()
