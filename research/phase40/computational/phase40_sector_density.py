#!/usr/bin/env python3
"""Phase 40 S1: j=2 index-sector density for base-4 P_k.

Stdlib only. Computes:
 1. Naive (independent-tower) odd product for the j=2 sector:
      prod_{odd primes l} (1 - (2l-1)/(l^2 (l-1)))
    with primes up to 100000 and a crude tail bound.
 2. Exact rational 2-factors L2^(2)(k) in the independent 2-adic model
    (e=1 weight 1/2; e=2 weight 1/4; e>=3 weight 1/4; S_q mod 4 enumerated).
    Condition: min(e, v2(ind 4)) = min(e, v2(ind k)) = 1.
 3. Empirical enumeration to XMAX (default 2e6): densities of P_k, of the
    j=2 sector, of C2, of the l=3 j=2-condition, their joint density;
    per-odd-l failure rates for the j=2 sector; a counterexample search
    for the single-index (gcd) inclusion-exclusion.
Output: phase40_sector_density.json next to this script.
"""
import json, math, os, sys, time
from fractions import Fraction
from itertools import product as iproduct

KS = [36, 18, 10, 6, -30]
XMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 2_000_000
CHECKPOINTS = [x for x in (10**5, 5*10**5, 10**6, 2*10**6) if x <= XMAX]
if not CHECKPOINTS or CHECKPOINTS[-1] != XMAX:
    CHECKPOINTS.append(XMAX)
ODD_LS = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]

# Phase 39 S1 reference values (phase39_density_probe.json)
PHASE39 = {
    36: {"L2_Pk_2adic": 0.714272724609375, "odd_prod_Pk": 0.6376381649207101},
    18: {"L2_Pk_2adic": 0.339287490234375, "odd_prod_Pk": 0.6376381649207101},
    10: {"L2_Pk_2adic": 0.3571372216796875, "odd_prod_Pk": 0.6376381649207101},
    6:  {"L2_Pk_2adic": 0.3571372216796875, "odd_prod_Pk": 0.6376381649207101},
    -30: {"L2_Pk_2adic": 0.3571493310546875, "odd_prod_Pk": 0.6376381649207101},
}

def sieve_primes(n):
    bs = bytearray(b"\x01") * (n + 1)
    bs[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if bs[i]:
            bs[i * i:n + 1:i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if bs[i]]

def factorize(n, small_primes):
    """return dict prime->exp of n by trial division with small_primes."""
    f = {}
    rem = n
    for q in small_primes:
        if q * q > rem:
            break
        if rem % q == 0:
            e = 0
            while rem % q == 0:
                rem //= q
                e += 1
            f[q] = e
    if rem > 1:
        f[rem] = 1
    return f

def order_mod(a, p, fac):
    a %= p
    o = p - 1
    for q, e in fac.items():
        for _ in range(e):
            if pow(a, o // q, p) == 1:
                o //= q
            else:
                break
    return o

def vp_int(n, l):
    c = 0
    while n % l == 0:
        n //= l
        c += 1
    return c

# ---------- 1. odd product for j=2 ----------
def odd_product_j2(upto=100000):
    primes = sieve_primes(upto)
    prod = 1.0
    parts = {}
    for l in primes:
        if l == 2:
            continue
        f = 1.0 - (2 * l - 1) / (l * l * (l - 1))
        prod *= f
        if l in ODD_LS:
            parts[l] = f
    # tail bound: for l>upto, x_l=(2l-1)/(l^2(l-1)) < 2/l^2 * (something<1.01 for l>=3: (2l-1)/(2(l-1))<1.01..)
    # crude: sum_{l>upto} x_l <= sum_{n>upto} 3/n^2 <= 3/upto ; prod_tail in [exp(-S/(1-...)),1]
    tail_ub = 3.0 / upto
    tail_lb_factor = math.exp(-tail_ub / max(1e-12, 1 - tail_ub))
    return prod, parts, {"tail_sum_bound": tail_ub, "tail_factor_lower": tail_lb_factor}

# ---------- 2. exact rational 2-factors ----------
def exprs(k):
    if k == 36:  return {2: 2, 3: 2}, False
    if k == 18:  return {2: 1, 3: 2}, False
    if k == 10:  return {2: 1, 5: 1}, False
    if k == 6:   return {2: 1, 3: 1}, False
    if k == -30: return {2: 1, 3: 1, 5: 1}, True
    raise ValueError(k)

def L2_j2_exact(k):
    """Independent 2-adic model. Regimes e=1 (w=1/2), e=2 (w=1/4), e>=3 (w=1/4).
    For e>=2, C2 for base a: v2(ind a)=1, i.e. ind a = 2 mod 4.
    For e=1, C2: ind a even (a = quadratic residue).
    ind4 = 2*S2; indk = sum c_q S_q (+ 2^(e-1) sign term if k<0).
    Enumerate S_q mod 4 (e>=2) / mod 2 (e=1, embedded in mod4 enumeration)."""
    coeffs, sign = exprs(k)
    vars_ = sorted(set(coeffs) | {2})
    # e=1: need indk even; ind4=2S2 always even.
    cnt = ok = 0
    for tup in iproduct(range(2), repeat=len(vars_)):
        S = dict(zip(vars_, tup))
        v = sum(c * S[q] for q, c in coeffs.items()) + (1 if sign else 0)  # log_g(-1)=1 mod 2
        cnt += 1
        ok += (v % 2 == 0)
    p_e1 = Fraction(ok, cnt)
    def rate_ge2(sign_term_mod4):
        cnt = ok = 0
        for tup in iproduct(range(4), repeat=len(vars_)):
            S = dict(zip(vars_, tup))
            u = (2 * S[2]) % 4
            v = (sum(c * S[q] for q, c in coeffs.items()) + sign_term_mod4) % 4
            cnt += 1
            ok += (u == 2 and v == 2)
        return Fraction(ok, cnt)
    p_e2 = rate_ge2(2 if sign else 0)      # e=2: 2^(e-1)=2 mod 4
    p_e3 = rate_ge2(0)                     # e>=3: 2^(e-1)=0 mod 4
    total = Fraction(1, 2) * p_e1 + Fraction(1, 4) * p_e2 + Fraction(1, 4) * p_e3
    return {"p_e1": str(p_e1), "p_e2": str(p_e2), "p_e_ge3": str(p_e3),
            "L2_j2": str(total), "L2_j2_float": float(total)}

def main():
    t0 = time.time()
    odd_prod, odd_parts, tail_info = odd_product_j2(100000)
    print("odd product j2 (<=1e5):", odd_prod, odd_parts, tail_info, flush=True)

    l2 = {}
    model = {}
    for k in KS:
        r = L2_j2_exact(k)
        l2[str(k)] = r
        delta2_model = r["L2_j2_float"] * odd_prod
        delta_model = PHASE39[k]["L2_Pk_2adic"] * PHASE39[k]["odd_prod_Pk"]
        model[str(k)] = {
            "L2_j2_float": r["L2_j2_float"],
            "delta_j2_model_indep": delta2_model,
            "delta_Pk_model_phase39": delta_model,
            "share_j2_model": delta2_model / delta_model,
        }
        print(k, r, model[str(k)], flush=True)

    primes = sieve_primes(XMAX)
    small_primes = [p for p in primes if p <= 3000]
    pi_at = {}
    idx = 0
    for X in CHECKPOINTS:
        while idx < len(primes) and primes[idx] <= X:
            idx += 1
        pi_at[X] = idx

    tracks = {k: {
        "cnt_Pk": 0, "cnt_j2": 0, "cnt_C2": 0, "cnt_pass3": 0, "cnt_C2_pass3": 0,
        "cnt_pass5": 0, "cnt_C2_pass5": 0,
        "bad": {l: 0 for l in ODD_LS}, "tot": 0,
        "snaps": [],
        "gcd_sector_counterexample": None,   # both j even, gcd(odd parts)=1, not j=2 both
        "first_j2_example": None,
    } for k in KS}

    cp_i = 0
    def snap_all():
        X = CHECKPOINTS[cp_i]
        for k in KS:
            t = tracks[k]
            pi = pi_at[X]
            t["snaps"].append({
                "X": X, "pi": pi, "tot_eligible": t["tot"],
                "cnt_Pk": t["cnt_Pk"], "density_Pk": t["cnt_Pk"] / pi if pi else 0,
                "cnt_j2": t["cnt_j2"], "density_j2": t["cnt_j2"] / pi if pi else 0,
                "density_C2": t["cnt_C2"] / pi if pi else 0,
                "density_pass3_j2cond": t["cnt_pass3"] / pi if pi else 0,
                "density_C2_and_pass3": t["cnt_C2_pass3"] / pi if pi else 0,
                "density_pass5_j2cond": t["cnt_pass5"] / pi if pi else 0,
                "density_C2_and_pass5": t["cnt_C2_pass5"] / pi if pi else 0,
            })

    for p in primes:
        if p < 3:
            continue
        fac = factorize(p - 1, small_primes)
        o4 = order_mod(4, p, fac)
        j4 = (p - 1) // o4
        v2_j4 = vp_int(j4, 2)
        v3_j4 = vp_int(j4, 3)
        for k in KS:
            if k % p == 0:
                continue
            t = tracks[k]
            t["tot"] += 1
            ok = order_mod(k % p, p, fac)
            jk = (p - 1) // ok
            if ok == o4:
                t["cnt_Pk"] += 1
            if o4 == (p - 1) // 2 and ok == (p - 1) // 2:
                t["cnt_j2"] += 1
                if t["first_j2_example"] is None:
                    t["first_j2_example"] = {"p": p, "legendre_k": pow(k % p, (p - 1) // 2, p)}
            c2 = (v2_j4 == 1 and vp_int(jk, 2) == 1)
            pass3 = (v3_j4 == 0 and vp_int(jk, 3) == 0)
            pass5 = (j4 % 5 != 0 and jk % 5 != 0)
            if c2:
                t["cnt_C2"] += 1
            if pass3:
                t["cnt_pass3"] += 1
            if c2 and pass3:
                t["cnt_C2_pass3"] += 1
            if pass5:
                t["cnt_pass5"] += 1
            if c2 and pass5:
                t["cnt_C2_pass5"] += 1
            for l in ODD_LS:
                if j4 % l == 0 or jk % l == 0:
                    t["bad"][l] += 1
            # gcd-sector counterexample to single-sum formula
            if t["gcd_sector_counterexample"] is None and v2_j4 >= 1 and vp_int(jk, 2) >= 1:
                j4o = j4 >> v2_j4
                jko = jk >> vp_int(jk, 2)
                if math.gcd(j4o, jko) == 1 and not (j4 == 2 and jk == 2):
                    t["gcd_sector_counterexample"] = {
                        "p": p, "j4": j4, "jk": jk, "ord4": o4, "ordk": ok}

        while cp_i < len(CHECKPOINTS) and p > CHECKPOINTS[cp_i]:
            snap_all()
            cp_i += 1
    while cp_i < len(CHECKPOINTS):
        snap_all()
        cp_i += 1

    out_tracks = {}
    for k in KS:
        t = tracks[k]
        pi = pi_at[XMAX]
        bad_rates = {str(l): t["bad"][l] / pi for l in ODD_LS}
        bad_model = {str(l): (2 * l - 1) / (l * l * (l - 1)) for l in ODD_LS}
        final = t["snaps"][-1]
        # (2,3)/(2,5)-joint-corrected model (see report §3.3):
        # 36: joint23=5/12; 6: joint23=35/144; 18: joint23=13/72 (naive);
        # 10: joint25=29/100; -30: naive (no forcing).
        prod_ge5 = odd_prod / (13.0 / 18.0)
        prod_ne5 = odd_prod / 0.91
        corrected = {
            36: (5.0 / 12.0) * prod_ge5,
            18: (13.0 / 72.0) * prod_ge5,
            10: (29.0 / 100.0) * prod_ne5,
            6: (35.0 / 144.0) * prod_ge5,
            -30: model[str(k)]["delta_j2_model_indep"],
        }[k]
        out_tracks[str(k)] = {
            "corrected_delta_j2_model": corrected,
            "prod_ge5_j2": prod_ge5,
            "prod_ne5_j2": prod_ne5,
            "final": final,
            "share_j2_empirical": final["cnt_j2"] / final["cnt_Pk"] if final["cnt_Pk"] else 0,
            "bad_l_empirical": bad_rates,
            "bad_l_model_1_minus_Ll_j2": bad_model,
            "joint_23": {
                "density_C2_emp": final["density_C2"],
                "density_pass3_emp": final["density_pass3_j2cond"],
                "density_both_emp": final["density_C2_and_pass3"],
                "product_marginals_emp": final["density_C2"] * final["density_pass3_j2cond"],
                "ratio_both_over_product": (final["density_C2_and_pass3"] /
                    (final["density_C2"] * final["density_pass3_j2cond"]))
                    if final["density_C2"] * final["density_pass3_j2cond"] > 0 else None,
                "L2_j2_model": model[str(k)]["L2_j2_float"],
                "L3_j2_model": 1 - (2 * 3 - 1) / (9 * 2),
            },
            "joint25": {
                "density_pass5_emp": final["density_pass5_j2cond"],
                "density_both_emp": final["density_C2_and_pass5"],
                "product_marginals_emp": final["density_C2"] * final["density_pass5_j2cond"],
                "ratio_both_over_product": (final["density_C2_and_pass5"] /
                    (final["density_C2"] * final["density_pass5_j2cond"]))
                    if final["density_C2"] * final["density_pass5_j2cond"] > 0 else None,
                "L5_j2_model": 0.91,
            },
            "gcd_sector_counterexample": t["gcd_sector_counterexample"],
            "first_j2_example": t["first_j2_example"],
            "snaps": t["snaps"],
        }
        print(k, out_tracks[str(k)]["final"], "share", out_tracks[str(k)]["share_j2_empirical"], flush=True)
        print("  bad:", {l: (round(bad_rates[str(l)], 5), round(bad_model[str(l)], 5)) for l in ODD_LS}, flush=True)
        print("  joint23:", out_tracks[str(k)]["joint_23"], flush=True)
        print("  joint25:", out_tracks[str(k)]["joint25"], flush=True)
        print("  gcd-counterex:", t["gcd_sector_counterexample"], "first_j2:", t["first_j2_example"], flush=True)

    out = {
        "meta": {"XMAX": XMAX, "checkpoints": CHECKPOINTS, "pi_at": pi_at,
                 "runtime_s": time.time() - t0},
        "odd_product_j2_le_1e5_indep": odd_prod,
        "odd_parts_j2": {str(l): v for l, v in odd_parts.items()},
        "odd_tail_info": tail_info,
        "odd_product_Pk_phase39": 0.6376381649207101,
        "L2_j2_exact_indep": l2,
        "model_densities": model,
        "tracks": out_tracks,
    }
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "phase40_sector_density.json")
    with open(path, "w") as f:
        json.dump(out, f, indent=1)
    print("wrote", path, "runtime", time.time() - t0, flush=True)

if __name__ == "__main__":
    main()
