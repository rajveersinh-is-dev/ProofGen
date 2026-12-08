#!/usr/bin/env python3
"""Phase 20 (S3): reciprocal-divergence computational attack.

Recomputes, independently of Phases 17/18, for the same ten parameter sets
(base 4/even k and base 2/odd k) up to X = 10^6:
  * admissible count and natural density  #{p in P_k, p<=X} / pi(X),
  * R(X) = sum_{p in P_k, p<=X} 1/p            (elementary reduction target),
  * S(X) = sum_{p in P_k, p<=X} 1/phi(d_p)      (Phase 17/18 series, cross-check),
  * contributions to S and R from candidate subsequences
    (prime order, prime-power order, d_p <= p^alpha, d_p | fixed D,
     bounded index (p-1)/d_p, smooth/rough order, phi(d_p)/d_p <= 1/2),
    at final X and (S only) at checkpoints,
  * fixed-modulus AP fractions: for moduli M, the fraction of primes
    p == a (mod M) that are admissible (tests "AP subset of P_k"),
  * cyclotomic gcd data: g_d = gcd(Phi_d(a), Phi_d(k)) for d <= 60,
    and which d admit a verified prime divisor p of g_d with
    ord_p(a) = ord_p(k) = d  ("one admissible prime of exact order d").

Standard library only.  Deterministic.  Runtime target < 10 minutes.
Output: phase20_reciprocal_attack.json next to this script.
"""
import json
import math
import os
import time
from fractions import Fraction

XMAX = 1_000_000
CHECKPOINTS = [1000, 10000, 50000, 100000, 200000, 500000, 1000000]
TRACKS = [  # (base a, k) -- Phase 17 (a=4) and Phase 18 (a=2) parameter sets
    (4, 18), (4, 36), (4, 10), (4, -30), (4, -6),
    (2, -3), (2, 5), (2, 9), (2, 27), (2, -7),
]
# Phase 17/18 reported values at X=10^6 for cross-validation (6 dp in reports).
EXPECTED = {
    (4, 18): (15296, 1.661870), (4, 36): (31267, 3.258198),
    (4, 10): (17139, 2.657895), (4, -30): (16887, 2.090446),
    (4, -6): (17452, 2.363824),
    (2, -3): (22164, 2.531075), (2, 5): (21420, 2.243511),
    (2, 9): (17603, 1.936615), (2, 27): (19448, 1.983913),
    (2, -7): (21247, 3.064505),
}
AP_MODULI = [3, 5, 8, 12, 16, 20, 24, 30, 60]
GCD_DMAX = 60
SUBCATS = [
    "d_prime", "d_prime_power", "d_not_prime",
    "d_le_100", "d_le_1000", "d_le_10000",
    "d_le_sqrt_p", "d_le_p_pow_075", "d_le_p_pow_09",
    "d_dvd_720", "d_dvd_30030",
    "index_le_2", "index_le_10", "index_le_100",
    "d_smooth10", "d_smooth100", "d_rough100",
    "phi_ratio_le_half",
]
WATCHED = ["all", "d_prime", "d_prime_power", "d_le_sqrt_p",
           "d_le_p_pow_075", "index_le_10"]


def linfit(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    sxy = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    sxx = sum((x - mx) ** 2 for x in xs)
    slope = sxy / sxx if sxx else 0.0
    inter = my - slope * mx
    ss_res = sum((y - (slope * x + inter)) ** 2 for x, y in zip(xs, ys))
    ss_tot = sum((y - my) ** 2 for y in ys)
    r2 = 1.0 - ss_res / ss_tot if ss_tot else 0.0
    return {"slope": slope, "intercept": inter, "r2": r2}


def main():
    t0 = time.time()
    # ---------- sieve: spf, primes, pi ----------
    spf = list(range(XMAX + 1))
    for i in range(2, int(XMAX ** 0.5) + 1):
        if spf[i] == i:
            step = i
            start = i * i
            for j in range(start, XMAX + 1, step):
                if spf[j] == j:
                    spf[j] = i
    is_prime = bytearray(b"\x01") * (XMAX + 1)
    is_prime[0:2] = b"\x00\x00"
    for i in range(2, int(XMAX ** 0.5) + 1):
        if is_prime[i]:
            is_prime[i * i:XMAX + 1:i] = b"\x00" * ((XMAX - i * i) // i + 1)
    primes = [i for i in range(2, XMAX + 1) if is_prime[i]]
    pi_at = {}
    c = 0
    pset = set(primes)
    for x in range(XMAX + 1):
        if x in pset:
            c += 1
        if x in CHECKPOINTS:
            pi_at[x] = c

    def factorize(n):
        f = {}
        while n > 1:
            q = spf[n]
            e = 0
            while n % q == 0:
                n //= q
                e += 1
            f[q] = e
        return f

    def totient_from_fac(f):
        r = 1
        for q, e in f.items():
            r *= (q - 1) * q ** (e - 1)
        return r

    def order_mod(a, p, fac_pm1):
        """Multiplicative order of a mod p (a coprime to p), fac_pm1 = factorize(p-1)."""
        a %= p
        if a == 0:
            return 0
        o = p - 1
        for q, e in fac_pm1.items():
            for _ in range(e):
                if pow(a, o // q, p) == 1:
                    o //= q
                else:
                    break
        return o

    def d_info(d):
        f = factorize(d) if d > 1 else {}
        keys = sorted(f)
        return {
            "is_prime": 1 in f.values() and len(f) == 1 and keys == [d],
            "is_prime_power": len(f) == 1,
            "lpf": keys[-1] if keys else 1,       # largest prime factor
            "spf": keys[0] if keys else d,        # smallest prime factor
            "fac": f,
        }

    # ---------- per-prime data ----------
    prime_data = []  # (p, fac_pm1, ord2, ord4, phi_ord2, phi_ord4, info2, info4)
    recip_all_prefix = {}  # checkpoint -> sum_{primes<=X} 1/p (computed after loop)
    for p in primes:
        fac = factorize(p - 1)
        o2 = order_mod(2, p, fac)
        o4 = order_mod(4, p, fac)
        prime_data.append((p, fac, o2, o4,
                           totient_from_fac(factorize(o2)) if o2 > 0 else 1,
                           totient_from_fac(factorize(o4)) if o4 > 0 else 1,
                           d_info(o2), d_info(o4)))
    # sum_{primes <= X} 1/p at checkpoints
    run = 0.0
    idx = 0
    for cp in CHECKPOINTS:
        while idx < len(primes) and primes[idx] <= cp:
            run += 1.0 / primes[idx]
            idx += 1
        recip_all_prefix[cp] = run

    def cats_for(p, d, phi_d, info):
        cats = []
        if info["is_prime"]:
            cats.append("d_prime")
        else:
            cats.append("d_not_prime")
        if info["is_prime_power"]:
            cats.append("d_prime_power")
        if d <= 100:
            cats.append("d_le_100")
        if d <= 1000:
            cats.append("d_le_1000")
        if d <= 10000:
            cats.append("d_le_10000")
        if d * d <= p:
            cats.append("d_le_sqrt_p")
        if d ** 4 <= p ** 3:
            cats.append("d_le_p_pow_075")
        if d ** 10 <= p ** 9:
            cats.append("d_le_p_pow_09")
        if 720 % d == 0:
            cats.append("d_dvd_720")
        if 30030 % d == 0:
            cats.append("d_dvd_30030")
        idx_pm1 = (p - 1) // d if d else 0
        if idx_pm1 <= 2:
            cats.append("index_le_2")
        if idx_pm1 <= 10:
            cats.append("index_le_10")
        if idx_pm1 <= 100:
            cats.append("index_le_100")
        if info["lpf"] <= 10:
            cats.append("d_smooth10")
        if info["lpf"] <= 100:
            cats.append("d_smooth100")
        if info["spf"] > 100:
            cats.append("d_rough100")
        if 2 * phi_d <= d:
            cats.append("phi_ratio_le_half")
        return cats

    # ---------- AP totals (all primes) ----------
    ap_totals = {M: {} for M in AP_MODULI}  # M -> residue -> [count, recip]
    for p in primes:
        for M in AP_MODULI:
            r = p % M
            e = ap_totals[M].get(r)
            if e is None:
                ap_totals[M][r] = [1, 1.0 / p]
            else:
                e[0] += 1
                e[1] += 1.0 / p

    tracks_out = {}
    for (a, k) in TRACKS:
        adm_count = 0
        recip = 0.0          # R(X) = sum 1/p over P_k
        recip2 = 0.0         # sum 2/(p-1) (base4 lower bound) or 1/(p-1) (base2)
        S = 0.0              # sum 1/phi(d_p)
        sub = {c: [0, 0.0, 0.0] for c in SUBCATS}   # count, S-contrib, R-contrib
        watched_S = {c: 0.0 for c in WATCHED}
        snapshots = []
        cp_idx = 0
        ap_adm = {M: {} for M in AP_MODULI}  # residue -> [count, recip]

        def snapshot(X):
            snapshots.append({
                "X": X,
                "pi_X": pi_at[X],
                "adm_count": adm_count,
                "density_nat": adm_count / pi_at[X] if pi_at[X] else 0.0,
                "R_sum_inv_p": recip,
                "R_all_primes": recip_all_prefix[X],
                "R_ratio_to_all": recip / recip_all_prefix[X] if recip_all_prefix[X] else 0.0,
                "lower_sum": recip2,
                "S_sum_inv_phi": S,
                "S_watched": dict(watched_S),
            })

        for (p, fac, o2, o4, phi2, phi4, info2, info4) in prime_data:
            while cp_idx < len(CHECKPOINTS) and p > CHECKPOINTS[cp_idx]:
                snapshot(CHECKPOINTS[cp_idx])
                cp_idx += 1
            if p < 3 or p == abs(k) and (k % p == 0):
                pass
            if k % p == 0:
                continue
            d_a = o4 if a == 4 else o2
            phi_d = phi4 if a == 4 else phi2
            info = info4 if a == 4 else info2
            if d_a == 0:
                continue
            ok = order_mod(k, p, fac) == d_a
            if not ok:
                continue
            # admissible
            adm_count += 1
            recip += 1.0 / p
            recip2 += (2.0 / (p - 1) if a == 4 else 1.0 / (p - 1))
            term = 1.0 / phi_d
            S += term
            watched_S["all"] += term
            for c in cats_for(p, d_a, phi_d, info):
                e = sub[c]
                e[0] += 1
                e[1] += term
                e[2] += 1.0 / p
                if c in watched_S:
                    watched_S[c] += term
            for M in AP_MODULI:
                r = p % M
                e = ap_adm[M].get(r)
                if e is None:
                    ap_adm[M][r] = [1, 1.0 / p]
                else:
                    e[0] += 1
                    e[1] += 1.0 / p
        while cp_idx < len(CHECKPOINTS):
            snapshot(CHECKPOINTS[cp_idx])
            cp_idx += 1

        xs = [math.log(math.log(snap["X"])) for snap in snapshots]
        fits = {}
        for key in ["S_sum_inv_phi", "R_sum_inv_p", "lower_sum"]:
            fits[key + "_vs_loglog"] = linfit(xs, [snap[key] for snap in snapshots])
        for c in WATCHED[1:]:
            fits["S_" + c + "_vs_loglog"] = linfit(
                xs, [snap["S_watched"][c] for snap in snapshots])

        exp_count, exp_S = EXPECTED[(a, k)]
        ap_summary = {}
        for M in AP_MODULI:
            rows = []
            for r, (tot_c, tot_r) in ap_totals[M].items():
                if math.gcd(r, M) != 1:
                    continue
                ac, ar = ap_adm[M].get(r, [0, 0.0])
                rows.append({
                    "residue": r, "total_primes": tot_c, "adm_primes": ac,
                    "frac_adm": ac / tot_c if tot_c else 0.0,
                    "recip_adm": ar, "recip_total": tot_r,
                })
            rows.sort(key=lambda z: z["residue"])
            big = [z for z in rows if z["total_primes"] >= 20]
            ap_summary[str(M)] = {
                "classes": rows,
                "max_frac": max((z["frac_adm"] for z in big), default=0.0),
                "min_frac": min((z["frac_adm"] for z in big), default=0.0),
                "n_classes_frac_eq_1": sum(1 for z in big if z["frac_adm"] == 1.0),
                "frac_residue_1": next((z["frac_adm"] for z in rows if z["residue"] == 1), None),
            }

        tracks_out[f"a={a},k={k}"] = {
            "a": a, "k": k,
            "final": {
                "adm_count": adm_count,
                "expected_count_phase17_18": exp_count,
                "count_match": adm_count == exp_count,
                "S": S,
                "expected_S_phase17_18_6dp": exp_S,
                "S_abs_diff_vs_reported": abs(S - exp_S),
                "R_sum_inv_p": recip,
                "lower_sum": recip2,
                "density_nat_at_1e6": adm_count / pi_at[XMAX],
            },
            "checkpoints": snapshots,
            "fits_vs_loglog": fits,
            "subsequence_at_1e6": {
                c: {"count": sub[c][0], "S_contrib": sub[c][1],
                    "R_contrib": sub[c][2],
                    "share_of_S": sub[c][1] / S if S else 0.0}
                for c in SUBCATS
            },
            "ap_moduli": ap_summary,
        }
        print(f"a={a} k={k}: adm={adm_count} S={S:.6f} R={recip:.6f} "
              f"elapsed={time.time()-t0:.1f}s", flush=True)

    # ---------- cyclotomic gcd experiment ----------
    def mobius(n):
        res = 1
        x = n
        q = 2
        while q * q <= x:
            if x % q == 0:
                cnt = 0
                while x % q == 0:
                    x //= q
                    cnt += 1
                if cnt > 1:
                    return 0
                res = -res
            q += 1 if q == 2 else 2
        if x > 1:
            res = -res
        return res

    def cyclotomic_eval(d, x):
        v = Fraction(1, 1)
        for e in range(1, d + 1):
            if d % e:
                continue
            mu = mobius(d // e)
            if mu == 1:
                v *= (x ** e - 1)
            elif mu == -1:
                v /= (x ** e - 1)
        assert v.denominator == 1
        return int(v)

    def totient_int(n):
        return totient_from_fac(factorize(n)) if n > 0 else 0

    gcd_out = {}
    phi_a_cache = {a: {d: cyclotomic_eval(d, a) for d in range(1, GCD_DMAX + 1)}
                   for a in (2, 4)}
    for (a, k) in TRACKS:
        rows = []
        good_ds = []
        sum_good = 0.0
        for d in range(1, GCD_DMAX + 1):
            g = math.gcd(abs(phi_a_cache[a][d]), abs(cyclotomic_eval(d, k)))
            verified = []
            residual = g
            fac_g = {}
            if g > 1:
                for q in primes:
                    if q * q > residual:
                        break
                    if q > 200000:  # trial bound; residual recorded, not claimed factored
                        break
                    while residual % q == 0:
                        fac_g[q] = fac_g.get(q, 0) + 1
                        residual //= q
                if residual > 1:
                    fac_g[residual] = fac_g.get(residual, 0) + 1
                    residual = 1
                for q in fac_g:
                    if q < 3 or q > XMAX or not is_prime[q]:
                        continue
                    if k % q == 0 or q == a:
                        continue
                    fac_qm1 = factorize(q - 1)
                    if order_mod(a, q, fac_qm1) == d and order_mod(k, q, fac_qm1) == d:
                        verified.append(q)
            if verified:
                good_ds.append(d)
                sum_good += 1.0 / totient_int(d)
            rows.append({"d": d, "g": g, "verified_good_primes": verified,
                         "fac_g_trial_and_residual": {str(q): e for q, e in fac_g.items()}})
        gcd_out[f"a={a},k={k}"] = {
            "a": a, "k": k, "dmax": GCD_DMAX,
            "n_d_with_g_gt_1": sum(1 for r in rows if r["g"] > 1),
            "good_ds": good_ds,
            "n_good_d": len(good_ds),
            "sum_over_good_d_inv_phi": sum_good,
            "rows": rows,
        }
        print(f"gcd a={a} k={k}: good_d={good_ds} elapsed={time.time()-t0:.1f}s", flush=True)

    out = {
        "meta": {
            "script": "phase20_reciprocal_attack.py",
            "xmax": XMAX,
            "checkpoints": CHECKPOINTS,
            "pi_at_checkpoints": {str(x): pi_at[x] for x in CHECKPOINTS},
            "recip_all_primes_at_checkpoints": recip_all_prefix,
            "runtime_seconds": time.time() - t0,
            "note": "Admissible: odd prime p not dividing k with ord_p(k)=ord_p(a). "
                    "d_p = ord_p(a). S=sum 1/phi(d_p); R=sum 1/p over P_k.",
        },
        "tracks": tracks_out,
        "cyclotomic_gcd": gcd_out,
    }
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            "phase20_reciprocal_attack.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=1)
    print("wrote", out_path, "runtime", time.time() - t0)


if __name__ == "__main__":
    main()
