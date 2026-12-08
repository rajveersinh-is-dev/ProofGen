#!/usr/bin/env python3
"""Phase 40 (S2 Sector Computer): j=2 sector density for base a=4.

Definitions (base a = 4 throughout):
  d_p = ord_p(4),  j_p = (p-1)/d_p  (index of <4> in F_p^*).
  P_k = odd primes p not dividing k with ord_p(k) = ord_p(4)  ("admissible").
  j=2 sector for k: admissible p with j_p = 2, i.e. 2*d_p = p-1.
  SectorDensityHyp (as used here): #{sector p <= X} >= c*pi(X) eventually.

This script [COMPUTED, exact enumeration to X_MAX = 10^7]:
  * Reuses the Phase 39 machinery (research/phase39/computational/
    phase39_density.py): bytearray prime sieve, spf factorisation of p-1,
    and order_mod() reduction from p-1 by its distinct prime factors.
    (spf is an array('I') instead of a list only to keep memory sane at
    10^7; the algorithm is identical.)
  * Computes d_p = ord_p(4) for every odd prime p <= 10^7.
  * Tests admissibility for k in {36, 18, 10, 6, -30} by the equivalent
    maximality criterion: ord_p(k) = d_p iff k^{d_p} = 1 and
    k^{d_p/q} != 1 for every prime q | d_p (then ord_p(k) | d_p and is
    not a proper divisor).  This is validated against the full
    order_mod(k, p, fac(p-1)) computation for every p <= 10^6 (see
    adm_shortcut_validation), and the resulting adm counts are
    cross-validated exactly against Phase 39 at all Phase-39 checkpoints.
  * At X in {10^4, 10^5, 10^6, 10^7} tabulates per k: sector count,
    sector/pi(X), sector/adm share, sum_sector 1/p (with a fit against
    log log X), and the j-distribution over admissible p
    (j=2, j=4, j=6, odd j, other even j).  The j-distribution over all
    odd primes is also tabulated as a k-independent reference.
  * Verifies sector membership for ALL j_p=2 odd primes p <= 10^7 (a
    superset of every per-k sector prime counted) by direct pow checks:
    with d = (p-1)/2, pow(4, d, p) == 1 and pow(4, d/q, p) != 1 for
    every prime q | d, plus an independent order_mod recomputation.

    Correction to the task parenthetical: the literal check
    pow(4, (p-1)/2, p) == p-1 can never hold for base 4 at an odd prime,
    because (4|p) = 1 (4 is a square), so Euler gives
    pow(4, (p-1)/2, p) == 1.  The correct full-order condition for
    ord_p(4) = (p-1)/2 is pow == 1 together with pow != 1 at every
    (p-1)/(2q) = d/q; that is what is verified, for every such prime.
    The count of primes with pow(4, d, p) == p-1 is recorded (it is 0).

Verdict rule (fixed here, before the run):
  per k: "stable_positive" iff sector/pi(X) >= 0.10 at X = 10^5, 10^6
  and 10^7 and |ratio(10^7) - ratio(10^6)| <= 0.01.
  Overall "SUPPORTED (ratio->>=0.10)" iff every requested k is
  stable_positive; otherwise "DECLINING".

Output: phase40_sector.json next to this script.  Standard library only.
"""
import array
import bisect
import json
import math
import os
import time

X_MAX = 10_000_000
CHECKPOINTS = [10_000, 100_000, 1_000_000, 10_000_000]
PHASE39_CHECKPOINTS = [1000, 10000, 50000, 100000, 200000, 500000, 1000000]
ALL_CHECKPOINTS = sorted(set(PHASE39_CHECKPOINTS) | set(CHECKPOINTS))
KS_REQUESTED = [36, 18, 10, 6, -30]
BASE_A = 4
J_CATEGORIES = ["j2", "j4", "j6", "odd", "other_even"]
RATIO_FLOOR = 0.10          # SUPPORTED threshold (task verdict rule)
STABLE_TOL = 0.01           # last-decade stability tolerance (Phase 39 rule)
SHORTCUT_VALIDATION_X = 1_000_000
PI_EXPECTED = {10_000: 1229, 100_000: 9592, 1_000_000: 78498,
               10_000_000: 664579}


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


def j_category(j):
    if j == 2:
        return "j2"
    if j == 4:
        return "j4"
    if j == 6:
        return "j6"
    if j % 2 == 1:
        return "odd"
    return "other_even"


def main():
    t0 = time.time()
    script_dir = os.path.dirname(os.path.abspath(__file__))
    research_dir = os.path.abspath(os.path.join(script_dir, "..", ".."))
    phase39_path = os.path.join(
        research_dir, "phase39", "computational", "phase39_density.json")

    # ---------------- sieve: primes (Phase 39 machinery) ----------------
    is_prime = bytearray(b"\x01") * (X_MAX + 1)
    is_prime[0:2] = b"\x00\x00"
    for i in range(2, int(X_MAX ** 0.5) + 1):
        if is_prime[i]:
            is_prime[i * i:X_MAX + 1:i] = b"\x00" * ((X_MAX - i * i) // i + 1)
    primes = [i for i in range(2, X_MAX + 1) if is_prime[i]]
    del is_prime

    # ---------------- spf (array('I'); same algorithm as Phase 39) ----------------
    spf = array.array("I", range(X_MAX + 1))
    for i in range(2, int(X_MAX ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, X_MAX + 1, i):
                if spf[j] == j:
                    spf[j] = i
    print("sieve+spf done %.1fs pi(10^7)=%d" % (time.time() - t0, len(primes)),
          flush=True)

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

    def order_mod(a, p, fac_pm1):
        # verbatim Phase 39 reduction from p-1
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

    def is_admissible(k, p, d_p, fac_keys):
        # ord_p(k) == d_p  iff  k^{d_p}=1 and k^{d_p/q}!=1 for all prime q|d_p.
        km = k % p
        if km == 0:
            return False
        if pow(km, d_p, p) != 1:
            return False
        for q in fac_keys:
            if d_p % q == 0 and pow(km, d_p // q, p) == 1:
                return False
        return True

    def pi_at(x):
        return bisect.bisect_right(primes, x)

    # ---------------- main enumeration over odd primes ----------------
    def new_state():
        return {"adm_count": 0, "adm_recip": 0.0,
                "sector_count": 0, "sector_recip": 0.0,
                "j_counts": {c: 0 for c in J_CATEGORIES}}

    states = {k: new_state() for k in KS_REQUESTED}
    all_j_counts = {c: 0 for c in J_CATEGORIES}
    all_odd_count = 0
    j2_all_primes = []        # every odd prime with j_p = 2 (superset of sectors)
    sector_union_primes = []  # j_p = 2 and admissible for >= 1 requested k
    snapshots = {}            # X -> {"per_k": {...}, "all_j_counts": {...}, ...}

    def snapshot(x):
        snapshots[x] = {
            "per_k": {k: {"adm_count": s["adm_count"],
                          "adm_recip": s["adm_recip"],
                          "sector_count": s["sector_count"],
                          "sector_recip": s["sector_recip"],
                          "j_counts": dict(s["j_counts"])}
                      for k, s in states.items()},
            "all_j_counts": dict(all_j_counts),
            "all_odd_count": all_odd_count,
            "pi_X": pi_at(x),
        }

    cp_idx = 0
    for p in primes:
        if p < 3:
            continue
        while cp_idx < len(ALL_CHECKPOINTS) and p > ALL_CHECKPOINTS[cp_idx]:
            snapshot(ALL_CHECKPOINTS[cp_idx])
            cp_idx += 1
        fac = factorize(p - 1)
        d_p = order_mod(BASE_A, p, fac)
        j_p = (p - 1) // d_p
        cat = j_category(j_p)
        all_j_counts[cat] += 1
        all_odd_count += 1
        inv_p = 1.0 / p
        if j_p == 2:
            j2_all_primes.append(p)
        fac_keys = list(fac.keys())
        in_sector_union = False
        for k in KS_REQUESTED:
            if not is_admissible(k, p, d_p, fac_keys):
                continue
            s = states[k]
            s["adm_count"] += 1
            s["adm_recip"] += inv_p
            s["j_counts"][cat] += 1
            if j_p == 2:
                s["sector_count"] += 1
                s["sector_recip"] += inv_p
                in_sector_union = True
        if in_sector_union:
            sector_union_primes.append(p)
    while cp_idx < len(ALL_CHECKPOINTS):
        snapshot(ALL_CHECKPOINTS[cp_idx])
        cp_idx += 1
    print("main enumeration done %.1fs adm@1e7=%s sector@1e7=%s"
          % (time.time() - t0,
             {k: states[k]["adm_count"] for k in KS_REQUESTED},
             {k: states[k]["sector_count"] for k in KS_REQUESTED}),
          flush=True)

    # ---------------- verify ALL j_p=2 primes (superset of per-k sectors) ----------------
    def verify_j2_prime(p):
        fac = factorize(p - 1)
        d = (p - 1) // 2
        if pow(BASE_A, d, p) != 1:
            return False
        for q in fac:  # prime divisors of p-1; keep those dividing d
            if d % q == 0 and pow(BASE_A, d // q, p) == 1:
                return False
        return order_mod(BASE_A, p, fac) == d

    n_literal_minus1 = 0
    failures = []
    for p in j2_all_primes:
        if pow(BASE_A, (p - 1) // 2, p) == p - 1:
            n_literal_minus1 += 1
        if not verify_j2_prime(p) and len(failures) < 20:
            failures.append(p)
    sector_verification = {
        "scope": "ALL odd primes p <= 10^7 with j_p = 2 (superset of the "
                 "per-k sector primes counted, which are those also "
                 "admissible for k)",
        "n_j2_odd_primes_le_1e7": len(j2_all_primes),
        "n_sector_union_admissible_for_at_least_one_k": len(sector_union_primes),
        "checks_per_prime": "d=(p-1)/2; pow(4,d,p)==1; "
                            "pow(4,d/q,p)!=1 for every prime q|d (q from "
                            "factorisation of p-1); independent "
                            "order_mod(4,p,fac(p-1))==(p-1)/2",
        "all_pass": len(failures) == 0,
        "n_failures": len(failures),
        "failure_sample_primes": failures,
        "literal_pow_eq_p_minus_1_count": n_literal_minus1,
        "literal_pow_note": "pow(4,(p-1)/2,p)==p-1 never holds for odd p: "
                            "(4|p)=1, so Euler gives pow==1. The verified "
                            "condition is pow==1 with pow!=1 at every "
                            "d/q, which characterises ord_p(4)=d exactly.",
    }
    print("j=2 verification: %d primes, all_pass=%s (%.1fs)"
          % (len(j2_all_primes), sector_verification["all_pass"],
             time.time() - t0), flush=True)

    # ---------------- shortcut vs full order_mod, all p <= 10^6 ----------------
    n_checked = 0
    n_pairs = 0
    mismatches = []
    for p in primes:
        if p < 3:
            continue
        if p > SHORTCUT_VALIDATION_X:
            break
        fac = factorize(p - 1)
        d_p = order_mod(BASE_A, p, fac)
        fac_keys = list(fac.keys())
        n_checked += 1
        for k in KS_REQUESTED:
            n_pairs += 1
            full = (k % p != 0) and (order_mod(k, p, fac) == d_p)
            fast = is_admissible(k, p, d_p, fac_keys)
            if full != fast and len(mismatches) < 20:
                mismatches.append({"p": p, "k": k, "full": full, "fast": fast})
    shortcut_validation = {
        "method_fast": "k^d_p==1 and k^(d_p/q)!=1 for all prime q|d_p "
                       "(0 if p|k)",
        "method_full": "order_mod(k,p,fac(p-1)) == ord_p(4)  (Phase 39)",
        "X_limit": SHORTCUT_VALIDATION_X,
        "n_odd_primes_checked": n_checked,
        "n_k_primes_pairs_checked": n_pairs,
        "n_mismatches": len(mismatches),
        "mismatch_sample": mismatches,
        "all_match": len(mismatches) == 0,
    }
    print("shortcut validation: pairs=%d mismatches=%d (%.1fs)"
          % (n_pairs, len(mismatches), time.time() - t0), flush=True)

    # ---------------- per-k checkpoint tables + fits ----------------
    per_k = {}
    for k in KS_REQUESTED:
        rows = []
        for x in CHECKPOINTS:
            snap = snapshots[x]["per_k"][k]
            pi_x = snapshots[x]["pi_X"]
            adm = snap["adm_count"]
            sec = snap["sector_count"]
            jc = snap["j_counts"]
            rows.append({
                "X": x,
                "pi_X": pi_x,
                "adm_count": adm,
                "adm_ratio_over_pi": adm / pi_x if pi_x else 0.0,
                "sector_count": sec,
                "sector_ratio_over_pi": sec / pi_x if pi_x else 0.0,
                "sector_share_of_adm": sec / adm if adm else 0.0,
                "sector_recip_sum": snap["sector_recip"],
                "adm_recip_sum": snap["adm_recip"],
                "sector_recip_share_of_adm": (
                    snap["sector_recip"] / snap["adm_recip"]
                    if snap["adm_recip"] else 0.0),
                "j_distribution_adm": {
                    "counts": dict(jc),
                    "shares": {c: (jc[c] / adm if adm else 0.0)
                               for c in J_CATEGORIES},
                },
            })
        xs_ll = [math.log(math.log(r["X"])) for r in rows]
        fit_sec = linfit(xs_ll, [r["sector_recip_sum"] for r in rows])
        fit_adm = linfit(xs_ll, [r["adm_recip_sum"] for r in rows])
        local = []
        for prev, cur in zip(rows, rows[1:]):
            d_ll = math.log(math.log(cur["X"])) - math.log(math.log(prev["X"]))
            local.append({
                "X_from": prev["X"], "X_to": cur["X"],
                "d_sector_R_over_dloglogX": (
                    cur["sector_recip_sum"] - prev["sector_recip_sum"]) / d_ll,
                "sector_ratio_from": prev["sector_ratio_over_pi"],
                "sector_ratio_to": cur["sector_ratio_over_pi"],
            })
        ratios = {r["X"]: r["sector_ratio_over_pi"] for r in rows}
        per_k[str(k)] = {
            "a": BASE_A, "k": k,
            "checkpoints": rows,
            "sector_trend": {
                "ratio_at_1e4": ratios[10_000],
                "ratio_at_1e5": ratios[100_000],
                "ratio_at_1e6": ratios[1_000_000],
                "ratio_at_1e7": ratios[10_000_000],
                "change_1e4_to_1e7": ratios[10_000_000] - ratios[10_000],
                "change_1e5_to_1e7": ratios[10_000_000] - ratios[100_000],
                "change_1e6_to_1e7": ratios[10_000_000] - ratios[1_000_000],
                "min_ratio_ge_1e5": min(ratios[x] for x in
                                        (100_000, 1_000_000, 10_000_000)),
                "fit_sector_R_vs_loglogX": fit_sec,
                "fit_sector_R_slope_minus_final_ratio": (
                    fit_sec["slope"] - ratios[10_000_000]),
                "fit_adm_R_vs_loglogX": fit_adm,
                "local_d_sector_R_dloglog_slopes": local,
                "last_local_slope": local[-1]["d_sector_R_over_dloglogX"],
            },
        }
        print("k=%d sector@1e7=%d ratio=%.6f share_adm=%.6f R_sec=%.6f fit_slope=%.6f"
              % (k, rows[-1]["sector_count"], rows[-1]["sector_ratio_over_pi"],
                 rows[-1]["sector_share_of_adm"], rows[-1]["sector_recip_sum"],
                 fit_sec["slope"]), flush=True)

    # ---------------- all-odd-primes j distribution (reference) ----------------
    all_j_rows = []
    for x in CHECKPOINTS:
        snap = snapshots[x]
        jc = snap["all_j_counts"]
        n = snap["all_odd_count"]
        all_j_rows.append({
            "X": x, "pi_X": snap["pi_X"], "odd_prime_count": n,
            "counts": dict(jc),
            "shares": {c: (jc[c] / n if n else 0.0) for c in J_CATEGORIES},
            "j2_count": jc["j2"],
            "j2_ratio_over_pi": jc["j2"] / snap["pi_X"] if snap["pi_X"] else 0.0,
        })

    # ---------------- cross-validation vs Phase 39 (exact adm counts) ----------------
    cv39 = {"available": os.path.exists(phase39_path),
            "source": "research/phase39/computational/phase39_density.json"}
    if cv39["available"]:
        with open(phase39_path) as f:
            phase39 = json.load(f)
        per = {}
        all_exact = True
        pi_exact = True
        for k in KS_REQUESTED:
            ref_rows = phase39["per_k"][str(k)]["checkpoints_phase20_or_recomputed"]
            rows = []
            for ref in ref_rows:
                x = ref["X"]
                ours = snapshots[x]["per_k"][k]
                match = (ours["adm_count"] == ref["adm_count_A"])
                all_exact = all_exact and match
                pi_exact = pi_exact and (snapshots[x]["pi_X"] == ref["pi_X"])
                rows.append({
                    "X": x,
                    "adm_ours": ours["adm_count"],
                    "adm_phase39": ref["adm_count_A"],
                    "adm_exact_match": match,
                    "R_adm_ours": ours["adm_recip"],
                    "R_adm_phase39": ref["R_sum_inv_p"],
                    "R_abs_diff": abs(ours["adm_recip"] - ref["R_sum_inv_p"]),
                })
            per[str(k)] = {
                "all_adm_counts_exact_match": all(r["adm_exact_match"] for r in rows),
                "max_abs_diff_R": max(r["R_abs_diff"] for r in rows),
                "rows": rows,
            }
        cv39["per_k"] = per
        cv39["all_adm_counts_exact"] = all_exact
        cv39["all_pi_values_match_phase39"] = pi_exact

    pi_checks = {str(x): {"pi_ours": pi_at(x), "pi_expected_known": v,
                          "match": pi_at(x) == v}
                 for x, v in PI_EXPECTED.items()}

    # ---------------- verdict ----------------
    per_k_class = {}
    for k in KS_REQUESTED:
        tr = per_k[str(k)]["sector_trend"]
        stable = (tr["ratio_at_1e7"] >= RATIO_FLOOR
                  and tr["ratio_at_1e6"] >= RATIO_FLOOR
                  and tr["ratio_at_1e5"] >= RATIO_FLOOR
                  and abs(tr["change_1e6_to_1e7"]) <= STABLE_TOL)
        if stable:
            cls = "stable_positive"
        elif tr["ratio_at_1e7"] < RATIO_FLOOR or tr["min_ratio_ge_1e5"] < RATIO_FLOOR:
            cls = "below_0.1_floor"
        else:
            cls = "declining_last_decade"
        per_k_class[str(k)] = {
            "class": cls,
            "sector_ratio_at_1e7": tr["ratio_at_1e7"],
            "change_1e6_to_1e7": tr["change_1e6_to_1e7"],
            "change_1e5_to_1e7": tr["change_1e5_to_1e7"],
            "min_ratio_ge_1e5": tr["min_ratio_ge_1e5"],
            "fit_sector_R_slope": tr["fit_sector_R_vs_loglogX"]["slope"],
            "last_local_slope": tr["last_local_slope"],
        }
    if all(v["class"] == "stable_positive" for v in per_k_class.values()):
        overall = "SUPPORTED (ratio->>=0.10)"
    else:
        overall = "DECLINING"
    worst_k = min(KS_REQUESTED,
                  key=lambda kk: per_k[str(kk)]["sector_trend"]["ratio_at_1e7"])

    out = {
        "meta": {
            "script": "phase40_sector.py",
            "label": "[COMPUTED exact enumeration to X=10^7]",
            "task": "S2 Sector Computer, Phase 40, Erdos Problem 479",
            "base_a": BASE_A,
            "ks_requested": KS_REQUESTED,
            "xmax": X_MAX,
            "checkpoints": CHECKPOINTS,
            "phase39_checkpoints_used_for_cross_validation": PHASE39_CHECKPOINTS,
            "definitions": {
                "d_p": "ord_p(4)",
                "j_p": "(p-1)/d_p",
                "admissible_Pk": "odd primes p not dividing k with "
                                 "ord_p(k)=ord_p(4)",
                "sector": "admissible p with j_p=2 (2*d_p=p-1)",
                "j_categories": "j2 (j=2), j4 (j=4), j6 (j=6), odd (j odd), "
                                "other_even (j even, j not in {2,4,6}); "
                                "shares are over admissible p per k "
                                "(all-odd-primes shares tabulated separately)",
            },
            "sector_density_hypothesis": "#{sector p<=X} >= c*pi(X) eventually",
            "verdict_rule": "SUPPORTED iff every requested k has "
                            "sector/pi >= 0.10 at 10^5, 10^6, 10^7 and "
                            "|ratio(10^7)-ratio(10^6)| <= 0.01; "
                            "otherwise DECLINING (per-k class recorded).",
            "sector_verification_correction": sector_verification["literal_pow_note"],
            "sources": {
                "phase39_density_py": "research/phase39/computational/"
                                      "phase39_density.py (machinery reused)",
                "phase39_density_json": "research/phase39/computational/"
                                        "phase39_density.json (cross-validation)",
            },
            "pi_known_value_checks": pi_checks,
            "runtime_seconds": None,
        },
        "per_k": per_k,
        "all_odd_primes_j_distribution": all_j_rows,
        "cross_validation_phase39": cv39,
        "adm_shortcut_validation_to_1e6": shortcut_validation,
        "sector_verification": sector_verification,
        "verdict": {
            "overall": overall,
            "per_k": per_k_class,
            "worst_k_by_sector_ratio_at_1e7": worst_k,
            "worst_k_sector_ratio_at_1e7":
                per_k[str(worst_k)]["sector_trend"]["ratio_at_1e7"],
        },
    }
    out["meta"]["runtime_seconds"] = time.time() - t0
    out_path = os.path.join(script_dir, "phase40_sector.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=1)
    print("wrote", out_path, "runtime %.2fs" % (time.time() - t0))
    print("verdict:", overall, per_k_class)


if __name__ == "__main__":
    main()
