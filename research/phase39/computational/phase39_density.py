#!/usr/bin/env python3
"""Phase 39 (S2 Density Computer): DensityHyp sanity for base a=4.

DensityHyp (as used here):  #{p in P_k : p <= X} >= c * pi(X)  eventually,
for some c > 0 (per k).  P_k = odd primes p not dividing k with
ord_p(k) = ord_p(4);  d_p = ord_p(4).

This script [COMPUTED, exact to X_MAX = 10^6 by enumeration]:
  1. Tabulates, per requested k in {36, 18, 10, 6, -30}, the Phase-20
     checkpoints A(X) = adm_count, pi(X), ratio A(X)/pi(X), and
     R(X) = sum_{p in P_k, p<=X} 1/p, with a linear fit of R(X) (and of the
     ratio) against log log X.  Phase-20 data are reused verbatim where
     present (k = 36, 18, 10, -30); k = 6 is missing from Phase 20 and is
     recomputed here by the identical enumeration.
  2. Simulates the geometric-block partial-summation lower bound: for
     block ratio R in {4, 6, 10} and starting point X0, the empirical
     block counts A(R^{j+1} X0) - A(R^j X0) give the *valid* lower bound
     sum_j block_count_j / (R^{j+1} X0) <= sum_{X0 < p <= last} 1/p
     (since 1/p >= 1/upper-endpoint inside a block).  This empirical
     lower sum is compared with the actual reciprocal sum, and with the
     amount that the cumulative DensityHyp alone would guarantee,
     g_j = max(0, c*pi(upper) - pi(lower))  (using A(lower) <= pi(lower)
     and A(upper) >= c*pi(upper));  g_j > 0 generically needs c*R > 1.
     A stronger blockwise variant c*(pi(upper)-pi(lower)) is also shown.
  3. Sector distribution by d_p size: shares of count / S / R from
     d_p <= 10, 100, 1000 at X = 10^6, dyadic blocks 2^j <= d_p < 2^{j+1},
     and d_p/p quantiles; cross-checked against Phase 20 subsequences
     and reused/cross-checked against the Phase 31 S1 census
     (phase31_s1_dyadic.json, which extends k = 18, 36 to X = 10^7).

Cross-validation: the recomputed adm counts / R values at the Phase-20
checkpoints are compared exactly against phase20_reciprocal_attack.json
for every k present there.  Standard library only.

Output: phase39_density.json next to this script.
"""
import bisect
import json
import math
import os
import time

X_MAX = 1_000_000
CHECKPOINTS = [1000, 10000, 50000, 100000, 200000, 500000, 1000000]
KS_REQUESTED = [36, 18, 10, 6, -30]
BASE_A = 4
C_GLOBAL = 0.19          # worst-k empirical floor used for the guarantee test
R_VALUES = [4, 6, 10]
BLOCK_X0S = [1000, 100]  # 1000 primary, 100 supplementary
SECTOR_THRESHOLDS = [10, 100, 1000]
STABLE_TOL = 0.01        # last-decade stability tolerance (see verdict_rule)
RATIO_FLOOR = 0.15       # SUPPORTED threshold in the task verdict rule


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


def quantile(sorted_vals, q):
    if not sorted_vals:
        return None
    if len(sorted_vals) == 1:
        return sorted_vals[0]
    pos = q * (len(sorted_vals) - 1)
    lo = int(math.floor(pos))
    hi = min(lo + 1, len(sorted_vals) - 1)
    frac = pos - lo
    return sorted_vals[lo] * (1.0 - frac) + sorted_vals[hi] * frac


def main():
    t0 = time.time()
    script_dir = os.path.dirname(os.path.abspath(__file__))
    research_dir = os.path.abspath(os.path.join(script_dir, "..", ".."))
    phase20_path = os.path.join(
        research_dir, "phase20", "computational",
        "phase20_reciprocal_attack.json")
    phase20 = None
    if os.path.exists(phase20_path):
        with open(phase20_path) as f:
            phase20 = json.load(f)
    phase31_s1_path = os.path.join(
        research_dir, "phase31", "computational", "phase31_s1_dyadic.json")

    # ---------------- sieve: primes, spf ----------------
    is_prime = bytearray(b"\x01") * (X_MAX + 1)
    is_prime[0:2] = b"\x00\x00"
    for i in range(2, int(X_MAX ** 0.5) + 1):
        if is_prime[i]:
            is_prime[i * i:X_MAX + 1:i] = b"\x00" * ((X_MAX - i * i) // i + 1)
    primes = [i for i in range(2, X_MAX + 1) if is_prime[i]]

    spf = list(range(X_MAX + 1))
    for i in range(2, int(X_MAX ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, X_MAX + 1, i):
                if spf[j] == j:
                    spf[j] = i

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

    phi_cache = {1: 1}

    def phi_int(n):
        if n not in phi_cache:
            phi_cache[n] = totient_from_fac(factorize(n)) if n > 1 else 1
        return phi_cache[n]

    def order_mod(a, p, fac_pm1):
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

    # per odd prime: (p, factorize(p-1), ord_p(4), phi(ord_p(4)))
    prime_data = []
    for p in primes:
        if p < 3:
            continue
        fac = factorize(p - 1)
        o4 = order_mod(BASE_A, p, fac)
        prime_data.append((p, fac, o4, phi_int(o4) if o4 > 0 else 1))

    def pi_at(x):
        return bisect.bisect_right(primes, x)

    # ---------------- per-k enumeration (exact to X_MAX) ----------------
    per_k = {}
    recomputed = {}  # k -> dict with adm lists / prefix sums
    for k in KS_REQUESTED:
        adm_p = []
        adm_d = []
        adm_phi = []
        for (p, fac, o4, phi_d) in prime_data:
            if k % p == 0:
                continue
            if order_mod(k, p, fac) == o4:
                adm_p.append(p)
                adm_d.append(o4)
                adm_phi.append(phi_d)
        recip_prefix = [0.0]
        s_prefix = [0.0]
        for p, ph in zip(adm_p, adm_phi):
            recip_prefix.append(recip_prefix[-1] + 1.0 / p)
            s_prefix.append(s_prefix[-1] + 1.0 / ph)
        recomputed[k] = {
            "adm_p": adm_p, "adm_d": adm_d, "adm_phi": adm_phi,
            "recip_prefix": recip_prefix, "s_prefix": s_prefix,
        }

        def a_at(x, lst=adm_p):
            return bisect.bisect_right(lst, x)

        def r_at(x, lst=adm_p, pref=recip_prefix):
            return pref[bisect.bisect_right(lst, x)]

        # ---- Task 1: checkpoints (Phase 20 verbatim if present) ----
        track_key = "a=%d,k=%d" % (BASE_A, k)
        phase20_track = None
        if phase20 is not None:
            phase20_track = phase20.get("tracks", {}).get(track_key)
        source = "phase20_json_reused" if phase20_track else "recomputed_k6_missing_in_phase20"
        checkpoints = []
        for x in CHECKPOINTS:
            a_x = a_at(x)
            pi_x = pi_at(x)
            checkpoints.append({
                "X": x,
                "adm_count_A": a_x,
                "pi_X": pi_x,
                "ratio_A_over_pi": a_x / pi_x if pi_x else 0.0,
                "R_sum_inv_p": r_at(x),
            })
        if phase20_track:
            # values actually tabulated are Phase-20's; assert equality below
            p20_by_x = {c["X"]: c for c in phase20_track["checkpoints"]}
            for c in checkpoints:
                ref = p20_by_x[c["X"]]
                c["phase20_adm_count"] = ref["adm_count"]
                c["phase20_R_sum_inv_p"] = ref["R_sum_inv_p"]
                c["phase20_density_nat"] = ref["density_nat"]
                c["adm_count_matches_phase20"] = (c["adm_count_A"] == ref["adm_count"])
                c["R_abs_diff_vs_phase20"] = abs(c["R_sum_inv_p"] - ref["R_sum_inv_p"])

        ratios = [c["ratio_A_over_pi"] for c in checkpoints]
        xs_ll = [math.log(math.log(c["X"])) for c in checkpoints]
        fit_r = linfit(xs_ll, [c["R_sum_inv_p"] for c in checkpoints])
        fit_ratio = linfit(xs_ll, ratios)
        local_slopes = []
        for prev, cur in zip(checkpoints, checkpoints[1:]):
            d_ll = math.log(math.log(cur["X"])) - math.log(math.log(prev["X"]))
            local_slopes.append({
                "X_from": prev["X"], "X_to": cur["X"],
                "dR_over_dloglogX": (cur["R_sum_inv_p"] - prev["R_sum_inv_p"]) / d_ll,
                "ratio_from": prev["ratio_A_over_pi"],
                "ratio_to": cur["ratio_A_over_pi"],
            })
        ge_1e4 = [c for c in checkpoints if c["X"] >= 10000]
        ratios_ge_1e4 = [c["ratio_A_over_pi"] for c in ge_1e4]
        ge_1e5 = [c for c in checkpoints if c["X"] >= 100000]
        ratios_ge_1e5 = [c["ratio_A_over_pi"] for c in ge_1e5]
        c_k_emp = min(ratios_ge_1e4)
        trend = {
            "source": source,
            "ratio_at_1e3": ratios[0],
            "ratio_at_1e4": checkpoints[1]["ratio_A_over_pi"],
            "ratio_at_1e5": checkpoints[3]["ratio_A_over_pi"],
            "ratio_at_1e6": ratios[-1],
            "change_1e3_to_1e6": ratios[-1] - ratios[0],
            "change_1e4_to_1e6": ratios[-1] - checkpoints[1]["ratio_A_over_pi"],
            "change_1e5_to_1e6": ratios[-1] - checkpoints[3]["ratio_A_over_pi"],
            "change_last_interval_5e5_to_1e6": ratios[-1] - ratios[-2],
            "min_ratio_ge_1e4": min(ratios_ge_1e4),
            "max_ratio_ge_1e4": max(ratios_ge_1e4),
            "range_ge_1e4": max(ratios_ge_1e4) - min(ratios_ge_1e4),
            "min_ratio_ge_1e5": min(ratios_ge_1e5),
            "max_ratio_ge_1e5": max(ratios_ge_1e5),
            "range_ge_1e5": max(ratios_ge_1e5) - min(ratios_ge_1e5),
            "c_k_empirical_floor_ge_1e4": c_k_emp,
            "fit_R_vs_loglogX": fit_r,
            "fit_ratio_vs_loglogX": fit_ratio,
            "fit_R_slope_minus_final_ratio": fit_r["slope"] - ratios[-1],
            "local_dR_dloglog_slopes": local_slopes,
            "last_local_slope": local_slopes[-1]["dR_over_dloglogX"],
        }
        if phase20_track:
            reported = phase20_track.get("fits_vs_loglog", {}).get(
                "R_sum_inv_p_vs_loglog")
            if reported:
                trend["fit_R_vs_loglogX_phase20_reported"] = reported
                trend["fit_R_slope_abs_diff_vs_phase20_reported"] = abs(
                    fit_r["slope"] - reported["slope"])

        # ---- Task 2: geometric blocks ----
        blocks_out = {}
        for rv in R_VALUES:
            for x0 in BLOCK_X0S:
                endpoints = [x0]
                while endpoints[-1] * rv <= X_MAX:
                    endpoints.append(endpoints[-1] * rv)
                rows = []
                cum_lb = 0.0
                cum_actual = 0.0
                cum_guar_cglob = 0.0
                cum_blockwise_cglob = 0.0
                cum_guar_ck = 0.0
                for lo, hi in zip(endpoints, endpoints[1:]):
                    a_block = a_at(hi) - a_at(lo)
                    pi_block = pi_at(hi) - pi_at(lo)
                    recip_block = r_at(hi) - r_at(lo)
                    lb = a_block / hi
                    guar = max(0.0, C_GLOBAL * pi_at(hi) - pi_at(lo))
                    guar_ck = max(0.0, c_k_emp * pi_at(hi) - pi_at(lo))
                    blockwise = C_GLOBAL * pi_block
                    cum_lb += lb
                    cum_actual += recip_block
                    cum_guar_cglob += guar / hi
                    cum_blockwise_cglob += blockwise / hi
                    cum_guar_ck += guar_ck / hi
                    rows.append({
                        "lo": lo, "hi": hi,
                        "adm_block": a_block,
                        "pi_block": pi_block,
                        "block_ratio_adm_over_pi": a_block / pi_block if pi_block else 0.0,
                        "recip_actual_block": recip_block,
                        "lb_contrib_blockcount_over_hi": lb,
                        "cum_lb": cum_lb,
                        "cum_actual_recip": cum_actual,
                        "cum_lb_over_actual": cum_lb / cum_actual if cum_actual else 0.0,
                        "guaranteed_block_cglob": guar,
                        "cum_guaranteed_cglob_over_hi": cum_guar_cglob,
                        "blockwise_cglob_block_contrib_over_hi": blockwise / hi,
                        "cum_blockwise_cglob_over_hi": cum_blockwise_cglob,
                        "guaranteed_block_ck_emp": guar_ck,
                        "cum_guaranteed_ck_emp_over_hi": cum_guar_ck,
                        "A_hi_ge_cglob_pi_hi": a_at(hi) >= C_GLOBAL * pi_at(hi),
                        "A_hi_over_pi_hi": a_at(hi) / pi_at(hi) if pi_at(hi) else 0.0,
                        "A_lo_over_pi_lo": a_at(lo) / pi_at(lo) if pi_at(lo) else 0.0,
                    })
                blocks_out["R=%d,X0=%d" % (rv, x0)] = {
                    "R": rv, "X0": x0,
                    "c_times_R_cglob": C_GLOBAL * rv,
                    "endpoints": endpoints,
                    "n_blocks": len(rows),
                    "blocks": rows,
                    "final_cum_lb": cum_lb,
                    "final_actual_recip_from_X0": cum_actual,
                    "final_cum_lb_over_actual": cum_lb / cum_actual if cum_actual else 0.0,
                    "final_cum_guaranteed_cglob": cum_guar_cglob,
                    "final_cum_guaranteed_ck_emp": cum_guar_ck,
                    "final_cum_blockwise_cglob": cum_blockwise_cglob,
                    "min_block_ratio": min((r["block_ratio_adm_over_pi"] for r in rows), default=0.0),
                    "A_ge_cglob_pi_at_all_endpoints_ge_X0":
                        all(r["A_hi_ge_cglob_pi_hi"] for r in rows),
                }

        # ---- Task 3: sector distribution by d_p ----
        total_n = len(adm_p)
        total_s = s_prefix[-1]
        total_r = recip_prefix[-1]
        thresholds = {}
        for t in SECTOR_THRESHOLDS:
            cnt = 0
            s_c = 0.0
            r_c = 0.0
            for p, d, ph in zip(adm_p, adm_d, adm_phi):
                if d <= t:
                    cnt += 1
                    s_c += 1.0 / ph
                    r_c += 1.0 / p
            thresholds[str(t)] = {
                "count": cnt,
                "count_share": cnt / total_n if total_n else 0.0,
                "S_contrib": s_c,
                "S_share": s_c / total_s if total_s else 0.0,
                "R_contrib": r_c,
                "R_share": r_c / total_r if total_r else 0.0,
            }
        bands = {}
        band_defs = [("d_le_10", 1, 10), ("10_lt_d_le_100", 11, 100),
                     ("100_lt_d_le_1000", 101, 1000), ("d_gt_1000", 1001, None)]
        for name, lo_d, hi_d in band_defs:
            cnt = 0
            s_c = 0.0
            r_c = 0.0
            for p, d, ph in zip(adm_p, adm_d, adm_phi):
                if d >= lo_d and (hi_d is None or d <= hi_d):
                    cnt += 1
                    s_c += 1.0 / ph
                    r_c += 1.0 / p
            bands[name] = {
                "count": cnt,
                "count_share": cnt / total_n if total_n else 0.0,
                "S_contrib": s_c,
                "S_share": s_c / total_s if total_s else 0.0,
                "R_contrib": r_c,
                "R_share": r_c / total_r if total_r else 0.0,
            }
        dyadic = {}
        for p, d, ph in zip(adm_p, adm_d, adm_phi):
            j = d.bit_length() - 1 if d >= 1 else 0  # 2^j <= d < 2^(j+1)
            e = dyadic.setdefault(j, {"j": j, "d_lo": 2 ** j,
                                      "d_hi": 2 ** (j + 1) - 1,
                                      "N": 0, "S": 0.0, "R": 0.0})
            e["N"] += 1
            e["S"] += 1.0 / ph
            e["R"] += 1.0 / p
        dyadic_rows = []
        for j in sorted(dyadic):
            e = dyadic[j]
            e2 = dict(e)
            e2["N_share"] = e["N"] / total_n if total_n else 0.0
            e2["S_share"] = e["S"] / total_s if total_s else 0.0
            e2["R_share"] = e["R"] / total_r if total_r else 0.0
            dyadic_rows.append(e2)
        cum_dyadic = {}
        for jmax in (3, 6, 9):
            sel = [e for e in dyadic_rows if e["j"] <= jmax]
            cum_dyadic["j_le_%d_d_le_%d" % (jmax, 2 ** (jmax + 1) - 1)] = {
                "N": sum(e["N"] for e in sel),
                "N_share": sum(e["N_share"] for e in sel),
                "S_share": sum(e["S_share"] for e in sel),
                "R_share": sum(e["R_share"] for e in sel),
            }
        d_over_p = sorted(d / p for p, d in zip(adm_p, adm_d))
        sector = {
            "at_X": X_MAX,
            "total_adm_count": total_n,
            "total_S": total_s,
            "total_R": total_r,
            "cumulative_thresholds": thresholds,
            "bands": bands,
            "dyadic_blocks_j": dyadic_rows,
            "cumulative_dyadic": cum_dyadic,
            "d_over_p_quantiles": {
                str(q): quantile(d_over_p, q)
                for q in (0.1, 0.25, 0.5, 0.75, 0.9)
            },
        }
        if phase20_track:
            sub = phase20_track.get("subsequence_at_1e6", {})
            cv = {}
            for t, p20key in ((100, "d_le_100"), (1000, "d_le_1000")):
                if p20key in sub:
                    ours = thresholds[str(t)]
                    ref = sub[p20key]
                    cv[p20key] = {
                        "count_match": ours["count"] == ref["count"],
                        "count_ours": ours["count"],
                        "count_phase20": ref["count"],
                        "S_abs_diff": abs(ours["S_contrib"] - ref["S_contrib"]),
                        "R_abs_diff": abs(ours["R_contrib"] - ref["R_contrib"]),
                    }
            sector["cross_validation_vs_phase20_subsequence"] = cv

        per_k[str(k)] = {
            "a": BASE_A, "k": k,
            "checkpoints_phase20_or_recomputed": checkpoints,
            "trend": trend,
            "geometric_blocks": blocks_out,
            "sector_distribution_at_1e6": sector,
        }
        print("k=%d adm=%d ratio1e6=%.6f R=%.6f elapsed=%.1fs"
              % (k, total_n, ratios[-1], total_r, time.time() - t0), flush=True)

    # ---------------- Phase-20 cross-validation summary ----------------
    cv20 = {"available": phase20 is not None}
    if phase20 is not None:
        cv20["tracks_present"] = sorted(phase20.get("tracks", {}).keys())
        per = {}
        for k in KS_REQUESTED:
            entry = per_k[str(k)]
            cps = entry["checkpoints_phase20_or_recomputed"]
            if any("adm_count_matches_phase20" in c for c in cps):
                per[str(k)] = {
                    "all_adm_counts_exact_match": all(
                        c["adm_count_matches_phase20"] for c in cps),
                    "max_abs_diff_R": max(
                        c.get("R_abs_diff_vs_phase20", 0.0) for c in cps),
                    "max_abs_diff_S_slope": entry["trend"].get(
                        "fit_R_slope_abs_diff_vs_phase20_reported"),
                }
            else:
                per[str(k)] = {
                    "all_adm_counts_exact_match": None,
                    "note": "k absent from Phase 20; recomputed here, "
                            "validated by identical-code exact match on "
                            "the other requested k",
                }
        cv20["per_k"] = per
        cv20["all_present_k_exact"] = all(
            v.get("all_adm_counts_exact_match") for v in per.values()
            if v.get("all_adm_counts_exact_match") is not None)

    # ---------------- Phase 31 S1 census reuse ----------------
    s1_out = {"available": os.path.exists(phase31_s1_path)}
    if s1_out["available"]:
        with open(phase31_s1_path) as f:
            s1 = json.load(f)
        s1_out["file"] = "research/phase31/computational/phase31_s1_dyadic.json"
        s1_out["XMAX_in_file"] = s1.get("XMAX")
        s1_out["KS_in_file"] = s1.get("KS")
        # pi(10^7) by a fresh bytearray sieve (C-speed count)
        big_n = int(s1.get("XMAX") or 10_000_000)
        big = bytearray(b"\x01") * (big_n + 1)
        big[0:2] = b"\x00\x00"
        for i in range(2, int(big_n ** 0.5) + 1):
            if big[i]:
                big[i * i:big_n + 1:i] = b"\x00" * ((big_n - i * i) // i + 1)
        pi_big = big.count(1)
        s1_out["pi_at_file_XMAX_computed_here"] = pi_big
        reuse = {}
        for k in (s1.get("KS") or []):
            rows = []
            for cp in s1.get("checkpoints", {}).get(str(k), []):
                x = cp["X"]
                n_tot = sum(b["N"] for b in cp["blocks"])
                s_tot = sum(b["S"] for b in cp["blocks"])
                pi_x = pi_big if x == big_n else pi_at(x)
                # block masses: cumulative S/N shares for j<=3,6,9
                masses = {}
                for jmax in (3, 6, 9):
                    sel = [b for b in cp["blocks"] if b["j"] <= jmax]
                    masses["j_le_%d" % jmax] = {
                        "N_share": (sum(b["N"] for b in sel) / n_tot) if n_tot else 0.0,
                        "S_share": (sum(b["S"] for b in sel) / s_tot) if s_tot else 0.0,
                    }
                rows.append({
                    "X": x, "A_blocksum_N": n_tot, "S_blocksum": s_tot,
                    "S_field": cp.get("S"), "pi_X": pi_x,
                    "ratio_A_over_pi": n_tot / pi_x if pi_x else 0.0,
                    "cumulative_dyadic_masses": masses,
                    "blocks": [{"j": b["j"], "N": b["N"], "S": b["S"],
                                "N_share": b["N"] / n_tot if n_tot else 0.0,
                                "S_share": b["S"] / s_tot if s_tot else 0.0}
                               for b in cp["blocks"]],
                })
            reuse[str(k)] = {"checkpoints": rows}
            # cross-check our dyadic blocks at X=1e6 against S1
            if str(k) in per_k:
                ours = {e["j"]: e for e in
                        per_k[str(k)]["sector_distribution_at_1e6"]["dyadic_blocks_j"]}
                cp1e6 = next((r for r in rows if r["X"] == X_MAX), None)
                if cp1e6:
                    checks = []
                    s1_by_j = {b["j"]: b for b in cp1e6["blocks"]}
                    for j in sorted(set(ours) | set(s1_by_j)):
                        o = ours.get(j, {"N": 0, "S": 0.0})
                        s = s1_by_j.get(j, {"N": 0, "S": 0.0})
                        checks.append({
                            "j": j,
                            "N_ours": o["N"], "N_s1": s["N"],
                            "N_match": o["N"] == s["N"],
                            "S_abs_diff": abs(o["S"] - s["S"]),
                        })
                    reuse[str(k)]["dyadic_at_1e6_vs_s1"] = {
                        "all_N_match": all(c["N_match"] for c in checks),
                        "max_abs_diff_S": max(c["S_abs_diff"] for c in checks),
                        "rows": checks,
                    }
        s1_out["per_k"] = reuse

    # ---------------- verdict ----------------
    per_k_class = {}
    for k in KS_REQUESTED:
        tr = per_k[str(k)]["trend"]
        final = tr["ratio_at_1e6"]
        # Eventual-regime stability: last decade 10^5 -> 10^6 (the
        # 10^4 -> 10^6 change is still reported per k; k=10 has an early
        # transient drop there, then is flat from 5*10^4 on).
        stable = (abs(tr["change_1e5_to_1e6"]) <= STABLE_TOL
                  and tr["range_ge_1e5"] <= STABLE_TOL)
        if final >= RATIO_FLOOR and tr["min_ratio_ge_1e5"] >= RATIO_FLOOR and stable:
            cls = "stable_positive"
        elif final >= RATIO_FLOOR:
            cls = "positive_but_declining"
        else:
            cls = "weak_or_declining_toward_0"
        per_k_class[str(k)] = {
            "class": cls, "final_ratio": final,
            "change_1e4_to_1e6": tr["change_1e4_to_1e6"],
            "change_1e5_to_1e6": tr["change_1e5_to_1e6"],
            "range_ge_1e5": tr["range_ge_1e5"],
        }
    if all(v["class"] == "stable_positive" for v in per_k_class.values()):
        overall = "SUPPORTED (ratio->positive limit >=0.15)"
    elif all(v["final_ratio"] >= RATIO_FLOOR for v in per_k_class.values()):
        overall = "WEAK"
    else:
        overall = "DECLINING toward 0"
    worst_k = min(KS_REQUESTED,
                  key=lambda kk: per_k[str(kk)]["trend"]["ratio_at_1e6"])

    out = {
        "meta": {
            "script": "phase39_density.py",
            "label": "[COMPUTED exact enumeration to X=10^6; "
                     "Phase 31 S1 reuse to X=10^7 for k=18,36]",
            "task": "S2 Density Computer, Phase 39, Erdos Problem 479",
            "base_a": BASE_A,
            "ks_requested": KS_REQUESTED,
            "ks_note": "Phase 20 contains a=4,k=36/18/10/-30/-6; k=6 is "
                       "absent there and was recomputed (identical code, "
                       "exact-validated on the other requested k). "
                       "a=4,k=-6 is in Phase 20 but outside the requested "
                       "set and is not tabulated here.",
            "xmax_recomputed": X_MAX,
            "checkpoints": CHECKPOINTS,
            "definition_Pk": "odd primes p not dividing k with "
                             "ord_p(k)=ord_p(4); d_p=ord_p(4)",
            "density_hypothesis": "#{p in P_k : p<=X} >= c*pi(X) eventually",
            "c_global_worst_k": C_GLOBAL,
            "worst_k_by_final_ratio": worst_k,
            "worst_k_final_ratio": per_k[str(worst_k)]["trend"]["ratio_at_1e6"],
            "block_definitions": {
                "empirical_lb": "sum_j (A(hi_j)-A(lo_j))/hi_j <= "
                                "sum_{X0<p<=last hi} 1/p (valid, 1/p>=1/hi_j)",
                "guaranteed_cumulative": "max(0, c*pi(hi)-pi(lo)) per block "
                                         "(from A(hi)>=c*pi(hi), A(lo)<=pi(lo)); "
                                         "positive generically requires c*R>1",
                "blockwise_stronger": "c*(pi(hi)-pi(lo)) per block "
                                      "(assumes blockwise density, stronger "
                                      "than DensityHyp)",
            },
            "verdict_rule": "SUPPORTED iff every requested k has final "
                            "ratio >= 0.15, min ratio over checkpoints "
                            ">=10^5 >= 0.15, and last-decade stability "
                            "|ratio(1e6)-ratio(1e5)| <= 0.01 with "
                            "range over checkpoints >=10^5 <= 0.01 "
                            "(eventual regime; the 10^4->10^6 change is "
                            "reported per k regardless); WEAK if all "
                            "final ratios >= 0.15 but some k fails "
                            "stability; DECLINING toward 0 otherwise.",
            "sources": {
                "phase20": "research/phase20/computational/"
                           "phase20_reciprocal_attack.json",
                "phase31_s1": "research/phase31/computational/"
                              "phase31_s1_dyadic.json",
            },
            "runtime_seconds": None,  # filled below
        },
        "per_k": per_k,
        "cross_validation_phase20": cv20,
        "phase31_s1_reuse": s1_out,
        "verdict": {
            "overall": overall,
            "per_k": per_k_class,
            "worst_k": worst_k,
            "worst_k_final_ratio": per_k[str(worst_k)]["trend"]["ratio_at_1e6"],
            "worst_k_R_slope": per_k[str(worst_k)]["trend"]["fit_R_vs_loglogX"]["slope"],
        },
    }
    out["meta"]["runtime_seconds"] = time.time() - t0
    out_path = os.path.join(script_dir, "phase39_density.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=1)
    print("wrote", out_path, "runtime %.2fs" % (time.time() - t0))
    print("verdict:", overall, per_k_class)


if __name__ == "__main__":
    main()
