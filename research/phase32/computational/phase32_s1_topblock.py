#!/usr/bin/env python3
"""Phase 32 (S1) top-block audit: moving split ord_p(4) > X/4 vs <= X/4.

Stdlib only.  Exact adm census (Phase 17/20/31 S1 criterion) for
k = 36, 18, 10 up to XMAX (default 10^7), split at each checkpoint X by
    top(X)   = {p in P_k, p <= X : 4*d_p > X}         (d_p = ord_p(4))
    small(X) = complement.
Reports, per (k, X): counts (total/top/small/annulus t=1 vs t>=2),
mu-model masses MainMu = sum mu_p/phi(d_p), mu_p = log(p log4)-log(log p)
(Phase 31 S1 model; labelled heuristic, NOT the true Main), phi(d_p)
statistics on top, and Cauchy-Schwarz overshoot proxies for the small
part under the Poisson omega model:
    E[pairs_p] = mu_p + mu_p^2/phi_p,   E[omega_p^2] = mu_p + mu_p^2,
    CS_ideal using E|D_p|^2 ~ mu_p/phi_p (model expectation, NOT a bound).
The rigorous CS ingredient used in the report is the corrected Phase 26
bound |D_p|^2 <= pairs_p (with pairs_p <= omega_p^2); the numbers here
replace omega_p by its model mean and are labelled heuristic.
Also: Phase 26 truncated all-p CS context parsed from
phase26_offdiag.json, and a small explicit counterexample search to the
universal claim "top p => every q|4^p-k has e_q > X" (regime (b)).

Run: python research/phase32/computational/phase32_s1_topblock.py [--xmax N]
"""
import argparse, bisect, json, math, time
from array import array
from itertools import compress

T0 = time.time()
def log(*a):
    print(f"[{time.time()-T0:6.1f}s]", *a, flush=True)

def build_spf(X):
    spf = array("i", range(X + 1))
    sq = int(X ** 0.5) + 1
    is_p = bytearray(b"\x01") * (X + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, sq + 1):
        if is_p[i]:
            start = i * i
            cnt = (X - start) // i + 1
            is_p[start::i] = b"\x00" * cnt
            spf[start::i] = array("i", [i]) * cnt
    primes = list(compress(range(2, X + 1), is_p[2:]))
    return spf, primes

def distinct_factors(n, spf):
    out = []
    while n > 1:
        q = spf[n]
        if q == n:
            out.append(n); break
        out.append(q)
        while n % q == 0:
            n //= q
    return out

def totient(n, spf):
    if n == 1: return 1
    r = n
    for q in distinct_factors(n, spf):
        r = r // q * (q - 1)
    return r

def order_from_factors(a, p, facs):
    d = p - 1; a %= p
    for q in facs:
        while d % q == 0 and pow(a, d // q, p) == 1:
            d //= q
    return d

def quantile(sorted_vals, q):
    if not sorted_vals: return None
    return sorted_vals[min(len(sorted_vals)-1, int(q*len(sorted_vals)))]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xmax", type=int, default=10_000_000)
    ap.add_argument("--out", default="research/phase32/computational/phase32_s1_topblock.json")
    args = ap.parse_args()
    XMAX = args.xmax
    KS = [36, 18, 10]
    checkpoints = [x for x in (1000, 10000, 100000, 1000000, 10000000) if x <= XMAX]
    if checkpoints[-1] != XMAX:
        checkpoints.append(XMAX)
    log("building spf up to", XMAX)
    spf, primes = build_spf(XMAX)
    log("primes:", len(primes))

    # ---- exact adm census (same criterion as Phase 31 S1) ----
    records = {k: [] for k in KS}   # (p, d, t, phi, mu)
    ord4 = {}
    for p in primes:
        if p < 3: continue
        facs = distinct_factors(p - 1, spf)
        d = order_from_factors(4, p, facs)
        ord4[p] = d
        phid = totient(d, spf)
        mu = math.log(p * math.log(4)) - math.log(math.log(p))
        dfac = distinct_factors(d, spf) if d > 1 else []
        t = ((p - 1) // 2) // d
        for k in KS:
            if k % p == 0: continue
            if pow(k % p, d, p) != 1: continue
            if all(pow(k % p, d // q, p) != 1 for q in dfac):
                records[k].append((p, d, t, phid, mu))
    log("census done", {k: len(v) for k, v in records.items()})

    failures = []
    EXPECTED_1E6 = {36: 31267, 18: 15296, 10: 17139}  # Phase 20/26/31 S2

    out = {"XMAX": XMAX, "KS": KS, "mu_model": "mu_p=log(p*log4)-log(log p); "
           "MainMu is a heuristic model mass, NOT true Main",
           "checkpoints": {}}
    for k in KS:
        recs = records[k]
        cps = []
        for X in checkpoints:
            agg = dict(X=X, N=0, Ntop=0, Nsmall=0, Nann=0, Nann_t1=0, Nann_tge2=0,
                       Nle_half=0, cum_t1=0, boundary_t1_nontop=0,
                       S_tot=0.0, S_top=0.0,
                       MainMu_tot=0.0, MainMu_top=0.0,
                       sumMu_tot=0.0, sumMu_top=0.0, sumMu_small=0.0,
                       sumPairsPois_tot=0.0, sumPairsPois_top=0.0, sumPairsPois_small=0.0,
                       sumOmegaSqExp_tot=0.0, sumOmegaSqExp_small=0.0, sumOmegaSqExp_top=0.0,
                       sumMuSq_small=0.0,
                       t_top_max=0, char_mism=0, ann_small_tge2_viol=0,
                       d_top_min=None, d_top_max=None,
                       max_mainMu_top=0.0)
            phi_top = []; phid_ratio_top = []
            for (p, d, t, phid, mu) in recs:
                if p > X: break
                agg["N"] += 1
                inv = 1.0 / phid
                mmu = mu * inv
                pairs_pois = mu + mu * mu * inv
                om2exp = mu + mu * mu
                agg["S_tot"] += inv
                agg["MainMu_tot"] += mmu
                agg["sumMu_tot"] += mu
                agg["sumPairsPois_tot"] += pairs_pois
                agg["sumOmegaSqExp_tot"] += om2exp
                if t == 1: agg["cum_t1"] += 1
                is_top = (4 * d > X)
                # proved characterisation check: top <=> t==1 and p > X/2+1 (2p > X+2)
                if is_top != (t == 1 and 2 * p > X + 2):
                    agg["char_mism"] += 1
                if 2 * p <= X:
                    agg["Nle_half"] += 1
                elif 2 * p > X:   # annulus p in (X/2, X]
                    agg["Nann"] += 1
                    if t == 1:
                        agg["Nann_t1"] += 1
                        if not is_top:
                            agg["boundary_t1_nontop"] += 1
                    else:
                        agg["Nann_tge2"] += 1
                        if is_top:
                            agg["ann_small_tge2_viol"] += 1
                if is_top:
                    agg["Ntop"] += 1
                    agg["S_top"] += inv
                    agg["MainMu_top"] += mmu
                    agg["sumMu_top"] += mu
                    agg["sumPairsPois_top"] += pairs_pois
                    agg["sumOmegaSqExp_top"] += om2exp
                    agg["t_top_max"] = max(agg["t_top_max"], t)
                    agg["d_top_min"] = d if agg["d_top_min"] is None else min(agg["d_top_min"], d)
                    agg["d_top_max"] = d if agg["d_top_max"] is None else max(agg["d_top_max"], d)
                    agg["max_mainMu_top"] = max(agg["max_mainMu_top"], mmu)
                    phi_top.append(phid); phid_ratio_top.append(phid / d if d else 0.0)
                else:
                    agg["Nsmall"] += 1
                    agg["sumMu_small"] += mu
                    agg["sumPairsPois_small"] += pairs_pois
                    agg["sumOmegaSqExp_small"] += om2exp
                    agg["sumMuSq_small"] += mu * mu
            agg["MainMu_small"] = agg["MainMu_tot"] - agg["MainMu_top"]
            agg["S_small"] = agg["S_tot"] - agg["S_top"]
            N, Nt, Ns = agg["N"], agg["Ntop"], agg["Nsmall"]
            assert Nt + Ns == N
            lnX = math.log(X)
            agg["frac_top_count"] = Nt / N if N else None
            agg["frac_small_count"] = Ns / N if N else None
            agg["frac_cum_t1"] = agg["cum_t1"] / N if N else None
            agg["frac_ann_t1"] = agg["Nann_t1"] / agg["Nann"] if agg["Nann"] else None
            agg["MainMu_top_share"] = agg["MainMu_top"] / agg["MainMu_tot"] if agg["MainMu_tot"] else None
            agg["one_over_log2X"] = 1.0 / math.log2(X)
            # CS overshoot proxies (heuristic omega model; see docstring)
            def cs(num_pairs, denom):
                return math.sqrt(Ns * num_pairs) / denom if denom else None
            agg["CS_pairsPois_small_over_MainMu_tot"] = cs(agg["sumPairsPois_small"], agg["MainMu_tot"])
            agg["CS_pairsPois_small_over_MainMu_small"] = cs(agg["sumPairsPois_small"], agg["MainMu_small"])
            agg["CS_omegaSqExp_small_over_MainMu_tot"] = cs(agg["sumOmegaSqExp_small"], agg["MainMu_tot"])
            agg["CS_ideal_small_over_MainMu_tot"] = (math.sqrt(Ns * agg["MainMu_small"]) / agg["MainMu_tot"]
                                                    if agg["MainMu_tot"] else None)
            agg["prod_pairsPois_small_over_MainMu_tot_sq"] = (
                Ns * agg["sumPairsPois_small"] / agg["MainMu_tot"] ** 2 if agg["MainMu_tot"] else None)
            agg["sqrt_MainMu_top"] = math.sqrt(agg["MainMu_top"])
            agg["sqrt_MainMu_top_over_MainMu_tot"] = agg["sqrt_MainMu_top"] / agg["MainMu_tot"] if agg["MainMu_tot"] else None
            agg["Nsmall_over_X_over_logX"] = Ns / (X / lnX)
            agg["sumPairsPois_small_over_X"] = agg["sumPairsPois_small"] / X
            agg["sumMu_small_over_X"] = agg["sumMu_small"] / X
            agg["MainMu_tot_over_lnX"] = agg["MainMu_tot"] / lnX
            phi_top.sort(); phid_ratio_top.sort()
            agg["phi_top_min"] = phi_top[0] if phi_top else None
            agg["phi_top_median"] = quantile(phi_top, 0.5)
            agg["phi_over_d_top_min"] = phid_ratio_top[0] if phid_ratio_top else None
            agg["phi_over_d_top_p10"] = quantile(phid_ratio_top, 0.10)
            agg["phi_over_d_top_median"] = quantile(phid_ratio_top, 0.5)
            if agg["char_mism"] or agg["ann_small_tge2_viol"] or (agg["Ntop"] and agg["t_top_max"] != 1):
                failures.append(f"k={k} X={X} char_mism={agg['char_mism']} "
                                f"ann_viol={agg['ann_small_tge2_viol']} t_top_max={agg['t_top_max']}")
            cps.append(agg)
        out["checkpoints"][str(k)] = cps
        # cross-check adm count at 1e6
        if XMAX >= 1000000:
            got = [c for c in cps if c["X"] == 1000000][0]["N"]
            if got != EXPECTED_1E6[k]:
                failures.append(f"k={k} adm@1e6 {got} != expected {EXPECTED_1E6[k]}")
        log(k, "checkpoints done")

    # ---- Phase 20/26 expected counts already checked; Phase31 S1 totals at 1e7 (k=18,36)
    s1_totals = {}
    try:
        s1 = json.load(open("research/phase31/computational/phase31_s1_dyadic.json"))
        for k in (18, 36):
            cp = [c for c in s1["checkpoints"][str(k)] if c["X"] == 10000000]
            if cp:
                s1_totals[str(k)] = sum(b["N"] for b in cp[0]["blocks"])
        out["phase31_s1_adm_totals_at_1e7"] = s1_totals
        if XMAX >= 10000000:
            for k in (18, 36):
                got = [c for c in out["checkpoints"][str(k)] if c["X"] == 10000000][0]["N"]
                if str(k) in s1_totals and got != s1_totals[str(k)]:
                    failures.append(f"k={k} adm@1e7 {got} != Phase31S1 {s1_totals[str(k)]}")
    except FileNotFoundError:
        out["phase31_s1_adm_totals_at_1e7"] = None

    # ---- Phase 26 truncated all-p CS context (Q=1e7), parsed ----
    cs26 = {}
    try:
        p26 = json.load(open("research/phase26/computational/phase26_offdiag.json"))
        for k in KS:
            rows = []
            for cp in p26["per_k"][str(k)]["checkpoints_by_Q"]["10000000"]:
                if cp["X"] > XMAX: continue
                rows.append({
                    "X": cp["X"], "N_all": cp["adm_count"],
                    "sum_pairs_Q": cp["sum_pairs_Q"], "sum_omega_Q": cp["sum_omega_Q"],
                    "Main_Q": cp["Main_Q"], "Main_lb_Qmax": cp["Main_lb_Qmax"],
                    "CS_trunc_all_over_MainQ": math.sqrt(cp["adm_count"] * cp["sum_pairs_Q"]) / cp["Main_Q"],
                    "CS_trunc_all_over_Mainlb": math.sqrt(cp["adm_count"] * cp["sum_pairs_Q"]) / cp["Main_lb_Qmax"],
                    "label": "[COMPUTED truncated] Phase26 Q=1e7, ALL adm p (not split small/top)",
                })
            cs26[str(k)] = rows
    except FileNotFoundError:
        cs26 = {}
    out["phase26_truncated_CS_allp"] = cs26

    # ---- explicit counterexamples: top p with a divisor q, e_q <= X=q (regime (a)) ----
    # For adm t_p=1 prime p and prime q with p < q < 2p-1, q | 4^p-k:
    # set X=q. Then p in (X/2, X], d_p=(p-1)/2 > X/4 (top at X=q),
    # while e_q | (q-1)/2 < X. Hence "every top q has e_q>X" is false.
    counter = {}
    for k in KS:
        found = []
        for (p, d, t, phid, mu) in records[k]:
            if p > 20000: break
            if t != 1: continue
            lo = bisect.bisect_right(primes, p)
            hi = bisect.bisect_left(primes, 2 * p - 1)
            for q in primes[lo:hi]:
                if pow(4, p, q) == k % q:
                    eq = ord4[q]
                    found.append({"k": k, "p": p, "d_p": d, "t_p": t, "q": q, "e_q": eq,
                                  "X_set_equal_q": q, "p_in_top_at_X": bool(4 * d > q),
                                  "e_q_le_X": bool(eq <= q)})
                    break
            if len(found) >= 2: break
        counter[str(k)] = found
    out["counterexamples_top_with_e_q_le_X"] = counter
    for k in KS:
        for ex in counter[str(k)]:
            if not (ex["p_in_top_at_X"] and ex["e_q_le_X"]):
                failures.append(f"counterexample check failed {ex}")

    out["failures"] = failures
    out["runtime_sec"] = time.time() - T0
    with open(args.out, "w") as f:
        json.dump(out, f, indent=1)
    log("wrote", args.out, "failures:", failures)

    for k in KS:
        print(f"\n=== k={k} ===")
        print(f"{'X':>9} {'N':>8} {'Ntop':>8} {'fracTop':>8} {'Nsmall':>8} {'cumt1':>7} {'ann_t1':>7} "
              f"{'MainMu':>8} {'MuTop':>7} {'share':>7} {'CSpr/MainMu':>13} {'CSid/MainMu':>12}")
        for c in out["checkpoints"][str(k)]:
            print(f"{c['X']:>9} {c['N']:>8} {c['Ntop']:>8} {c['frac_top_count']:>8.4f} {c['Nsmall']:>8} "
                  f"{c['frac_cum_t1']:>7.3f} {c['frac_ann_t1'] if c['frac_ann_t1'] is not None else float('nan'):>7.3f} "
                  f"{c['MainMu_tot']:>8.3f} {c['MainMu_top']:>7.3f} {c['MainMu_top_share']:>7.4f} "
                  f"{c['CS_pairsPois_small_over_MainMu_tot']:>13.1f} {c['CS_ideal_small_over_MainMu_tot']:>12.1f}")
    print("\ncounterexamples:", json.dumps(counter))
    if cs26:
        for k in KS:
            r = cs26[str(k)][-1]
            print(f"Phase26 trunc k={k} X={r['X']}: CS_trunc_all/MainQ={r['CS_trunc_all_over_MainQ']:.1f} "
                  f"/Mainlb={r['CS_trunc_all_over_Mainlb']:.1f}")
    return 1 if failures else 0

if __name__ == "__main__":
    raise SystemExit(main())
