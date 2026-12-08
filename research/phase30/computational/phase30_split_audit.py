#!/usr/bin/env python3
"""Phase 30 (S2) small/large order split audit, base 4, k in {36, 18, 10}.

Question: split admLeFour k X by d_p = ord_p(4) <= Y vs > Y (Y = X^theta).
Can either part of  sum_p D_p = o(Main(X)),  D_p = nu_p - main_p, be closed
separately (finiteness on the small side, Cauchy-Schwarz on the large side)?

This script computes, from exact admissible-prime enumeration to X = 10^6
(standard library only; method of Phase 20/26):

  * S-mass split:  S(X) = sum_{p adm} 1/phi(d_p),  S_le(Y,X) its d_p<=Y part,
    counts N_le, and the same at checkpoints X = 10^3..10^6 for
    Y = floor(X^theta), theta in {1/4, 1/2}, plus fixed Y in {100,1000,10000}
    (saturation check);
  * per-d multiplicity of admissible primes (how many adm primes share a d);
  * large-part Cauchy-Schwarz diagnostics at X = 10^6 using the TRUNCATED
    totals of Phase 26 (Q = 10^7: Main_Q, Main_lb, sum_pairs_Q, sum_omega_Q,
    sum_m_lb, omega_Q distribution) -- every such quantity is labelled
    [COMPUTED truncated] and used only as a scale diagnostic for bounds
    whose true (untruncated) inputs are unavailable at this scale;
  * cross-checks against Phase 20 JSON subsequence_at_1e6 (S-shares at
    d<=100/1000/10000) and Phase 26 JSON totals.

S is NOT Main: Main(X) = sum_p omega_p/phi(d_p) with omega_p the (true,
unfactored) count of prime divisors q>p of 4^p-k with q ∤ d_p.  Phase 20
shares are S-shares; they are reported as S-shares throughout, with the
Main_Q/S and Main_lb/S total ratios as the (truncated) scale comparison.

Exit code 0 iff all internal consistency checks pass.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from collections import Counter
from pathlib import Path

KS = [36, 18, 10]
XMAX = 1_000_000
CHECKPOINTS = [1_000, 10_000, 100_000, 1_000_000]
THETAS = [0.25, 0.5]
FIXED_YS = [100, 1000, 10000]
TRUNC = "[COMPUTED truncated]"


# --------------------------------------------------------------------- sieve
def sieve_primes(n: int) -> list[int]:
    if n < 2:
        return []
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            start = i * i
            s[start:n + 1:i] = b"\x00" * (((n - start) // i) + 1)
    return [i for i in range(2, n + 1) if s[i]]


def factor_small(n: int, primes: list[int]) -> dict[int, int]:
    out: dict[int, int] = {}
    x = n
    for q in primes:
        if q * q > x:
            break
        if x % q == 0:
            c = 0
            while x % q == 0:
                x //= q
                c += 1
            out[q] = c
    if x > 1:
        out[x] = out.get(x, 0) + 1
    return out


def totient(n: int, primes: list[int]) -> int:
    if n <= 1:
        return 1
    result = n
    for q in factor_small(n, primes):
        result = result // q * (q - 1)
    return result


def order_mod_prime(a: int, p: int, fac_pminus1: dict[int, int]) -> int:
    a %= p
    d = p - 1
    for q, e in fac_pminus1.items():
        for _ in range(e):
            if pow(a, d // q, p) == 1:
                d //= q
    return d


def compute_admissible(xmax: int, primes_all: list[int], ks: list[int]):
    """records per k: {p, d, phi} with d = ord_p(4) = ord_p(k), p ∤ k, p odd."""
    adm: dict[int, list[dict]] = {k: [] for k in ks}
    primes_le = [p for p in primes_all if 3 <= p <= xmax]
    fac = {p: factor_small(p - 1, primes_all) for p in primes_le}
    ord4 = {p: order_mod_prime(4, p, fac[p]) for p in primes_le}
    for k in ks:
        for p in primes_le:
            if k % p == 0:
                continue
            d4 = ord4[p]
            if order_mod_prime(k % p, p, fac[p]) != d4:
                continue
            adm[k].append({"p": p, "d": d4, "phi": totient(d4, primes_all)})
    return adm


# --------------------------------------------------------------------- splits
def split_stats(records, X: int, Y: float):
    tot = [r for r in records if r["p"] <= X]
    small = [r for r in tot if r["d"] <= Y]
    S = sum(1.0 / r["phi"] for r in tot)
    Ss = sum(1.0 / r["phi"] for r in small)
    return {
        "X": X, "Y": Y, "Y_floor": int(Y),
        "N": len(tot), "N_small": len(small), "N_large": len(tot) - len(small),
        "S": S, "S_small": Ss, "S_large": S - Ss,
        "share_small_of_S": (Ss / S) if S > 0 else None,
        "share_large_of_S": ((S - Ss) / S) if S > 0 else None,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description="Phase 30 small/large split audit")
    ap.add_argument("--xmax", type=int, default=XMAX)
    args = ap.parse_args()
    t0 = time.time()
    failures: list[str] = []

    here = Path(__file__).resolve().parent
    research = here.parents[1]
    p20_path = research / "phase20" / "computational" / "phase20_reciprocal_attack.json"
    p26_path = research / "phase26" / "computational" / "phase26_offdiag.json"
    p29_path = research / "phase29" / "computational" / "phase29_htad.json"
    p20 = json.loads(p20_path.read_text(encoding="utf-8"))
    p26 = json.loads(p26_path.read_text(encoding="utf-8"))
    p29 = json.loads(p29_path.read_text(encoding="utf-8"))

    primes = sieve_primes(args.xmax)
    adm = compute_admissible(args.xmax, primes, KS)
    print(f"admissible enumeration done ({time.time()-t0:.1f}s)", flush=True)

    per_k: dict[str, dict] = {}
    for k in KS:
        recs = adm[k]
        track = p20["tracks"][f"a=4,k={k}"]
        sub = track["subsequence_at_1e6"]
        S_tot = sum(1.0 / r["phi"] for r in recs)

        # cross-check vs Phase 20 final + subsequence_at_1e6 (exact reuse)
        cc = {
            "adm_count_ours": len(recs),
            "adm_count_phase20": int(track["final"]["adm_count"]),
            "S_ours": S_tot,
            "S_phase20": float(track["final"]["S"]),
            "S_abs_diff": abs(S_tot - float(track["final"]["S"])),
        }
        if cc["adm_count_ours"] != cc["adm_count_phase20"] or cc["S_abs_diff"] > 1e-9:
            failures.append(f"k={k} Phase20 final mismatch: {cc}")

        # T1: X = 10^6 fixed-Y table (Y = 32 ~ (10^6)^(1/4), 100, 1000, 10000)
        t1 = []
        for Y in [32, 100, 1000, 10000]:
            st = split_stats(recs, args.xmax, Y)
            row = {**st, "label": "exact (S, counts)"}
            key = {32: None, 100: "d_le_100", 1000: "d_le_1000", 10000: "d_le_10000"}[Y]
            if key is not None:
                ref = sub[key]
                row["phase20_count"] = int(ref["count"])
                row["phase20_share"] = float(ref["share_of_S"])
                row["phase20_S_small"] = float(ref["S_contrib"])
                if (st["N_small"] != int(ref["count"])
                        or abs(st["S_small"] - float(ref["S_contrib"])) > 1e-9
                        or abs(st["share_small_of_S"] - float(ref["share_of_S"])) > 1e-12):
                    failures.append(f"k={k} Y={Y} Phase20 subsequence mismatch: "
                                    f"ours={st} ref={ref}")
            t1.append(row)

        # T2: theta trend, Y = floor(X^theta) at checkpoints
        t2 = []
        for X in CHECKPOINTS:
            if X > args.xmax:
                continue
            for th in THETAS:
                st = split_stats(recs, X, X ** th)
                st["theta"] = th
                t2.append(st)

        # T3: fixed-Y saturation (S_small(X) at checkpoints + last increments)
        t3 = []
        for Y in FIXED_YS:
            rows = [split_stats(recs, X, Y) for X in CHECKPOINTS if X <= args.xmax]
            incs = [round(rows[i + 1]["S_small"] - rows[i]["S_small"], 6)
                    for i in range(len(rows) - 1)]
            t3.append({"Y": Y, "rows": rows, "S_small_increments": incs})

        # T4: per-d multiplicity among admissible primes with d <= Y
        t4 = []
        for Y in [32, 100, 1000, 10000]:
            c = Counter(r["d"] for r in recs if r["d"] <= Y)
            t4.append({
                "Y": Y, "N_small": sum(c.values()), "distinct_d": len(c),
                "max_count_per_d": max(c.values(), default=0),
                "n_d_with_count_ge_2": sum(1 for v in c.values() if v >= 2),
            })

        # T5: large-part CS diagnostics at X=10^6 from Phase 26 truncated totals
        fin7 = p26["per_k"][str(k)]["checkpoints_by_Q"]["10000000"][-1]
        fin6 = p26["per_k"][str(k)]["checkpoints_by_Q"]["1000000"][-1]
        s29 = p29["per_k"][str(k)]["summary_at_corner"]
        N = len(recs)
        sum_pairs_Q = float(fin7["sum_pairs_Q"])          # truncated, Q=10^7
        sum_omega_Q = float(fin7["sum_omega_Q"])          # truncated
        sum_m_lb = float(fin7["sum_m_lb"])                # rigorous lb count of missing q
        sum_omega_lb = sum_omega_Q + sum_m_lb             # <= true sum omega_p
        Main_Q = float(fin7["Main_Q"])                    # truncated <= Main
        Main_lb = float(fin7["Main_lb_Qmax"])             # rigorous lb for true Main
        dist = fin7["omega_Q_distribution"]
        n_omegaQ_ge1 = N - int(dist["0"])                 # #{p: omega_Q >= 1}
        if sum_pairs_Q < sum_omega_Q:
            failures.append(f"k={k} pairs_Q < omega_Q in Phase26 totals")
        if abs(Main_Q - float(s29["Main_QMAX"])) > 1e-9:
            failures.append(f"k={k} Phase26/29 Main_QMAX mismatch")
        cs_rows = []
        for th, Y in [(0.25, 32), (0.5, 1000)]:
            st = split_stats(recs, args.xmax, Y)
            Nl, Ss_large = st["N_large"], st["S_large"]
            # unweighted CS granting the (false for W) bound sum|D|^2 <= Main:
            #   bound/Main_Q = sqrt(N_large / Main_Q)
            # unweighted CS with the proved Lean bound sum|D|^2 <= sum pairs_p
            #   (total pairs_Q used: an upper bound for the large-only sum):
            #   bound/Main_Q = sqrt(N_large * sum_pairs_Q) / Main_Q
            # weighted CS, w_p = 1/phi(d_p):  |sum D|^2 <= (sum w)(sum |D|^2/w),
            #   Poisson scale sum |D|^2/w ~ sum omega_p (use sum_omega_lb <= true):
            #   bound/Main_lb = sqrt(S_large * sum_omega_lb) / Main_lb
            # triangle route sum|D_p| <= sum sqrt(pairs_p): RHS >= sum sqrt(omega_Q)
            #   >= #{omega_Q>=1} (truncated lower bound for the route's RHS)
            cs_rows.append({
                "theta": th, "Y_approx": Y, "label": TRUNC,
                "N_large": Nl, "S_large": Ss_large,
                "sqrt_NL_over_MainQ_granting_W_le_Main": math.sqrt(Nl / Main_Q),
                "sqrt_NL_pairsQ_over_MainQ_Lean_bound": math.sqrt(Nl * sum_pairs_Q) / Main_Q,
                "weighted_w_inv_phi_sqrt_Slarge_sumomega_lb_over_Mainlb":
                    math.sqrt(Ss_large * sum_omega_lb) / Main_lb,
                "triangle_RHS_lb_count_omegaQ_ge1_over_Mainlb": n_omegaQ_ge1 / Main_lb,
                "count_omegaQ_ge1": n_omegaQ_ge1,
                "needed_W_threshold_Mainlb_sq_over_NL": Main_lb * Main_lb / Nl,
                "Mainlb_over_threshold_ratio": Nl / Main_lb,
                "small_CS_sqrt_Nsmall_over_Mainlb": math.sqrt(st["N_small"] / Main_lb),
                "N_small": st["N_small"],
            })
        # small-CS trend (theta=1/2): sqrt(N_small(X^theta)/Main_lb(X)) needs
        # Main_lb at checkpoints from Phase 26 primary-Q rows.
        mainlb_by_X = {int(c["X"]): float(c["Main_lb_Qmax"])
                       for c in p26["per_k"][str(k)]["checkpoints_by_Q"]["10000000"]}
        small_cs_trend = []
        for X in CHECKPOINTS:
            if X > args.xmax or X not in mainlb_by_X:
                continue
            for th in THETAS:
                st = split_stats(recs, X, X ** th)
                small_cs_trend.append({
                    "X": X, "theta": th, "N_small": st["N_small"],
                    "Main_lb_Q1e7_trunc": mainlb_by_X[X],
                    "sqrt_Nsmall_over_Mainlb": math.sqrt(st["N_small"] / mainlb_by_X[X]),
                })

        per_k[str(k)] = {
            "crosscheck_phase20": cc,
            "T1_X1e6_fixedY_S_split": t1,
            "T2_theta_trend": t2,
            "T3_fixedY_saturation": t3,
            "T4_per_d_multiplicity": t4,
            "T5_large_CS_diagnostics_trunc": {
                "label": TRUNC,
                "N": N, "S": S_tot,
                "Main_Q_Q1e7": Main_Q, "Main_lb_Q1e7": Main_lb,
                "MainQ_over_S": Main_Q / S_tot, "Mainlb_over_S": Main_lb / S_tot,
                "sum_pairs_Q_Q1e7": sum_pairs_Q, "sum_omega_Q_Q1e7": sum_omega_Q,
                "sum_m_lb_Q1e7": sum_m_lb, "sum_omega_lb": sum_omega_lb,
                "Main_Q_Q1e6": float(fin6["Main_Q"]),
                "omega_Q_distribution_Q1e7": dist,
                "rows_by_theta": cs_rows,
                "small_CS_trend": small_cs_trend,
            },
        }
        print(f"k={k}: N={N} S={S_tot:.6f} Main_Q={Main_Q:.4f} Main_lb={Main_lb:.4f} "
              f"({time.time()-t0:.1f}s)", flush=True)
        for r in t1:
            print(f"  Y={r['Y']}: N_small={r['N_small']} S_small={r['S_small']:.4f} "
                  f"share={r['share_small_of_S']:.4f}", flush=True)

    payload = {
        "parameters": {
            "base": 4, "ks": KS, "xmax": args.xmax,
            "checkpoints": CHECKPOINTS, "thetas": THETAS, "fixed_Ys": FIXED_YS,
            "definitions": {
                "P_k": "odd primes p not dividing k with ord_p(k)=ord_p(4)=d_p",
                "S(X)": "sum_{p in P_k, p<=X} 1/phi(d_p)  [NOT Main]",
                "Main(X)": "sum_p omega_p/phi(d_p), omega_p = #{prime q>p: q|4^p-k, q ∤ d_p} (true, unfactored)",
                "D_p": "nu_p - main_p (real; Lean AvgCharSumFour is its ℂ cast)",
                "split": "admLeFour k X filtered by ordFour p <= Y (small) vs Y < ordFour p (large)",
            },
            "labels": "S/count splits are exact at X<=10^6; Main_Q/Main_lb/pairs_Q/CS rows are "
                      + TRUNC + " scale diagnostics (Phase 26, Q=10^7), except Main_lb which is a "
                      "rigorous lower bound for the true Main at these X (Phase 17/26 rem certificate) "
                      "and sum_omega_lb a rigorous lower bound for sum omega_p.",
            "sources": {
                "phase20": "research/phase20/computational/phase20_reciprocal_attack.json subsequence_at_1e6",
                "phase26": "research/phase26/computational/phase26_offdiag.json checkpoints_by_Q[10000000]",
                "phase29": "research/phase29/computational/phase29_htad.json summary_at_corner (Main_QMAX cross-check)",
            },
        },
        "run_info": {"runtime_seconds": round(time.time() - t0, 3),
                     "inconsistencies": len(failures), "failure_notes": failures[:50]},
        "per_k": per_k,
    }
    out = here / "phase30_split_audit.json"
    out.write_text(json.dumps(payload, indent=1) + "\n", encoding="utf-8")
    print(f"JSON written: {out} ({time.time()-t0:.1f}s)", flush=True)
    print(f"inconsistencies: {len(failures)}", flush=True)
    for f in failures:
        print("FAIL:", f, flush=True)
    return 1 if failures else 0


if __name__ == "__main__":
    raise SystemExit(main())
