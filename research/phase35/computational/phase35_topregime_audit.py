#!/usr/bin/env python3
"""Phase 35 S1: top-regime audit numerics.

Part 1 (exact, brute force, k=36): for every X <= 10^4 and every
p in admLeFour(36, X) (odd prime p not dividing 36 with
ord_p(36) == ord_p(4) =: d), compare predicates
  P_nat          : d > X//4                     (Lean `not ord <= X/4`)
  P_4d           : X < 4*d                      (division-free)
  P_correct      : 2*d == p-1 and X < 4*d       (recommended t1 form)
  P_sharp_2p     : 2*d == p-1 and 2*p > X+2     (real p > X/2+1, division-free)
  P_sharp_natdiv : 2*d == p-1 and p > X//2 + 1  (nat-div reading of p > X/2+1)
  P_sloppy_real  : 2*d == p-1 and 2*p > X       (real p > X/2, annulus form)
  P_sloppy_nat   : 2*d == p-1 and p > X//2      (nat p > X/2)
  P_annulus      : 2*d == p-1 and X//2 < p <= X (same as P_sloppy_nat here,
                   since p <= X is ambient)
Counts (p,X) pair mismatches vs P_nat, distinct-X mismatches, smallest
examples.  Also a supplementary all-odd-primes check of P_nat == P_correct
and P_nat == P_sharp_2p, and hand edge examples (p=3,X=4), (p=5,X=8),
(p=11,X=4 without p<=X ambient).

Part 2 (Chebotarev budget, constants suppressed = 1, natural logs):
  Err_opt(l)  = sqrt(X) * l * log X        (grant n_L ~ l)
  Err_real(l) = sqrt(X) * l^2 * log X      (n_L = l(l-1) ~ l^2, task form)
  Main_l(all) = X/(l*log X),  Main_l(ann) = X/(2*l*log X)
  summed errors over primes l <= X/2 (exact prime sums at X=10^6;
  Y^2/(2logY) / Y^3/(3logY) asymptotics elsewhere),
  Artin-type t1 density c4 (l=2 factor 3/4, odd l factor 1-1/(l(l-1))),
  truncation tradeoff at X=10^6 (cumulative error to Y vs Phi_d tail).
Part 3 (large sieve scales, heuristic): CS overshoot X/(log X)^(3/2),
log10(length 4^X), exact census sum_{top} 1/phi(d_p) at X=10^4.

Stdlib only.  Exit != 0 iff a hard check fails (correct/sharp predicates).
Output: phase35_topregime_audit.json next to this script.
"""
import json
import math
import os
import time

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "phase35_topregime_audit.json")
XMAX_BRUTE = 10_000
K = 36
FAIL = []
T0 = time.time()


def primes_upto(n):
    n = int(n)
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def factorize(n, primes):
    out = []
    x = n
    for q in primes:
        if q * q > x:
            break
        if x % q == 0:
            out.append(q)
            while x % q == 0:
                x //= q
    if x > 1:
        out.append(x)
    return out


def order_mod(a, p, facs_pminus1):
    d = p - 1
    a %= p
    for q in facs_pminus1:
        while d % q == 0 and pow(a, d // q, p) == 1:
            d //= q
    return d


def totient(n, primes):
    r = n
    for q in factorize(n, primes):
        r = r // q * (q - 1)
    return r


def main():
    primes = primes_upto(XMAX_BRUTE)
    # ord_4(p) and adm(36) list
    ord4 = {}
    adm = []          # (p, d, t1)
    all_odd = []      # (p, d, t1)
    half_fail = 0
    for p in primes:
        if p < 3:
            continue
        facs = factorize(p - 1, primes)
        d = order_mod(4, p, facs)
        ord4[p] = d
        if ((p - 1) // 2) % d != 0:
            half_fail += 1
        t1 = (2 * d == p - 1)
        all_odd.append((p, d, t1))
        if p == 3:
            continue  # 3 | 36, excluded from admLeFour 36
        if order_mod(K, p, facs) == d:
            adm.append((p, d, t1))
    if half_fail:
        FAIL.append(f"d_p not dividing (p-1)/2 for {half_fail} odd primes")

    # ---------- Part 1a: brute force over adm(36), all X <= 1e4 ----------
    pred_names = ["P_4d", "P_correct", "P_sharp_2p", "P_sharp_natdiv",
                  "P_sloppy_real", "P_sloppy_nat"]
    mism = {name: 0 for name in pred_names}
    mism_X = {name: set() for name in pred_names}
    examples = {name: [] for name in pred_names}
    pair_count = 0
    for (p, d, t1) in adm:
        four_d = 4 * d
        two_p = 2 * p
        pm1 = p - 1
        for X in range(p, XMAX_BRUTE + 1):
            pair_count += 1
            nat = d > X // 4
            vals = {
                "P_4d": X < four_d,
                "P_correct": t1 and X < four_d,
                "P_sharp_2p": t1 and two_p > X + 2,
                "P_sharp_natdiv": t1 and p > X // 2 + 1,
                "P_sloppy_real": t1 and two_p > X,
                "P_sloppy_nat": t1 and p > X // 2,
            }
            for name, v in vals.items():
                if v != nat:
                    mism[name] += 1
                    mism_X[name].add(X)
                    if len(examples[name]) < 6:
                        examples[name].append(
                            {"p": p, "d": d, "X": X, "X_over_4_nat": X // 4,
                             "nat_pred": nat, "pred": v})
    hard = ["P_4d", "P_correct", "P_sharp_2p", "P_sharp_natdiv"]
    for name in hard:
        if mism[name] != 0:
            FAIL.append(f"adm36 brute: {name} mismatches = {mism[name]} (expected 0)")

    # ---------- Part 1b: supplementary all odd primes ----------
    mism_all = {"P_correct": 0, "P_sharp_2p": 0, "P_sloppy_nat": 0}
    pair_all = 0
    ex_all_sloppy = []
    for (p, d, t1) in all_odd:
        four_d = 4 * d
        for X in range(p, XMAX_BRUTE + 1):
            pair_all += 1
            nat = d > X // 4
            if (t1 and X < four_d) != nat:
                mism_all["P_correct"] += 1
            if (t1 and 2 * p > X + 2) != nat:
                mism_all["P_sharp_2p"] += 1
            sv = t1 and p > X // 2
            if sv != nat:
                mism_all["P_sloppy_nat"] += 1
                if len(ex_all_sloppy) < 6:
                    ex_all_sloppy.append({"p": p, "d": d, "X": X})
    if mism_all["P_correct"] or mism_all["P_sharp_2p"]:
        FAIL.append(f"all-odd-primes check failed: {mism_all}")

    # ---------- Part 1c: hand edge examples ----------
    def ev(p, X):
        d = ord4[p]
        return {"p": p, "X": X, "d": d, "X_over_4_nat": X // 4,
                "nat_top": d > X // 4, "real_top": 4 * d > X,
                "t1_2d_eq_pm1": 2 * d == p - 1,
                "X_lt_4d": X < 4 * d,
                "p_gt_X_over_2_real": 2 * p > X,
                "p_gt_X_over_2_nat": p > X // 2,
                "sharp_2p_gt_Xplus2": 2 * p > X + 2,
                "p_le_X_ambient": p <= X,
                "adm36": any(pp == p for pp, _, _ in adm)}
    edge_examples = [ev(3, 4), ev(3, 5), ev(3, 3), ev(5, 8), ev(5, 7),
                     ev(11, 20), ev(11, 21), ev(11, 19), ev(11, 4)]
    # p=3,X=4: sloppy true, nat/real false (brief's example)
    e = edge_examples[0]
    if not (e["t1_2d_eq_pm1"] and e["p_gt_X_over_2_real"] and not e["nat_top"]
            and not e["real_top"] and not e["X_lt_4d"] and not e["sharp_2p_gt_Xplus2"]):
        FAIL.append(f"edge example p=3,X=4 unexpected: {e}")
    # p=11,X=4: t1 correct-predicate true but p>X ambient excluded
    e11 = edge_examples[-1]
    if not (e11["t1_2d_eq_pm1"] and e11["X_lt_4d"] and not e11["p_le_X_ambient"]):
        FAIL.append(f"edge example p=11,X=4 (no ambient) unexpected: {e11}")

    # checkpoints within brute range: adm / top counts at X=1000, 10000
    checkpoints = {}
    for X in (1000, 10000):
        recs = [(p, d) for (p, d, _) in adm if p <= X]
        top = [(p, d) for (p, d) in recs if d > X // 4]
        checkpoints[str(X)] = {
            "adm_count": len(recs),
            "top_count_nat": len(top),
            "top_frac_of_adm": len(top) / len(recs) if recs else None,
            "sum_inv_phi_top_exact_census": sum(1.0 / totient(d, primes) for _, d in top),
            "all_odd_prime_t1_count_le_X": sum(1 for (pp, dd, tt) in all_odd if pp <= X and tt),
            "all_odd_primes_le_X": sum(1 for (pp, _, _) in all_odd if pp <= X),
        }

    # ---------- Part 2: Chebotarev budget ----------
    def budget_row(X, ell):
        logX = math.log(X)
        err_opt = math.sqrt(X) * ell * logX
        err_real = math.sqrt(X) * ell * ell * logX
        main_all = X / (ell * logX)
        main_ann = X / (2 * ell * logX)
        return {"X": X, "ell": ell, "theta": math.log(ell) / logX if ell > 1 else 0.0,
                "Err_opt": err_opt, "Err_real": err_real,
                "Main_l_all": main_all, "Main_l_ann": main_ann,
                "Err_opt_over_Main_all": err_opt / main_all,
                "Err_opt_over_Main_ann": err_opt / main_ann,
                "Err_real_over_Main_all": err_real / main_all,
                "Err_real_over_Main_ann": err_real / main_ann,
                "Err_opt_over_X_over_logX": err_opt / (X / logX),
                "Err_real_over_X_over_logX": err_real / (X / logX)}

    budget = []
    for X in (10**4, 10**6, 10**8):
        for theta in (0.0, 1 / 6, 0.25, 0.5, 0.75):
            ell = 2.0 if theta == 0 else X ** theta
            budget.append(budget_row(X, ell))
        budget.append(budget_row(X, X / 2.0))

    # Artin-type t1 density: factor l=2 is 3/4 (good mod 8), odd l: 1-1/(l(l-1))
    pr_big = primes_upto(10**6)
    c4 = 0.75
    artin_all = 1.0
    for ell in pr_big:
        artin_all *= (1.0 - 1.0 / (ell * (ell - 1))) if ell != 2 else 0.5
        if ell != 2:
            c4 *= (1.0 - 1.0 / (ell * (ell - 1)))
    # tail correction negligible: prod_{l>1e6} ~ exp(-sum l^-2) ~ 1 - O(1/(1e6 log))
    density = {"c_t1_heuristic_l2_factor_3_4_times_odd_product_to_1e6": c4,
               "artin_const_all_l_to_1e6_for_comparison": artin_all,
               "note": "heuristic independence product; tail beyond 1e6 "
                       "changes product by <1e-5 relative"}

    # summed errors: exact prime sums at X=1e6 (l <= 5e5), asymptotics at 1e4/1e8
    def prime_sums_upto(Y, pr):
        s1 = sum(q for q in pr if q <= Y)
        s2 = sum(q * q for q in pr if q <= Y)
        return s1, s2

    summed = {}
    for X in (10**4, 10**6, 10**8):
        Y = X / 2.0
        logX = math.log(X)
        if X == 10**6:
            s1, s2 = prime_sums_upto(Y, pr_big)
            exact = True
        else:
            s1 = Y * Y / (2 * math.log(Y))
            s2 = Y ** 3 / (3 * math.log(Y))
            exact = False
        err_opt_sum = math.sqrt(X) * logX * s1
        err_real_sum = math.sqrt(X) * logX * s2
        main_t1_ann = c4 * X / (2 * logX)   # heuristic t1 annulus main
        summed[str(X)] = {
            "Y=X/2": Y, "exact_prime_sums": exact,
            "sum_l": s1, "sum_l2": s2,
            "SumErr_opt": err_opt_sum, "SumErr_real": err_real_sum,
            "SumErr_opt_over_X_over_logX": err_opt_sum / (X / logX),
            "SumErr_real_over_X_over_logX": err_real_sum / (X / logX),
            "SumErr_opt_over_t1ann_main_c4": err_opt_sum / main_t1_ann,
            "SumErr_real_over_t1ann_main_c4": err_real_sum / main_t1_ann,
            "t1ann_main_heuristic_c4_X_over_2logX": main_t1_ann,
        }

    # truncation tradeoff at X=1e6: cumulative err to Y vs Phi_d tail bound
    X0 = 10**6
    logX0 = math.log(X0)
    tradeoff = {}
    for theta in (1 / 6, 0.25, 0.5, 0.75):
        Y = X0 ** theta
        s1, s2 = prime_sums_upto(Y, pr_big)
        cum_opt = math.sqrt(X0) * logX0 * s1
        cum_real = math.sqrt(X0) * logX0 * s2
        D = X0 / (2.0 * Y)
        tail = (3.0 * D * D / math.pi ** 2) * (math.log(5.0) / math.log(2.0))
        tradeoff[f"theta={theta:.4f}"] = {
            "Y": Y, "D=X/(2Y)": D,
            "cumErr_opt": cum_opt, "cumErr_real": cum_real,
            "cumErr_opt_over_X_over_logX": cum_opt / (X0 / logX0),
            "cumErr_real_over_X_over_logX": cum_real / (X0 / logX0),
            "tail_bound": tail,
            "tail_over_X_over_logX": tail / (X0 / logX0),
        }

    # ---------- Part 3: large-sieve / CS scales ----------
    cs_rows = []
    for X in (10**4, 10**6, 10**8):
        logX = math.log(X)
        cs_rows.append({
            "X": X,
            "log10_length_4_pow_X": X * math.log10(4.0),
            "Q_squared_scale": (X / 2.0) ** 2,
            "CS_over_Main_heuristic_scale_X_over_logX_3half": X / logX ** 1.5,
            "sum_top_inv_phi_heuristic_scale_1_over_logX": 1.0 / logX,
            "LS2_heuristic_scale_X_squared": float(X) ** 2,
        })

    result = {
        "k_brute": K, "XMAX_brute": XMAX_BRUTE,
        "adm36_count_le_1e4": len(adm),
        "all_odd_prime_count_le_1e4": len(all_odd),
        "ord4_divides_half_failures": half_fail,
        "brute_adm36": {
            "pairs_checked_p_le_X_le_1e4": pair_count,
            "mismatch_pairs_vs_P_nat": mism,
            "mismatch_distinct_X_vs_P_nat": {k: len(v) for k, v in mism_X.items()},
            "smallest_examples": examples,
        },
        "brute_all_odd_primes_supplementary": {
            "pairs_checked": pair_all,
            "mismatch_pairs_vs_P_nat": mism_all,
            "sloppy_smallest_examples": ex_all_sloppy,
        },
        "edge_examples": edge_examples,
        "checkpoints_exact_census": checkpoints,
        "chebotarev_density_c4": density,
        "chebotarev_budget_constants_suppressed": {
            "formulas": {
                "Err_opt(l)": "sqrt(X)*l*logX (grant n_L~l)",
                "Err_real(l)": "sqrt(X)*l^2*logX (n_L=l(l-1)~l^2)",
                "Main_l_all": "X/(l*logX) (density 1/l)",
                "Main_l_ann": "X/(2*l*logX) (annulus (X/2,X])",
                "ratio_real_all": "l^3 (logX)^2 / sqrt(X) = X^(3theta-1/2)(logX)^2 at l=X^theta",
                "ratio_opt_all": "l^2 (logX)^2 / sqrt(X) = X^(2theta-1/2)(logX)^2",
            },
            "rows": budget,
            "summed_over_l_le_X_over_2": summed,
            "truncation_tradeoff_X_eq_1e6": tradeoff,
        },
        "large_sieve_scales": cs_rows,
        "runtime_sec": time.time() - T0,
        "failures": FAIL,
    }
    with open(OUT, "w") as f:
        json.dump(result, f, indent=1)

    print(f"wrote {OUT}  runtime {result['runtime_sec']:.1f}s")
    print(f"adm36<=1e4: {len(adm)}  pairs checked: {pair_count}")
    print("mismatch pairs vs P_nat (adm36):", mism)
    print("mismatch distinct X (adm36):",
          {k: len(v) for k, v in mism_X.items()})
    print("all-odd-primes mismatches:", mism_all, "pairs:", pair_all)
    print("checkpoints:", json.dumps(checkpoints, indent=1))
    print(f"c4 heuristic = {c4:.6f}  Artin(all l) = {artin_all:.6f}")
    for X in (10**4, 10**6, 10**8):
        r = [b for b in budget if b["X"] == X and b["ell"] == X / 2.0][0]
        print(f"X={X} l=X/2: Err_opt/Main_all={r['Err_opt_over_Main_all']:.3e} "
              f"Err_real/Main_all={r['Err_real_over_Main_all']:.3e} "
              f"Err_opt/Main_ann={r['Err_opt_over_Main_ann']:.3e}")
    print("summed:", json.dumps(summed, indent=1))
    print("tradeoff X=1e6:", json.dumps(tradeoff, indent=1))
    print("CS scales:", json.dumps(cs_rows, indent=1))
    if FAIL:
        print("FAILURES:", FAIL)
        return 1
    print("failures: []")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
