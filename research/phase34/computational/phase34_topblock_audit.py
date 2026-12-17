#!/usr/bin/env python3
"""Phase 34 S1: top-block character-sum audit numerics + Chebotarev error budget.

Reads research/phase32/computational/phase32_topblock.json (Phase 32 S2,
[COMPUTED truncated]) and extracts:
  * diagonal TopSum_Q/Main_Q trend per k in {36,18,10},
  * AbsD_top_Q/Main_Q from the grid diag rows (present as AbsD_top_Q),
  * corner bias scales that bound the truncation caveat,
and computes the GRH-effective Chebotarev error budget for the top block
(constants suppressed = 1, natural logs throughout):

  per-prime-l Frobenius field L_l (odd l): optimistic grant n_L ~ l,
  log|Delta_L| << l log l  =>  Err_opt(l) ~ sqrt(X) * l * log X;
  realistic absolute degree n_L ~ l*(l-1)  =>  Err_real(l) ~ sqrt(X) * l^2 * log X.
  Fixed-l sector main (all primes, heuristic density 1/l):
      Main_l ~ X / (l * log X);   density-suppressed main ~ X/log X.

Output: phase34_topblock_audit.json next to this script.  Exit != 0 on any
failed consistency check.  Stdlib only.
"""
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SRC = os.path.join(HERE, "..", "..", "phase32", "computational",
                   "phase32_topblock.json")
OUT = os.path.join(HERE, "phase34_topblock_audit.json")

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
    return cond


def primes_upto(n):
    n = int(n)
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def main():
    with open(SRC) as f:
        src = json.load(f)

    numerics = {}
    for k in ("36", "18", "10"):
        pk = src["per_k"][k]
        diag = pk["diag_staged_Qmin10X_QMAX"]
        grid_diag = [r for r in pk["grid_X_by_Q_top_small"] if r["is_diag_Q"]]
        check(len(diag) == 7 and len(grid_diag) == 7,
              f"k={k}: diag/grid_diag lengths {len(diag)}/{len(grid_diag)}")
        # nu_top == 0 in every grid row (49/k), hence TopSum_Q = -Main_top_Q
        # and AbsD_top_Q = Main_top_Q exactly in truncated data.
        max_nu_top = max(r["nu_top"] for r in pk["grid_X_by_Q_top_small"])
        check(max_nu_top == 0, f"k={k}: max nu_top over grid = {max_nu_top}")
        max_absdiff = 0.0
        rows = []
        for drow, grow in zip(diag, grid_diag):
            check(drow["X"] == grow["X"] and drow["Q"] == grow["Q"],
                  f"k={k}: diag/grid X,Q mismatch at {drow['X']}")
            # AbsD_top_Q present in grid rows; diag rows carry AbsD_Q only.
            abs_top = grow["AbsD_top_Q"]
            max_absdiff = max(max_absdiff,
                              abs(abs_top - abs(drow["TopSum_Q"])),
                              abs(abs_top - drow["Main_top_Q"]))
            rows.append({
                "X": drow["X"], "Q": drow["Q"],
                "Top_over_MainQ": drow["Top_over_MainQ"],
                "absTop_over_MainQ": drow["absTop_over_MainQ"],
                "AbsD_top_over_MainQ": abs_top / drow["Main_Q"],
                "AbsD_top_Q": abs_top,
                "Main_top_share": drow["Main_top_share"],
                "nu_top": drow["nu_top"],
                "count_top": drow["count_top"],
                "MainMu_top_share": drow["MainMu_top_share"],
            })
        check(max_absdiff < 1e-12,
              f"k={k}: AbsD_top vs |TopSum|/Main_top max diff {max_absdiff}")
        # diagonal |TopSum|/Main_Q strictly decreasing
        mono = all(rows[i]["absTop_over_MainQ"] > rows[i + 1]["absTop_over_MainQ"]
                   for i in range(len(rows) - 1))
        check(mono, f"k={k}: diagonal absTop/Main_Q not strictly decreasing")
        corner = pk["summary_at_corner"]
        bias = src["run_info"]["bias_scales_at_corner"][k]
        numerics[k] = {
            "diag_rows": rows,
            "diag_absTop_over_MainQ_strictly_decreasing": mono,
            "max_nu_top_over_grid": max_nu_top,
            "max_absdiff_AbsDtop_vs_absTopSum": max_absdiff,
            "corner": {
                "X": corner["X"], "QMAX": corner["QMAX"],
                "count_top": corner["count_top"],
                "frac_top_of_adm": corner["frac_top_of_adm"],
                "nu_top_QMAX": corner["nu_top_QMAX"],
                "Main_QMAX": corner["Main_QMAX"],
                "Main_top_QMAX": corner["Main_top_QMAX"],
                "Top_over_MainQ": corner["Top_over_MainQ"],
                "AbsD_top_over_MainQ_corner":
                    rows[-1]["AbsD_top_over_MainQ"],
                "AbsD_QMAX_total": corner["AbsD_QMAX"],
                "MainMu_top_share_at_XMAX": corner["MainMu_top_share_at_XMAX"],
                "MainMu_top_share_at_10000": corner["MainMu_top_share_at_10000"],
            },
            "bias_at_corner": {
                "sqrt_missing_lb_over_MainQMAX":
                    bias["sqrt_missing_lb_over_MainQMAX"],
                "sqrt_mu_missing_top_over_MainQMAX":
                    bias["sqrt_mu_missing_top_over_MainQMAX"],
                "corner_absTop_over_MainQ": bias["corner_absTop_over_MainQ"],
                "ratio_lb_scale_to_corner_top":
                    bias["sqrt_missing_lb_over_MainQMAX"]
                    / bias["corner_absTop_over_MainQ"],
                "one_nu_hit_ratio_impact": 1.0 / corner["Main_QMAX"],
            },
        }

    # ---- Chebotarev error budget (constants suppressed = 1, natural log) ----
    def budget_row(X, ell):
        logX = math.log(X)
        err_opt = math.sqrt(X) * ell * logX          # task grant: n_L ~ l
        err_real = math.sqrt(X) * ell * ell * logX   # n_L ~ l*(l-1) ~ l^2
        main_dens = X / (ell * logX)                 # c_l ~ 1/l
        main_supp = X / logX                         # c_l suppressed
        return {
            "X": X, "ell": ell, "theta": math.log(ell) / logX,
            "Err_opt": err_opt,
            "Err_opt_over_Main_density": err_opt / main_dens,
            "Err_opt_over_Main_suppressed": err_opt / main_supp,
            "Err_real": err_real,
            "Err_real_over_Main_density": err_real / main_dens,
            "Main_density_c_l_eq_1_over_l": main_dens,
        }

    budget = []
    for X in (10**4, 10**6, 10**8):
        for theta in (0.0, 1/6, 0.25, 0.5, 0.75, 1.0):
            ell = max(2.0, X ** theta) if theta > 0 else 2.0
            budget.append(budget_row(X, ell))
        budget.append(budget_row(X, X / 2.0))

    # Summed errors at X=10^6 by exact prime sum; asymptotic form elsewhere.
    X0 = 10**6
    logX0 = math.log(X0)
    pr = primes_upto(X0 // 2)
    def prime_sum_le(Y):
        return sum(p for p in pr if p <= Y)
    summed = {}
    for Y, lab in ((10**0.25 * X0**0.25 and X0**0.25, "X^(1/4)"),
                   (math.sqrt(X0), "X^(1/2)"), (X0 / 2.0, "X/2")):
        S = prime_sum_le(Y)
        err_sum = math.sqrt(X0) * logX0 * S
        summed[lab] = {
            "Y": Y, "sum_primes_le_Y": S,
            "SumErr_opt": err_sum,
            "SumErr_over_X_over_logX": err_sum / (X0 / logX0),
        }
    # Tail bound: p in (X/2,X] failing maximality only via l>Y has
    # ord_p(4)=d <= X/(2Y), p | Phi_d(4), #{p: ord=d} <= phi(d)*log5/log2.
    # sum_{d<=D} phi(d) ~ 3D^2/pi^2.
    tail = {}
    for theta in (0.25, 0.5, 0.75):
        Y = X0 ** theta
        D = X0 / (2.0 * Y)
        bound = (3.0 * D * D / math.pi**2) * (math.log(5.0) / math.log(2.0))
        tail[f"theta={theta}"] = {
            "Y": Y, "D=X/(2Y)": D, "tail_bound_order": bound,
            "tail_bound_over_X_over_logX": bound / (X0 / logX0),
        }

    result = {
        "source": "research/phase32/computational/phase32_topblock.json "
                  "[COMPUTED truncated]",
        "numerics_per_k": numerics,
        "chebotarev_budget_constants_suppressed": {
            "formulas": {
                "Err_opt(l)": "sqrt(X)*l*logX  (grant n_L~l, logDelta<<l*logl)",
                "Err_real(l)": "sqrt(X)*l^2*logX  (n_L~l*(l-1), odd l)",
                "Main_l_density": "X/(l*logX)  (c_l~1/l)",
                "Main_suppressed": "X/logX",
            },
            "rows": budget,
            "summed_at_X=1e6_exact_prime_sums": summed,
            "tail_bound_at_X=1e6": tail,
        },
        "failures": FAIL,
    }
    with open(OUT, "w") as f:
        json.dump(result, f, indent=1)

    print(f"wrote {OUT}")
    for k, v in numerics.items():
        c = v["corner"]
        print(f"k={k}: corner Top/Main_Q={c['Top_over_MainQ']:.6f} "
              f"AbsD_top/Main_Q={c['AbsD_top_over_MainQ_corner']:.6f} "
              f"nu_top={c['nu_top_QMAX']} max_nu_top_grid="
              f"{v['max_nu_top_over_grid']} diag_decreasing="
              f"{v['diag_absTop_over_MainQ_strictly_decreasing']}")
        print(f"  diag absTop/Main_Q: " +
              " ".join(f"{r['absTop_over_MainQ']:.5f}" for r in v["diag_rows"]))
        b = v["bias_at_corner"]
        print(f"  bias lb scale/corner = {b['ratio_lb_scale_to_corner_top']:.1f}x; "
              f"one hit shifts ratio by {b['one_nu_hit_ratio_impact']:.3f}")
    print("budget X=1e6 rows (ell, Err_opt/Main_density, Err_real/Main_density):")
    for r in budget:
        if r["X"] == 10**6:
            print(f"  ell={r['ell']:.1f} theta={r['theta']:.3f} "
                  f"opt/dens={r['Err_opt_over_Main_density']:.3e} "
                  f"real/dens={r['Err_real_over_Main_density']:.3e} "
                  f"opt/supp={r['Err_opt_over_Main_suppressed']:.3e}")
    print("summed at X=1e6:", json.dumps(summed, indent=1))
    print("tail at X=1e6:", json.dumps(tail, indent=1))
    if FAIL:
        print("FAILURES:", FAIL)
        return 1
    print("failures: []")
    return 0


if __name__ == "__main__":
    sys.exit(main())
