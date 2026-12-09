#!/usr/bin/env python3
"""
Phase 47 (S1) -- Direct Seed Search for Erdos Problem 479.

Goal: find elements n in A(k) = {n >= 1 : n | 2^n - k} for the remaining
k values, by direct scan (catches every shape: prime powers, semiprimes,
3+ prime factors, odd n, ...), unlike the structured 2pq prime-hit routes
of earlier phases.

Hit test (exactly as specified; Python % works for negative k):
    pow(2, n, n) == k % n

Method
------
1. Calibration: time the pow(2,n,n) loop over the first 200,000 n values
   (k=12) on one core; derive a conservative aggregate-rate estimate
   (calibration rate x cpu_count x 0.55 derating for larger n).
2. Staged scan with multiprocessing.Pool over k (one task per k per stage,
   every n in the stage range scanned, no skipping except n < 2):
   baseline 3,000,000 for every k, then uniform extensions, then
   highest-priority extensions, as long as the measured aggregate rate
   predicts the stage fits inside the time budget.  The final stage may
   be shrunk to the affordable remainder; actual NMAX per k is recorded.
3. Every hit is independently re-verified (pow(2,n,n) == k % n) and
   factored by trial division with all primes <= 10^6 (sieve).

NEW marking (per task definition): a hit is NEW if it is not in the known
list for validation k; every hit for a target k counts as NEW (no prior
seeds were known for the target list, except k=18 may have 86555, which
is treated as known).  Hits are also tiered by size (<=200k,
200001..3M, >3M) so large/fresh hits can be distinguished from small ones.

Outputs: phase47_search.json (next to this file) and
PHASE47_SEARCH_DATA.md (in the parent phase47 directory).
No Lean files are touched.
"""

import argparse
import json
import math
import multiprocessing as mp
import time
from datetime import datetime, timezone
from pathlib import Path

# --------------------------------------------------------------------------
# k lists (priority order as given in the task)
# --------------------------------------------------------------------------
EVEN_TARGETS = [
    12, 14, 20, 22, 24, 26, 28, 30, 34, 38, 40, 44, 46, 50, 52, 54, 56, 58,
    60, 62, 66, 68, 70, 74, 78, 82, 86, 90, 94, 98,
    -6, -10, -14, -18, -22, -26, -30, -34, -38, -42, -46, -50, -54, -58,
    -62, -66, -70,
]
ODD_TARGETS = [
    3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 29, 31, 33, 35, 37, 39, 41,
    43, 45, 47, 49,
    -5, -7, -9, -11, -13, -15, -17, -19, -21, -25, -27, -29,
]
VALIDATION_K = [36, 18, 10, 6, -3]

# Known hits that must be checked for presence (validation).
KNOWN_HITS = {
    36: [1738, 21338],
    -3: [5, 917, 3223, 62911, 326329, 395819],
    6: [10669, 6611474],
    18: [86555],  # from coherent-pool work; verify presence
}

BASELINE_NMAX = 3_000_000
SIEVE_LIMIT = 1_000_000


# --------------------------------------------------------------------------
# Worker (top-level for Windows spawn pickling)
# --------------------------------------------------------------------------
def scan_range(task):
    """Scan n in [lo, hi) for one k. Returns (k, hits, wall_seconds)."""
    k, lo, hi = task
    t0 = time.time()
    hits = []
    for n in range(lo, hi):
        if pow(2, n, n) == k % n:
            hits.append(n)
    return k, hits, time.time() - t0


# --------------------------------------------------------------------------
# Factorization
# --------------------------------------------------------------------------
def sieve_primes(limit):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(math.isqrt(limit)) + 1):
        if sieve[i]:
            step = i
            start = i * i
            sieve[start:limit + 1:step] = b"\x00" * ((limit - start) // step + 1)
    return [i for i, is_p in enumerate(sieve) if is_p]


def factorize(n, primes):
    """Trial division by primes <= 10^6. Returns [[p, exp], ...]."""
    rem = n
    out = []
    for p in primes:
        if p * p > rem:
            break
        if rem % p == 0:
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            out.append([p, e])
    if rem > 1:
        out.append([rem, 1])
    return out


def factorization_str(fac):
    parts = []
    for p, e in fac:
        parts.append(str(p) if e == 1 else f"{p}^{e}")
    return "*".join(parts) if parts else "1"


def classify_shape(n, fac):
    omega = len(fac)
    big_omega = sum(e for _, e in fac)
    is_prime = (omega == 1 and fac[0][1] == 1)
    if is_prime:
        shape = "prime"
    elif omega == 1:
        shape = "prime_power"
    elif big_omega == 2:
        shape = "semiprime"
    else:
        shape = "multiprime"
    is_2pq = (
        len(fac) == 3
        and fac[0] == [2, 1]
        and fac[1][1] == 1
        and fac[2][1] == 1
    )
    return {
        "shape": shape,
        "omega_distinct": omega,
        "Omega_total": big_omega,
        "is_prime": is_prime,
        "is_semiprime": big_omega == 2,
        "is_2pq_shape": is_2pq,
        "is_even": (n % 2 == 0),
    }


def tier_of(n):
    if n <= 200_000:
        return "n<=200000"
    if n <= BASELINE_NMAX:
        return "200001..3000000"
    return "n>3000000"


# --------------------------------------------------------------------------
# Main staged search
# --------------------------------------------------------------------------
def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--budget-seconds", type=float, default=480.0,
                    help="search time budget in seconds (default 480)")
    ap.add_argument("--output-json", type=Path, default=None)
    ap.add_argument("--output-md", type=Path, default=None)
    args = ap.parse_args()

    script_dir = Path(__file__).resolve().parent
    out_json = args.output_json or (script_dir / "phase47_search.json")
    out_md = args.output_md or (script_dir.parent / "PHASE47_SEARCH_DATA.md")

    start_wall = time.time()
    start_iso = datetime.now(timezone.utc).isoformat()
    cpu = mp.cpu_count()
    deadline = start_wall + args.budget_seconds

    all_k = VALIDATION_K + EVEN_TARGETS + ODD_TARGETS
    assert len(all_k) == len(set(all_k)), "duplicate k in lists"
    # Highest-priority subset: first 24 entries of the combined priority
    # order (even list first, in the given order), plus first 8 odd targets.
    top_priority = EVEN_TARGETS[:24] + ODD_TARGETS[:8]

    # ---- Calibration on first 200,000 n values (k=12, single core) ----
    cal_k = 12
    cal_n = 200_000
    t0 = time.time()
    cal_hits = 0
    for n in range(2, cal_n + 2):
        if pow(2, n, n) == cal_k % n:
            cal_hits += 1
    cal_dt = time.time() - t0
    cal_rate_per_core = cal_n / cal_dt
    # Conservative aggregate estimate: larger n are slower per iteration.
    rate_est = cal_rate_per_core * cpu * 0.55
    calibration = {
        "k": cal_k,
        "n_values": cal_n,
        "n_range": [2, cal_n + 1],
        "wall_seconds": round(cal_dt, 4),
        "rate_per_core_n_per_s": round(cal_rate_per_core, 1),
        "hits_in_calibration_range_discarded": cal_hits,
        "cpu_count": cpu,
        "initial_aggregate_rate_est_n_per_s": round(rate_est, 1),
        "derating_factor": 0.55,
        "note": "calibration hits discarded; the baseline stage rescans from n=2",
    }
    print(f"[calibration] {cal_n} n in {cal_dt:.3f}s "
          f"({cal_rate_per_core:,.0f}/s/core, {cal_hits} hits); "
          f"initial agg est {rate_est:,.0f}/s on {cpu} cores", flush=True)

    current_nmax = {k: 1 for k in all_k}   # n=1 not scanned (scan starts at 2)
    hits_by_k = {k: [] for k in all_k}
    stage_records = []

    stages = [
        ("baseline_3M_all", all_k, BASELINE_NMAX),
        ("all_10M", all_k, 10_000_000),
        ("all_20M", all_k, 20_000_000),
        ("top_priority_50M", top_priority, 50_000_000),
        ("all_35M", all_k, 35_000_000),
        ("top_priority_100M", top_priority, 100_000_000),
        ("all_50M", all_k, 50_000_000),
        ("top_priority_200M", top_priority, 200_000_000),
    ]

    def build_tasks(ks, planned_hi, increment=None):
        tasks = []
        for k in ks:
            lo = max(2, current_nmax[k] + 1)
            hi = planned_hi + 1
            if increment is not None:
                hi = min(hi, lo + increment)
            if hi > lo:
                tasks.append((k, lo, hi))
        return tasks

    with mp.Pool(processes=cpu) as pool:
        for stage_name, ks, planned_hi in stages:
            tasks = build_tasks(ks, planned_hi)
            if not tasks:
                stage_records.append({
                    "stage": stage_name, "planned_hi": planned_hi,
                    "status": "skipped_noop", "iterations": 0,
                    "wall_seconds": 0.0, "hits_found": 0,
                })
                continue
            iterations = sum(hi - lo for _, lo, hi in tasks)
            remaining = deadline - time.time()
            est = iterations / rate_est if rate_est > 0 else float("inf")
            shrunk = False
            if est > remaining and stage_name != "baseline_3M_all":
                affordable = remaining * 0.92 * rate_est
                if affordable < 1_000_000 * len(tasks):
                    print(f"[stage {stage_name}] insufficient time "
                          f"(remaining {remaining:.1f}s, est {est:.1f}s); stopping",
                          flush=True)
                    break
                inc = int(affordable // len(tasks))
                tasks = build_tasks(ks, planned_hi, increment=inc)
                iterations = sum(hi - lo for _, lo, hi in tasks)
                shrunk = True
                print(f"[stage {stage_name}] shrunk to affordable increment "
                      f"{inc:,} per k (rem {remaining:.1f}s)", flush=True)
            print(f"[stage {stage_name}] {len(tasks)} tasks, {iterations:,} "
                  f"iterations, est {iterations / rate_est:.1f}s "
                  f"(elapsed {time.time() - start_wall:.1f}s)", flush=True)
            t_stage = time.time()
            stage_hits = 0
            for k, hits, _w in pool.imap_unordered(scan_range, tasks, chunksize=1):
                hits_by_k[k].extend(hits)
                stage_hits += len(hits)
            wall = time.time() - t_stage
            # current_nmax from the tasks actually run
            for k, lo, hi in tasks:
                current_nmax[k] = max(current_nmax[k], hi - 1)
            if wall > 0 and iterations > 0:
                measured = iterations / wall
                # Conservative update: never let the estimate jump up by
                # more than 25% in one stage.
                rate_est = min(measured, rate_est * 1.25) if stage_records else measured
                rate_est = max(rate_est, 1.0)
            stage_records.append({
                "stage": stage_name,
                "planned_hi": planned_hi,
                "status": "shrunk_final" if shrunk else "completed",
                "k_count": len(tasks),
                "iterations": iterations,
                "wall_seconds": round(wall, 3),
                "measured_aggregate_rate_n_per_s": round(iterations / wall, 1) if wall else None,
                "hits_found": stage_hits,
                "elapsed_after_stage_s": round(time.time() - start_wall, 3),
            })
            print(f"[stage {stage_name}] done in {wall:.1f}s, {stage_hits} hits, "
                  f"rate {iterations / wall:,.0f}/s", flush=True)
            if shrunk:
                break

    search_seconds = time.time() - start_wall

    # ---- Factorization + independent re-verification -------------------
    primes = sieve_primes(SIEVE_LIMIT)
    per_k = []
    total_hits = 0
    total_new = 0
    total_new_large = 0
    mismatches = 0

    def category_of(k):
        if k in VALIDATION_K:
            return "validation"
        if k in EVEN_TARGETS:
            return "target_even"
        return "target_odd"

    priority_index = {k: i + 1 for i, k in enumerate(EVEN_TARGETS + ODD_TARGETS)}

    for k in all_k:
        hits_sorted = sorted(set(hits_by_k[k]))
        hit_records = []
        for n in hits_sorted:
            ok = (pow(2, n, n) == k % n)
            if not ok:
                mismatches += 1
                continue
            fac = factorize(n, primes)
            # sanity: product of factorization == n
            prod = 1
            for p, e in fac:
                prod *= p ** e
            assert prod == n, (k, n, fac)
            known = KNOWN_HITS.get(k, [])
            is_new = n not in known
            rec = {
                "n": n,
                "factorization": fac,
                "factorization_str": factorization_str(fac),
                "is_new": is_new,
                "tier": tier_of(n),
                "reverified": True,
            }
            rec.update(classify_shape(n, fac))
            hit_records.append(rec)
        new_hits = [r for r in hit_records if r["is_new"]]
        new_large = [r for r in new_hits if r["n"] > BASELINE_NMAX]
        new_gt200k = [r for r in new_hits if r["n"] > 200_000]
        total_hits += len(hit_records)
        total_new += len(new_hits)
        total_new_large += len(new_large)
        per_k.append({
            "k": k,
            "category": category_of(k),
            "priority_index": priority_index.get(k),
            "nmax_reached": current_nmax[k],
            "total_hits": len(hit_records),
            "new_hits_count_per_task_definition": len(new_hits),
            "new_gt200k_count": len(new_gt200k),
            "new_large_gt3M_count": len(new_large),
            "new_large_gt3M": [
                {"n": r["n"], "factorization_str": r["factorization_str"]}
                for r in new_large
            ],
            "largest_hit": hits_sorted[-1] if hits_sorted else None,
            "hits": hit_records,
        })

    # ---- Validation presence check --------------------------------------
    validation_check = {}
    hit_sets = {entry["k"]: {r["n"] for r in entry["hits"]} for entry in per_k}
    for k in VALIDATION_K:
        known = KNOWN_HITS.get(k, [])
        found = [n for n in known if n in hit_sets.get(k, set())]
        missing = [n for n in known if n not in hit_sets.get(k, set())]
        reasons = {}
        for n in missing:
            reasons[str(n)] = (
                "not_reached_nmax_exceeded"
                if n > current_nmax[k] else "searched_but_absent"
            )
        validation_check[str(k)] = {
            "known": known,
            "found": found,
            "missing": missing,
            "missing_reasons": reasons,
            "nmax_reached": current_nmax[k],
            "all_known_found": len(missing) == 0,
        }

    ks_with_new_large = sorted(
        e["k"] for e in per_k if e["new_large_gt3M_count"] > 0
    )
    new_large_list = []
    for e in per_k:
        for r in e["hits"]:
            if r["is_new"] and r["n"] > BASELINE_NMAX:
                new_large_list.append({
                    "k": e["k"], "n": r["n"],
                    "factorization_str": r["factorization_str"],
                    "shape": r["shape"],
                })
    new_large_list.sort(key=lambda x: (x["k"], x["n"]))

    verdict = (
        f"[NEW SEEDS FOUND: {new_large_list}]" if new_large_list
        else "[NONE]"
    )

    result = {
        "metadata": {
            "task": "Phase 47 S1 direct seed search for Erdos Problem 479",
            "date_utc": start_iso,
            "method": "pow(2,n,n) == k % n for every n in [2, NMAX], "
                      "no skipping; multiprocessing.Pool over k",
            "hit_test": "pow(2,n,n) == k % n  (Python %; correct for negative k)",
            "budget_seconds": args.budget_seconds,
            "search_wall_seconds": round(search_seconds, 3),
            "end_utc": datetime.now(timezone.utc).isoformat(),
            "cpu_count": cpu,
            "sieve_limit": SIEVE_LIMIT,
            "sieve_prime_count": len(primes),
            "calibration": calibration,
            "stages": stage_records,
            "reverification_mismatches": mismatches,
            "nmax_uniform_targets": "baseline 3000000 for all k, then staged extensions; see per_k.nmax_reached",
        },
        "known_validation": validation_check,
        "summary": {
            "k_values_total": len(all_k),
            "target_k_count": len(EVEN_TARGETS) + len(ODD_TARGETS),
            "validation_k_count": len(VALIDATION_K),
            "total_hits": total_hits,
            "total_new_per_task_definition": total_new,
            "total_new_gt200k": sum(e["new_gt200k_count"] for e in per_k),
            "total_new_large_gt3M": total_new_large,
            "ks_with_new_large_gt3M": ks_with_new_large,
            "verdict": verdict,
            "verdict_criterion": "NEW with n > 3000000 (beyond the 3M baseline); "
                                 "all hits of every size are in per_k.hits / MD appendix",
        },
        "per_k": per_k,
    }

    out_json.write_text(json.dumps(result, indent=1), encoding="utf-8")
    print(f"[write] {out_json} (total hits {total_hits}, "
          f"new-large {total_new_large}, search {search_seconds:.1f}s)", flush=True)

    write_md(out_md, result)
    print(f"[write] {out_md}", flush=True)


# --------------------------------------------------------------------------
# Markdown report
# --------------------------------------------------------------------------
def write_md(path, result):
    md = result["metadata"]
    s = result["summary"]
    cal = md["calibration"]
    lines = []
    lines.append("# Phase 47 — S1 Direct Seed Search Data (Erdős Problem 479)")
    lines.append("")
    lines.append("Direct scan for elements of "
                 "`A(k) = {n ≥ 1 : n ∣ 2^n − k}` via the exact test "
                 "`pow(2, n, n) == k % n` (Python `%`, correct for negative `k`), "
                 "over **every** `n` in `[2, NMAX]` (no skipping except `n < 2`; "
                 "odd `n` included for even `k`, even `n` included for odd `k`) "
                 "with `multiprocessing.Pool` over `k`. This catches all shapes "
                 "(prime powers, semiprimes/`2pq`, 3+ prime factors, odd `n`, …), "
                 "unlike the structured `2pq` prime-hit routes of previous censuses.")
    lines.append("")
    lines.append(f"- Date (UTC start): `{md['date_utc']}`")
    lines.append(f"- Budget: {md['budget_seconds']:.0f}s search; actual search wall: "
                 f"{md['search_wall_seconds']:.1f}s; CPUs: {md['cpu_count']}")
    lines.append(f"- Calibration (first 200,000 `n`, `k={cal['k']}`): "
                 f"{cal['wall_seconds']}s, {cal['rate_per_core_n_per_s']:,}/s/core "
                 f"({cal['hits_in_calibration_range_discarded']} hits in range, discarded — "
                 f"baseline stage rescans from `n=2`). Initial aggregate estimate "
                 f"{cal['initial_aggregate_rate_est_n_per_s']:,}/s "
                 f"(×0.55 derating for larger `n`).")
    lines.append(f"- Factorization: trial division by all {md['sieve_prime_count']:,} "
                 f"primes ≤ {md['sieve_limit']:,}; every hit independently re-verified "
                 f"(`pow(2,n,n) == k % n`); reverification mismatches: "
                 f"{md['reverification_mismatches']}.")
    lines.append(f"- k values: {s['target_k_count']} targets "
                 f"({len(EVEN_TARGETS)} even, {len(ODD_TARGETS)} odd) + "
                 f"{s['validation_k_count']} validation {VALIDATION_K}.")
    lines.append(f"- NEW marking (task definition): hit not in the known list for "
                 f"validation `k` (known map: 36:{KNOWN_HITS[36]}, "
                 f"-3:{KNOWN_HITS[-3]}, 6:{KNOWN_HITS[6]}, 18:{KNOWN_HITS[18]}); "
                 f"every hit for a target `k` is NEW. For validation `k=10` no known "
                 f"list was supplied, so all its hits count as NEW under this rule.")
    lines.append(f"- Size tiers are also reported (`n≤200000`, `200001..3000000`, "
                 f"`n>3000000`) because small hits (e.g. `n=2` for even `k`) are "
                 f"trivial; the headline verdict below uses the large tier `n>3,000,000`.")
    lines.append("")
    lines.append("## Timing / stages")
    lines.append("")
    lines.append("| stage | planned NMAX | status | k tasks | iterations | wall (s) | measured rate (n/s) | hits in stage |")
    lines.append("|---|---|---|---|---|---|---|---|")
    for st in md["stages"]:
        lines.append(
            f"| {st['stage']} | {st['planned_hi']:,} | {st['status']} | "
            f"{st.get('k_count','—')} | {st['iterations']:,} | {st['wall_seconds']} | "
            f"{st.get('measured_aggregate_rate_n_per_s')} | {st['hits_found']} |"
        )
    lines.append("")
    lines.append("## Validation check (known hits must appear)")
    lines.append("")
    lines.append("| k | NMAX reached | known | found | missing | all found |")
    lines.append("|---|---|---|---|---|---|")
    for k_str, vc in result["known_validation"].items():
        lines.append(
            f"| {k_str} | {vc['nmax_reached']:,} | {vc['known']} | {vc['found']} | "
            f"{vc['missing']} {vc['missing_reasons'] if vc['missing'] else ''} | "
            f"{vc['all_known_found']} |"
        )
    lines.append("")
    lines.append("Note: `k=18, n=86555` (coherent-pool seed) presence is checked above. "
                 "`k=6, n=6611474` is only findable if NMAX for k=6 exceeds it.")
    lines.append("")
    lines.append("## Per-k summary")
    lines.append("")
    lines.append("| k | category | prio | NMAX reached | total hits | NEW (task def.) | NEW >200k | NEW >3M | largest hit |")
    lines.append("|---|---|---|---|---|---|---|---|---|")
    for e in result["per_k"]:
        lines.append(
            f"| {e['k']} | {e['category']} | {e['priority_index'] or '—'} | "
            f"{e['nmax_reached']:,} | {e['total_hits']} | "
            f"{e['new_hits_count_per_task_definition']} | {e['new_gt200k_count']} | "
            f"{e['new_large_gt3M_count']} | {e['largest_hit']} |"
        )
    lines.append("")
    lines.append(f"Totals: hits {s['total_hits']}; NEW (task definition) {s['total_new_per_task_definition']}; "
                 f"NEW with n>200,000: {s['total_new_gt200k']}; NEW large (n>3,000,000): {s['total_new_large_gt3M']} "
                 f"across k = {s['ks_with_new_large_gt3M']}.")
    lines.append("")
    lines.append("## NEW large hits (n > 3,000,000) with factorization")
    lines.append("")
    if s["total_new_large_gt3M"] == 0:
        lines.append("None.")
    else:
        lines.append("| k | n | factorization | shape |")
        lines.append("|---|---|---|---|")
        for e in result["per_k"]:
            for r in e["hits"]:
                if r["is_new"] and r["n"] > BASELINE_NMAX:
                    lines.append(f"| {e['k']} | {r['n']} | {r['factorization_str']} | {r['shape']} |")
    lines.append("")
    lines.append("## Verdict")
    lines.append("")
    if s["total_new_large_gt3M"] > 0:
        compact = ", ".join(
            f"(k={e['k']}, n={r['n']}, {r['factorization_str']})"
            for e in result["per_k"] for r in e["hits"]
            if r["is_new"] and r["n"] > BASELINE_NMAX
        )
        lines.append(f"[NEW SEEDS FOUND: {compact}]")
        lines.append("")
        lines.append("Criterion: NEW (task definition) with `n > 3,000,000`. "
                     "NEW hits with `200,000 < n ≤ 3,000,000` and all small hits are "
                     "listed in the appendix below and in the JSON.")
    else:
        lines.append("[NONE]")
        lines.append("")
        lines.append("No NEW hit with `n > 3,000,000` was found within the searched NMAX per k. "
                     "Smaller NEW hits (task definition) are in the appendix/JSON.")
    lines.append("")
    lines.append("## Appendix — all hits by k (n : factorization [NEW] [tier])")
    lines.append("")
    for e in result["per_k"]:
        lines.append(f"### k = {e['k']} ({e['category']}, NMAX={e['nmax_reached']:,}, hits={e['total_hits']})")
        lines.append("")
        if not e["hits"]:
            lines.append("No hits.")
            lines.append("")
            continue
        entries = []
        for r in e["hits"]:
            tag = "NEW " if r["is_new"] else ""
            entries.append(f"{r['n']}={r['factorization_str']} [{tag}{r['tier']}; {r['shape']}]")
        lines.append("; ".join(entries))
        lines.append("")
    lines.append("---")
    lines.append("")
    lines.append("Machine-readable full data (every hit, factorization as `[prime,exp]` "
                 "pairs, shape flags, per-stage timing): `computational/phase47_search.json`. "
                 "Reproduce: `python research/phase47/computational/phase47_search.py "
                 "[--budget-seconds N]`.")
    lines.append("")
    path.write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    main()
