#!/usr/bin/env python3
"""Phase 229 PPow census (evidence only, not a proof).

Question: for k in [-90, 90] and primes p <= 5000, does P+(4^p - k) > p,
where P+ is the greatest prime factor?

Two p-sets are tested for every k:
  * exact admissible (Lean `admissibleFourPrimes`, Phase9PrimePairConstruction.lean:40-41):
    p prime, 2 < p, p does not divide k, and
    orderOf(k : ZMod p) = orderOf(4 : ZMod p);
  * approximate (task wording): p odd prime, p does not divide k.

Method (exact decision, no full factorisation of ~3000-digit numbers):
  Let N = |4^p - k|.  Strip every prime factor q <= p (in blocks, via gcd
  with block primorials, then individual q-adic stripping for hit blocks).
  P+(N) > p  iff  the remainder after stripping is > 1: any prime factor
  of a remainder > 1 is > p, and conversely if P+(N) <= p then stripping
  leaves 1.  For failures the stripping is the complete factorisation
  (all factors <= p), so P+ is reported exactly there.  Special cases
  N = 0 (only k=64, p=3 in range) and N = 1 give P+ = 0 <= p (failure);
  PPowHyp219 is eventual (exists B), so small-p failures do not refute it.

Validation: multiplicative-order routine checked against brute force for
small p; strip decision + P+ checked against sympy.factorint on all exact
pairs with p <= 31 and all approximate pairs with p <= 19 (if sympy present).

Run:  python research/phase229/computational/census_ppow.py
Outputs: census_ppow.json, CENSUS.md in the same directory.
"""
import argparse
import json
import math
import os
import sys
from collections import Counter

BLOCK = 48


def sieve(nmax):
    spf = list(range(nmax + 1))
    for i in range(2, int(nmax ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, nmax + 1, i):
                if spf[j] == j:
                    spf[j] = i
    primes = [i for i in range(2, nmax + 1) if spf[i] == i]
    return primes, spf


def distinct_prime_factors(m, spf):
    out = []
    while m > 1:
        q = spf[m]
        out.append(q)
        while m % q == 0:
            m //= q
    return out


def order_mod(a, p, fac_pminus1):
    """Multiplicative order of a mod prime p (a not divisible by p)."""
    a %= p
    if a == 0:
        return 0  # Lean `orderOf (0 : ZMod p) = 0` junk value; excluded by p ∤ k
    ord_ = p - 1
    for q in fac_pminus1:
        while ord_ % q == 0 and pow(a, ord_ // q, p) == 1:
            ord_ //= q
    return ord_


def brute_order(a, p):
    a %= p
    if a == 0:
        return 0
    x, d = a, 1
    while x != 1:
        x = x * a % p
        d += 1
        if d > p:
            raise AssertionError("brute order runaway")
    return d


class Census:
    def __init__(self, pmax):
        self.pmax = pmax
        self.primes, self.spf = sieve(pmax)
        self.pidx = {q: i for i, q in enumerate(self.primes)}
        self.block_prods = [
            math.prod(self.primes[i:i + BLOCK])
            for i in range(0, len(self.primes), BLOCK)
        ]
        self.fac_pm1 = {p: distinct_prime_factors(p - 1, self.spf)
                        for p in self.primes if p > 2}
        self.odd_primes = [p for p in self.primes if p > 2]
        self.ord4 = {p: order_mod(4, p, self.fac_pm1[p]) for p in self.odd_primes}
        self.pow4 = {p: 4 ** p for p in self.odd_primes}

    def strip(self, n_abs, p):
        """Return (passed, remainder, factors) after stripping primes <= p."""
        if n_abs == 0:
            return False, 0, {}
        rem = n_abs
        factors = {}
        last = self.pidx[p] + 1  # primes[:last] are <= p
        for bs in range(0, last, BLOCK):
            block = self.primes[bs:min(bs + BLOCK, last)]
            if bs + BLOCK <= last:
                prod = self.block_prods[bs // BLOCK]
            else:
                prod = math.prod(block)
            if math.gcd(rem, prod) == 1:
                continue
            for q in block:
                if rem % q == 0:
                    e = 0
                    while rem % q == 0:
                        rem //= q
                        e += 1
                    factors[q] = e
                if rem == 1:
                    break
            if rem == 1:
                break
        return rem > 1, rem, factors

    def exact_admissible(self, k):
        if k == 0:
            return []
        out = []
        for p in self.odd_primes:
            if k % p == 0:
                continue
            if order_mod(k, p, self.fac_pm1[p]) == self.ord4[p]:
                out.append(p)
        return out

    def approx_admissible(self, k):
        if k == 0:
            return []
        return [p for p in self.odd_primes if k % p != 0]

    def run_set(self, k, plist):
        fails = []  # (p, Pplus, is_zero)
        for p in plist:
            n = self.pow4[p] - k
            passed, _rem, factors = self.strip(abs(n), p)
            if not passed:
                pplus = 0 if n == 0 or abs(n) == 1 else max(factors)
                fails.append((p, pplus, n == 0))
        return {
            "tested": len(plist),
            "n_fail": len(fails),
            "all_pass": len(fails) == 0,
            "first_fail_p": fails[0][0] if fails else None,
            "first_fail_Pplus": fails[0][1] if fails else None,
            "fail_ps": [f[0] for f in fails],
            "zero_ps": [f[0] for f in fails if f[2]],
            "max_fail_p": fails[-1][0] if fails else None,
            "fails_over_50": sum(1 for f in fails if f[0] > 50),
        }


def known_family(k):
    if k == 0:
        return "0 (vacuous: no admissible p)"
    a = abs(k)
    if a & (a - 1) == 0:
        return "±2^i (Phase219 unconditional)"
    return ""


def validate(cen, kmax_abs=90):
    """Brute-order self-test + sympy cross-check. Returns stats dict."""
    stats = {"brute_order_checks": 0, "sympy_checks": 0, "sympy_mismatches": []}
    for p in cen.odd_primes:
        if p > 200:
            break
        for a in (2, 4, 5, 7, 11, 90, -3, -90):
            if a % p == 0:
                continue
            assert order_mod(a, p, cen.fac_pm1[p]) == brute_order(a, p), (a, p)
            stats["brute_order_checks"] += 1
    try:
        from sympy import factorint
    except Exception as exc:  # pragma: no cover
        stats["sympy_unavailable"] = str(exc)
        return stats
    for k in range(-kmax_abs, kmax_abs + 1):
        exact_small = [p for p in cen.exact_admissible(k) if p <= 31]
        approx_small = [p for p in cen.approx_admissible(k) if p <= 19]
        for tag, plist in (("exact", exact_small), ("approx", approx_small)):
            for p in plist:
                n = cen.pow4[p] - k
                if n == 0:
                    continue
                fac = factorint(abs(n))
                pplus = max(fac) if fac else 0
                passed, _r, _f = cen.strip(abs(n), p)
                stats["sympy_checks"] += 1
                if passed != (pplus > p):
                    stats["sympy_mismatches"].append([k, p, tag, pplus])
    return stats


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pmax", type=int, default=5000)
    ap.add_argument("--kmin", type=int, default=-90)
    ap.add_argument("--kmax", type=int, default=90)
    ap.add_argument("--skip-validation", action="store_true")
    args = ap.parse_args()

    cen = Census(args.pmax)
    validation = None if args.skip_validation else validate(cen)
    if validation and validation["sympy_mismatches"]:
        print("SYMPY MISMATCHES:", validation["sympy_mismatches"][:10])
        return 1

    per_k = []
    for k in range(args.kmin, args.kmax + 1):
        exact = cen.exact_admissible(k)
        approx = cen.approx_admissible(k)
        per_k.append({
            "k": k,
            "known_family": known_family(k),
            "exact": cen.run_set(k, exact),
            "approx": cen.run_set(k, approx),
        })
        print(f"k={k:4d} exact_tested={len(exact):4d} "
              f"exact_fails={per_k[-1]['exact']['n_fail']:3d} "
              f"first={per_k[-1]['exact']['first_fail_p']} "
              f"approx_fails={per_k[-1]['approx']['n_fail']:3d} "
              f"first={per_k[-1]['approx']['first_fail_p']}", flush=True)

    def agg(key):
        fails_ps = [f for r in per_k for f in r[key]["fail_ps"]]
        return {
            "n_k_all_pass": sum(1 for r in per_k if r[key]["all_pass"]),
            "n_k_with_fail": sum(1 for r in per_k if not r[key]["all_pass"]),
            "n_fail_total": len(fails_ps),
            "max_fail_p": max(fails_ps) if fails_ps else None,
            "n_fail_p_gt_50": sum(1 for p in fails_ps if p > 50),
            "n_fail_p_gt_100": sum(1 for p in fails_ps if p > 100),
            "fail_p_histogram_small": dict(sorted(Counter(
                p for p in fails_ps if p <= 100).items())),
        }

    summary = {
        "pmax": args.pmax, "k_range": [args.kmin, args.kmax],
        "validation": validation,
        "exact": agg("exact"), "approx": agg("approx"),
        "exact_all_pass_ks": [r["k"] for r in per_k if r["exact"]["all_pass"]],
        "approx_all_pass_ks": [r["k"] for r in per_k if r["approx"]["all_pass"]],
        "exact_fail_ks": [[r["k"], r["exact"]["first_fail_p"],
                           r["exact"]["first_fail_Pplus"], r["exact"]["n_fail"]]
                          for r in per_k if not r["exact"]["all_pass"]],
        "approx_fail_ks": [[r["k"], r["approx"]["first_fail_p"],
                            r["approx"]["first_fail_Pplus"], r["approx"]["n_fail"]]
                           for r in per_k if not r["approx"]["all_pass"]],
    }

    here = os.path.dirname(os.path.abspath(__file__))
    with open(os.path.join(here, "census_ppow.json"), "w") as fh:
        json.dump({"summary": summary, "per_k": per_k}, fh, indent=1)

    lines = []
    lines.append("# Phase 229 — PPow census: is P+(4^p − k) > p for p ≤ 5000?")
    lines.append("")
    lines.append("Evidence only (computational census, not a proof). "
                 "`PPowHyp219 k` (Phase219AbcReplace.lean:122-124) is the "
                 "*eventual* statement `∃ B, ∀ admissible p ≥ B, ∃ prime "
                 "q > p with q ∣ 4^p − k`; a failure at small p does not "
                 "refute it (cf. k=32 below vs the proved `±2^i` family).")
    lines.append("")
    lines.append(f"- Bounds: k ∈ [{args.kmin}, {args.kmax}], odd primes p ≤ {args.pmax}.")
    lines.append("- Exact set: Lean `admissibleFourPrimes k` "
                 "(Phase9PrimePairConstruction.lean:40-41: prime, >2, p∤k, "
                 "`orderOf (k : ZMod p) = orderOf (4 : ZMod p)`).")
    lines.append("- Approximate set: odd primes p ∤ k (task wording).")
    lines.append("- Decision: strip all prime factors ≤ p from |4^p−k| "
                 "(block gcd + q-adic stripping); P+ > p iff remainder > 1. "
                 "No full factorisation of ~3000-digit numbers is needed; "
                 "for failures stripping is the complete factorisation, "
                 "so the reported P+ is exact. N=0 (k=64,p=3) and N=1 are "
                 "recorded as failures with P+ = 0.")
    if validation:
        lines.append(f"- Validation: brute-order checks "
                     f"{validation['brute_order_checks']}; sympy.factorint "
                     f"cross-checks {validation.get('sympy_checks', 0)} "
                     f"(exact p≤31 + approx p≤19), mismatches "
                     f"{len(validation['sympy_mismatches'])}.")
    lines.append("")
    lines.append("## Headline")
    lines.append("")
    for tag, label in (("exact", "Exact admissible"), ("approx", "Approximate (p∤k)")):
        a = summary[tag]
        lines.append(f"- {label}: {a['n_k_all_pass']}/181 k values pass at every "
                     f"tested p; {a['n_k_with_fail']} k values have a failure; "
                     f"total failures {a['n_fail_total']}; largest failing p "
                     f"{a['max_fail_p']}; failures with p>50: "
                     f"{a['n_fail_p_gt_50']}; with p>100: {a['n_fail_p_gt_100']}.")
    lines.append(f"- Exact all-pass k: {summary['exact_all_pass_ks']}")
    lines.append(f"- Exact failing k [k, first_fail_p, P+(there), #fails]: "
                 f"{summary['exact_fail_ks']}")
    lines.append(f"- Approx failing k [k, first_fail_p, P+(there), #fails]: "
                 f"{summary['approx_fail_ks']}")
    lines.append("")
    lines.append("## Per-k table")
    lines.append("")
    lines.append("| k | known family | exact #p | exact first fail p (P+) | exact #fails | "
                 "approx #p | approx first fail p (P+) | approx #fails |")
    lines.append("|---|---|---|---|---|---|---|---|")
    for r in per_k:
        e, a = r["exact"], r["approx"]
        ef = ("—" if e["first_fail_p"] is None
              else f"{e['first_fail_p']} ({e['first_fail_Pplus']})")
        af = ("—" if a["first_fail_p"] is None
              else f"{a['first_fail_p']} ({a['first_fail_Pplus']})")
        lines.append(f"| {r['k']} | {r['known_family']} | {e['tested']} | {ef} | "
                     f"{e['n_fail']} | {a['tested']} | {af} | {a['n_fail']} |")
    lines.append("")
    lines.append("## Reading")
    lines.append("")
    lines.append("- Every failure in both sets has p ∈ {3, 5, 7} (exact: "
                 "22 at p=3, 3 at p=5, 1 at p=7; approx: 29/4/1). The "
                 "sole p=7 failure is k=−80: |4^7+80| = 16464 = 2^4·3·7^3. "
                 "All other failures are immediate from small values: at "
                 "p=3, |64−k| happens to be {2,3}-smooth (e.g. k=10: "
                 "54=2·3^3; k=61: 3; k=64: 0; k=65 approx-only: 1); at "
                 "p=5, k=−56 (1080), 24 (1000), 64 (960), 52 approx-only "
                 "(972). For p ≥ 11 there is not one failure in either "
                 "set up to 5000. This is the expected smooth-number "
                 "pattern: at tiny p, |4^p−k| is small and can be "
                 "p-smooth; for larger p a failure would mean an integer "
                 "of size ≈4^p (smoothness ratio u = log|N|/log p grows "
                 "from ≈18 at p=50 to ≈800 at p=5000) is p-smooth — "
                 "heuristically negligible, and none occurs up to 5000.")
    lines.append("- Exact vs approximate differ only through the order "
                 "condition at small p: e.g. k=32 fails approx at p=3 "
                 "(32=2^5) but p=3 is not exact-admissible for k=32 "
                 "(ord_3(32)=2 ≠ ord_3(4)=1), and k=−64, 56, 62, 65, 68, "
                 "80 are approx-only p=3 failures. The Lean statement "
                 "quantifies over the exact set, so the exact column is "
                 "the relevant one; the approx column is a robustness "
                 "check and gives the same conclusion (no failure p>7).")
    lines.append("- Hence the census is consistent with PPowHyp219 holding "
                 "for every tested k, but it proves it for none of them "
                 "(beyond the already-known families): 157/181 exact "
                 "all-pass to 5000 is what smooth-number heuristics "
                 "predicts for *all* fixed k, and the eventual statement "
                 "for general k is the Shorey–Tijdeman-type "
                 "greatest-prime-factor problem for 4^p−k, which is not "
                 "in Mathlib/repo. The only unconditional families remain "
                 "k=0 (vacuous) and k=±2^i.")
    lines.append("")
    lines.append("### How the proved ±2^i family works (Phase219)")
    lines.append("")
    lines.append("- Positive case (`PPowHyp219_two_pow`, "
                 "Phase219AbcReplace.lean:415-443): write "
                 "4^p−2^i = 2^i(2^{2p−i}−1) and put m=2p−i. For "
                 "p ≥ i+4, m ≥ i+8 ≥ 8, so m ≥ 3 and m ≠ 6 (the sole "
                 "base-2 Bang exception). Base-2 Bang "
                 "(`exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one`, "
                 "Phase144Base2Bang.lean:689-696) gives a prime "
                 "q ∣ 2^m−1 with m ∣ q−1, hence q ≥ m+1 = 2p−i+1 > p, "
                 "and q ∣ 4^p−2^i. Admissibility is not used.")
    lines.append("- Negative case (`PPowHyp219_neg_two_pow`, "
                 "Phase219AbcReplace.lean:451-492): "
                 "4^p+2^i = 2^i(2^m+1) with the same m. Base-2 Bang at "
                 "exponent 2m gives q with ord_q(2)=2m, so 2m ∣ q−1, "
                 "q ≥ 2m+1 > p, and (2:ZMod q)^m = −1 (its square is 1; "
                 "it is not 1, else 2m ∣ m), so q ∣ 2^m+1 ∣ 4^p+2^i.")
    lines.append("- Why not base 4 directly: for k=4^a, "
                 "4^p−4^a = 4^a(4^{p−a}−1), and a base-4 primitive "
                 "prime divisor q of 4^{p−a}−1 only satisfies "
                 "(p−a) ∣ q−1, i.e. q ≥ p−a+1 ≤ p — too weak by a. "
                 "Passing to base 2 doubles the exponent "
                 "(2p−2a = 2(p−a) for k=4^a) and repairs the bound: "
                 "q ≥ 2(p−a)+1 > p eventually. This is exactly why "
                 "the ±2^i statement (i arbitrary) is the natural "
                 "closure of the ±4^a cases.")
    lines.append("")
    lines.append("### Why no further Bang-only family is expected (heuristic limitation)")
    lines.append("")
    lines.append("- The Bang inputs available in Phases 139–144 all have "
                 "the shape: a primitive prime divisor q of b^N−1 "
                 "(b ≥ 3 in Phase143GeneralBang.lean:656-686; b=2 in "
                 "Phase144Base2Bang.lean:678-696 with the n=6 exception; "
                 "b=4 in Phase139AbcBypass.lean:587-593), with "
                 "N ∣ q−1 hence q ≥ N+1. A proof of PPowHyp219 of this "
                 "shape needs an identity forcing such a q into "
                 "4^p−k for every large admissible p, with N+1 > p, "
                 "i.e. N linear in p with positive slope.")
    lines.append("- For an identity 4^p−k = F·(b^N∓1) with F constant "
                 "and N = αp−i, comparing exponentials in p forces "
                 "b^α = 4, i.e. (b,α) ∈ {(2,2), (4,1)}, and then "
                 "k = ±F with F a power of b — i.e. k = ±2^i (the "
                 "(4,1) case is the subfamily ±4^a, repaired by (2,2) "
                 "as above). With an extra p-dependent factor the same "
                 "comparison forces the p-dependent factor to be "
                 "constant. In discrete-log terms: for b=2, "
                 "q ∣ 2^N−1 puts 4^p ≡ k (mod q) inside ⟨2⟩; for "
                 "large q this cannot be guaranteed for fixed k "
                 "unless k is itself a power of 2.")
    lines.append("- This heuristic rules out only proofs of that exact "
                 "Bang-factorisation shape. It does not rule out "
                 "deeper arguments (primitive divisors of Lucas/"
                 "Lehmer sequences, e.g. for square k via "
                 "(2^p−t)(2^p+t), or Shorey–Tijdeman-type greatest-"
                 "prime-factor theorems), but no such input exists in "
                 "Phases 139–144 or Mathlib, and the census gives no "
                 "structural clue pointing to one: perfect-power k, "
                 "square k, and ±2^i members behave in the census "
                 "exactly like every other k (pass for all p ≥ 11).")
    lines.append("- Conclusion (tier B): census table only; no new "
                 "unconditional family is claimed and no Lean file is "
                 "added. The census refutes nothing (all failures are "
                 "at p ≤ 7, below any eventual bound B) and suggests "
                 "no exceptional k.")
    with open(os.path.join(here, "CENSUS.md"), "w") as fh:
        fh.write("\n".join(lines) + "\n")

    print(json.dumps(summary, indent=1)[:4000])
    return 0


if __name__ == "__main__":
    sys.exit(main())
