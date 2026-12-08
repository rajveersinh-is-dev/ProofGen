#!/usr/bin/env python3
"""Phase 36 (S2) composite-supply census for Erdos 479.

Standard library only. For even k in {2 (validation only), 10, 36, -30, 6}:
  * admissible primes p <= PMAX (ord_p(k) == ord_p(4), p > 2, p nmid k);
  * d_p = ord_p(4), a_p = discrete log of k base 4 mod p;
  * complete factorization of N_p = 4^p - k where the protocol succeeds
    (trial division by all primes <= TRIAL, then Miller-Rabin probable-prime
    test and bounded Pollard-Brent on the remainder; protocol recorded);
  * over ALL squarefree divisors M > 1 of N_p (odd, coprime to p) on the
    complete subset: class hit M = a_p (mod d_p), CompositeSharp
    (checked as k^(M-1) = 1 mod r for every r | M; equivalent to
    4^(p(M-1)) = 1 given r | 4^p - k, spot-verified against the latter),
    and Korselt/Carmichael (r-1 | M-1 for every r | M);
  * aggregates: prime hits nu_p (Lean nuFour filter), sharp-compound and
    Carmichael-compound in-class counts, S(X) = sum 1/phi(d_p),
    MainMu(X) (mu-model), sum 2^{omega'}/phi(d_p);
  * validation cases recorded in the literature/in-tree notes;
  * cyclotomic gcd pool A_d = #{adm primes r : ord_r(4) = ord_r(k) = d}
    computed for d <= 60 from gcd(Phi_d(4), Phi_d(k)).

This is computational evidence for a heuristic research note only.
It proves nothing about infinitude for any k.

Usage:
  python phase36_comp_probe.py [--pmax 200] [--trial 1000000]
                               [--ks 10,36,-30,6] [--out phase36_comp_probe.json]
"""

import argparse
import json
import math
import random
import sys
import time
from itertools import combinations

RNG = random.Random(20261209)


# ---------------------------------------------------------------- sieve / factor

def sieve(n):
    bs = bytearray(b"\x01") * (n + 1)
    bs[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if bs[i]:
            step = i
            start = i * i
            bs[start:n + 1:step] = b"\x00" * ((n - start) // step + 1)
    return [i for i in range(2, n + 1) if bs[i]]


def factor_small(n, primes):
    """Factor n by trial division with primes; return (dict, remainder)."""
    out = {}
    for q in primes:
        if q * q > n:
            break
        if n % q == 0:
            e = 0
            while n % q == 0:
                n //= q
                e += 1
            out[q] = e
        if n == 1:
            break
    return out, n


def order_mod_prime(base, p, fac_pminus1):
    """Multiplicative order of base mod prime p, given factorization of p-1."""
    base %= p
    if base == 0:
        return None
    phi = p - 1
    ordv = phi
    for q, e in fac_pminus1.items():
        for _ in range(e):
            if pow(base, ordv // q, p) == 1:
                ordv //= q
            else:
                break
    return ordv


def discrete_log_prime(base, target, p, e):
    """a in [0,e) with base^a = target (mod p); assumes exists. Brute (p small)."""
    cur = 1
    t = target % p
    b = base % p
    for a in range(e):
        if cur == t:
            return a
        cur = cur * b % p
    return None


# ---------------------------------------------------------------- Miller-Rabin / Pollard

_MR_BASES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]


def is_probable_prime(n):
    if n < 2:
        return False
    for q in _MR_BASES:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in _MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def pollard_brent(n, max_steps):
    """Return a nontrivial factor of composite n, or None within budget."""
    if n % 2 == 0:
        return 2
    while True:
        y = RNG.randrange(1, n)
        c = RNG.randrange(1, n)
        m = 128
        g = 1
        r = 1
        steps = 0
        x = y
        ys = y
        while g == 1 and steps < max_steps:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
                steps += 1
            k = 0
            q = 1
            while k < r and g == 1 and steps < max_steps:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += m
            r *= 2
        if g == n:
            g = 1
            steps2 = 0
            while g == 1 and steps2 < max_steps:
                ys = (ys * ys + c) % n
                steps2 += 1
                g = math.gcd(abs(x - ys), n)
        if 1 < g < n:
            return g
        if steps >= max_steps:
            return None
        # unlucky parameters: retry with fresh ones (budget permitting by caller loop cap)
        if RNG.random() < 0.5:
            return None


def factor_complete(n, trial_primes, pollard_steps):
    """Return (sorted distinct prime factors list or None, info dict)."""
    fac = {}
    rem = n
    for q in trial_primes:
        if q * q > rem:
            break
        if rem % q == 0:
            e = 0
            while rem % q == 0:
                rem //= q
                e += 1
            fac[q] = e
        if rem == 1:
            break
    info = {"trial_done": True, "remainder_bits": rem.bit_length() if rem > 1 else 0}
    if rem == 1:
        info["complete"] = True
        return sorted(fac), fac, info
    stack = [rem]
    tries = 0
    while stack:
        cur = stack.pop()
        if cur == 1:
            continue
        if is_probable_prime(cur):
            fac[cur] = fac.get(cur, 0) + 1
            continue
        d = pollard_brent(cur, pollard_steps) if tries < 3 else None
        tries += 1
        if d is None or d <= 1 or d >= cur:
            info["complete"] = False
            info["failed_remainder_bits"] = cur.bit_length()
            return None, fac, info
        stack.append(d)
        stack.append(cur // d)
    info["complete"] = True
    return sorted(fac), fac, info


# ---------------------------------------------------------------- cyclotomic values

def mobius_upto(n):
    mu = [0] * (n + 1)
    if n >= 1:
        mu[1] = 1
    primes = sieve(n)
    for i in range(2, n + 1):
        x = i
        val = 1
        for q in primes:
            if q * q > x:
                break
            if x % q == 0:
                x //= q
                val = -val
                if x % q == 0:
                    val = 0
                    break
        if val != 0 and x > 1:
            val = -val
        mu[i] = val
    return mu


def cyclotomic_value(d, m, mu):
    """Phi_d(m) for integer m (exact integer arithmetic)."""
    num = 1
    den = 1
    for e in range(1, d + 1):
        if d % e == 0:
            t = mu[d // e]
            if t == 1:
                num *= (m ** e - 1)
            elif t == -1:
                den *= (m ** e - 1)
    assert den != 0 and num % den == 0
    return num // den


# ---------------------------------------------------------------- main census

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pmax", type=int, default=200)
    ap.add_argument("--trial", type=int, default=1000000)
    ap.add_argument("--ks", default="10,36,-30,6")
    ap.add_argument("--pollard-steps", type=int, default=60000)
    ap.add_argument("--dmax", type=int, default=60)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    t0 = time.time()

    ks = [int(x) for x in args.ks.split(",") if x.strip()]
    trial_primes = sieve(args.trial)
    small_primes = sieve(max(args.pmax, args.trial))
    mu = mobius_upto(args.dmax)

    results = {"params": vars(args), "ks": {}, "validations": {}, "cyclotomic_pool": {}}

    # ---- validation cases -------------------------------------------------
    def sharp_check(k, p, M, facM):
        return all(pow(k % r, M - 1, r) == 1 for r in facM)

    def sharp_check_direct(p, M, facM):
        return all(pow(4, p * (M - 1), r) == 1 for r in facM)

    # k=2, p=23, M=4681=31*151 (Phase 10/11 composite-only sharp example)
    for (kk, pp, MM, facMM) in [(2, 23, 4681, [31, 151]),
                               (10, 13, 641 * 17449, [641, 17449])]:
        Np = 4 ** pp - kk
        facp, remp = factor_small(pp - 1, small_primes)
        dp = order_mod_prime(4, pp, facp)
        aval = discrete_log_prime(4, kk, pp, dp)
        results["validations"][f"k{kk}_p{pp}"] = {
            "M": MM,
            "M_divides_4p_minus_k": (Np % MM == 0),
            "in_class_mod_dp": (MM % dp == aval) if aval is not None else None,
            "d_p": dp, "a_p": aval,
            "sharp_via_k_pow": sharp_check(kk, pp, MM, facMM),
            "sharp_direct_pow4": sharp_check_direct(pp, MM, facMM),
            "korselt": all((MM - 1) % (r - 1) == 0 for r in facMM),
        }

    for k in ks:
        print(f"=== k = {k} ===", flush=True)
        adm = []
        for p in small_primes:
            if p > args.pmax:
                break
            if p <= 2 or k % p == 0:
                continue
            facpm1, _ = factor_small(p - 1, small_primes)
            dp = order_mod_prime(4, p, facpm1)
            ford = order_mod_prime(k, p, facpm1)
            if dp != ford:
                continue
            aval = discrete_log_prime(4, k, p, dp)
            adm.append({"p": p, "d": dp, "a": aval, "phi_d": None})
        # phi(d) via factorization of d
        for rec in adm:
            d = rec["d"]
            fd, _ = factor_small(d, small_primes)
            ph = d
            for q in fd:
                ph = ph // q * (q - 1)
            rec["phi_d"] = ph

        per_p = []
        n_complete = 0
        for rec in adm:
            p, d, aval, phid = rec["p"], rec["d"], rec["a"], rec["phi_d"]
            N = 4 ** p - k
            fac_distinct, fac_dict, finfo = factor_complete(abs(N), trial_primes,
                                                            args.pollard_steps)
            row = {"p": p, "d": d, "a": aval, "phi_d": phid,
                   "complete": finfo.get("complete", False),
                   "remainder_bits": finfo["remainder_bits"]}
            if fac_distinct is None:
                row["trial_distinct"] = sorted(fac_dict)
                per_p.append(row)
                continue
            n_complete += 1
            odd_primes = [q for q in fac_distinct if q % 2 == 1]
            row["odd_prime_divisors"] = odd_primes
            row["omega_odd"] = len(odd_primes)
            big = [q for q in odd_primes if q > p and d % q != 0] if d else []
            # Lean bigPrimeDivsFour: q > p and not(q | d_p); q prime dividing d_p iff q <= d_p and d_p % q == 0
            big = [q for q in odd_primes if q > p and not (q <= d and d % q == 0)]
            row["omega_big"] = len(big)
            row["nu_p"] = sum(1 for q in big if q % d == aval)
            row["main_p"] = len(big) / phid if phid else None
            coprime_d = [q for q in odd_primes if not (q <= d and d % q == 0)]
            row["omega_odd_coprime_d"] = len(coprime_d)
            row["main_sqf_p"] = (2 ** len(coprime_d)) / phid if phid else None

            counts = dict(sqf_inclass=0, sqf_comp_inclass=0,
                          sharp_inclass=0, sharpcomp_inclass=0,
                          carm_inclass=0, carmcomp_inclass=0,
                          sharpcomp_noCarm_inclass=0,
                          sharpcomp_no_class=0, carmcomp_no_class=0,
                          sharp_any_no_class=0, carm_any_no_class=0)
            examples_sharpcomp = []
            examples_carmcomp = []
            truncated = len(odd_primes) > 22
            sizes = range(1, min(5, len(odd_primes)) + 1) if truncated else \
                range(1, len(odd_primes) + 1)
            equiv_checks = 0
            equiv_ok = True
            for s in sizes:
                for S in combinations(odd_primes, s):
                    if math.gcd(S[0], p) == p and s == 1 and S[0] == p:
                        continue
                    M = 1
                    for r in S:
                        M *= r
                    if M % p == 0:
                        continue  # require coprime to p (Phase 10/11 hypothesis)
                    inclass = (M % d == aval)
                    sharp = True
                    for r in S:
                        if pow(k % r, M - 1, r) != 1:
                            sharp = False
                            break
                    if equiv_checks < 200:
                        direct = sharp_check_direct(p, M, list(S))
                        equiv_checks += 1
                        if direct != sharp:
                            equiv_ok = False
                    carm = all((M - 1) % (r - 1) == 0 for r in S)
                    if not truncated:
                        if inclass:
                            counts["sqf_inclass"] += 1
                            if s >= 2:
                                counts["sqf_comp_inclass"] += 1
                        if sharp:
                            counts["sharp_any_no_class"] += 1
                            if s >= 2:
                                counts["sharpcomp_no_class"] += 1
                        if carm:
                            counts["carm_any_no_class"] += 1
                            if s >= 2:
                                counts["carmcomp_no_class"] += 1
                    if inclass:
                        if sharp:
                            counts["sharp_inclass"] += 1
                            if s >= 2:
                                counts["sharpcomp_inclass"] += 1
                                if len(examples_sharpcomp) < 5:
                                    examples_sharpcomp.append(
                                        {"M": M, "factors": list(S), "korselt": carm})
                                if not carm:
                                    counts["sharpcomp_noCarm_inclass"] += 1
                        if carm:
                            counts["carm_inclass"] += 1
                            if s >= 2:
                                counts["carmcomp_inclass"] += 1
                                if len(examples_carmcomp) < 5:
                                    examples_carmcomp.append(
                                        {"M": M, "factors": list(S)})
            row["counts"] = counts
            row["truncated_subsets_gt5"] = truncated
            row["sharp_equiv_spotchecks"] = equiv_checks
            row["sharp_equiv_ok"] = equiv_ok
            row["examples_sharpcomp_inclass"] = examples_sharpcomp
            row["examples_carmcomp_inclass"] = examples_carmcomp
            per_p.append(row)
            print(f"  p={p:4d} d={d:4d} a={aval:4d} omega_odd={len(odd_primes):2d} "
                  f"nu={row['nu_p']} sharpcomp_in={counts['sharpcomp_inclass']} "
                  f"carmcomp_in={counts['carmcomp_inclass']} sqfcomp_in={counts['sqf_comp_inclass']}",
                  flush=True)

        # aggregates over complete p <= X checkpoints
        checkpoints = sorted({50, 100, 150, 200, args.pmax} & set(
            [r["p"] for r in per_p] + [50, 100, 150, 200, args.pmax]))
        checkpoints = [X for X in [50, 100, 150, 200, args.pmax] if X <= args.pmax]
        agg = {}
        for X in checkpoints:
            comp = [r for r in per_p if r["p"] <= X and r.get("complete") and "counts" in r]
            alladm = [r for r in adm if r["p"] <= X]
            agg[str(X)] = {
                "n_adm": len(alladm),
                "n_complete": len(comp),
                "S_X": sum(1.0 / r["phi_d"] for r in alladm),
                "MainMu_X": sum(max(math.log(r["p"] * math.log(4)) - math.log(math.log(r["p"])), 0.0) / r["phi_d"]
                                for r in alladm if r["p"] > 3),
                "sum_nu_p": sum(r["nu_p"] for r in comp),
                "sum_main_p": sum(r["main_p"] for r in comp),
                "sum_sqf_comp_inclass": sum(r["counts"]["sqf_comp_inclass"] for r in comp),
                "sum_sharpcomp_inclass": sum(r["counts"]["sharpcomp_inclass"] for r in comp),
                "sum_carmcomp_inclass": sum(r["counts"]["carmcomp_inclass"] for r in comp),
                "sum_sharpcomp_noCarm_inclass": sum(r["counts"]["sharpcomp_noCarm_inclass"] for r in comp),
                "sum_sharpcomp_no_class": sum(r["counts"]["sharpcomp_no_class"] for r in comp),
                "sum_carmcomp_no_class": sum(r["counts"]["carmcomp_no_class"] for r in comp),
                "sum_main_sqf_p": sum(r["main_sqf_p"] for r in comp),
                "sum_sqf_inclass_notrunc": sum(r["counts"]["sqf_inclass"] for r in comp if not r["truncated_subsets_gt5"]),
                "n_sharpcomp_pos": sum(1 for r in comp if r["counts"]["sharpcomp_inclass"] > 0),
                "n_carmcomp_pos": sum(1 for r in comp if r["counts"]["carmcomp_inclass"] > 0),
                "n_nu_pos": sum(1 for r in comp if r["nu_p"] > 0),
            }
        results["ks"][str(k)] = {"adm": adm, "per_p": per_p, "agg": agg,
                                 "n_adm": len(adm), "n_complete": n_complete}

        # ---- cyclotomic gcd pool A_d --------------------------------------
        pool = {}
        total_A = 0
        for d in range(1, args.dmax + 1):
            g = math.gcd(cyclotomic_value(d, 4, mu), cyclotomic_value(d, k, mu))
            g = abs(g)
            if g <= 1:
                pool[d] = 0
                continue
            facg, remg = factor_small(g, trial_primes)
            cnt = 0
            cand = list(facg)
            if remg > 1:
                if is_probable_prime(remg):
                    cand.append(remg)
                else:
                    dd = pollard_brent(remg, args.pollard_steps)
                    if dd and 1 < dd < remg:
                        cand += [dd, remg // dd]
            for r in cand:
                if r <= 2 or k % r == 0:
                    continue
                if not is_probable_prime(r):
                    continue
                facrm1, _ = factor_small(r - 1, small_primes)
                if order_mod_prime(4, r, facrm1) == d and order_mod_prime(k, r, facrm1) == d:
                    cnt += 1
            pool[d] = cnt
            total_A += cnt
        results["cyclotomic_pool"][str(k)] = {"A_d": pool, "sum_A_d_le_dmax": total_A}

    results["runtime_seconds"] = time.time() - t0
    out = args.out or "phase36_comp_probe.json"
    with open(out, "w") as fh:
        json.dump(results, fh, default=str)
    print(f"wrote {out} in {results['runtime_seconds']:.1f}s")
    for k, dat in results["ks"].items():
        print(f"k={k} adm={dat['n_adm']} complete={dat['n_complete']}")
        for X, a in dat["agg"].items():
            print(f"  X={X}: S={a['S_X']:.4f} MainMu={a['MainMu_X']:.4f} "
                  f"sum_nu={a['sum_nu_p']} (main {a['sum_main_p']:.3f}) "
                  f"sharpcomp_in={a['sum_sharpcomp_inclass']} "
                  f"carmcomp_in={a['sum_carmcomp_inclass']} "
                  f"sqfcomp_in*={a['sum_sqf_comp_inclass']}")
    print("validations:", json.dumps(results["validations"], indent=1, default=str)[:2000])
    for k, dat in results["cyclotomic_pool"].items():
        print(f"pool k={k}: sum_A={dat['sum_A_d_le_dmax']} max={max(dat['A_d'].values())}")


if __name__ == "__main__":
    main()
