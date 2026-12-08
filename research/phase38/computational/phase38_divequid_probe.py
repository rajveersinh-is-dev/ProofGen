#!/usr/bin/env python3
"""Phase 38 (S2) divisor-equidistribution probe for Erdos 479.

Standard library only.  Adapted factorisation protocol from
research/phase36/computational/phase36_comp_probe.py (trial division,
12-base Miller-Rabin, bounded Pollard-Brent; `complete` subset only).

Computes, over admissible p (base-4 route) on the complete-factorisation
subset:
  * Q'_p = {prime q | 4^p - k : q nmid d_p}, omega'_p = |Q'_p|,
    divMain m_p = 2^{omega'_p} / phi(d_p);
  * nu^{all}_p = #{squarefree M | 4^p-k (M=1 and even M included) :
    M == a_p (mod d_p)} by brute subset enumeration over Q'_p
    (subsets containing a prime q | d_p can never hit the unit class a_p);
  * N_=(p) = #{(M,M') in D'^2 : M == M' (mod d_p)}  (Parseval input),
    RMS_a^2 = N_=/phi - 2^{2 omega'}/phi^2, ratio RMS_a^2 / m_p;
  * H_p = <q mod d_p : q in Q'_p> <= (Z/d_p)^x, its index, a_p in H_p?;
  * sharp decomposition of in-class hits: M=1, odd prime (incl. big q>p),
    odd composite sharp (ord-Korselt pow(k,M-1,r)==1 for all r|M,
    equivalent to CompositeSharp for squarefree M | 4^p-k by the
    Phase 36/37 lemma), even M (never sharp in the Phase-10 sense);
  * aggregates sum m_p, sum nu^{all}, signed sum E_p, sum |E_p|, sum E_p^2.

Plus a synthetic character-formula check for prime moduli d (cyclic unit
group, characters via a primitive root): brute subset count vs
(1/phi) sum_chi chi(a^{-1}) prod_q (1+chi(q)), and Parseval
sum_chi |P_chi|^2 = phi * N_=.

This is computational evidence for a heuristic research note only.
It proves nothing about infinitude for any k.

Usage:
  python phase38_divequid_probe.py [--pmax 500] [--trial 1000000]
      [--ks 10,36,6,18] [--pollard-steps 60000] [--out FILE]
"""

import argparse
import cmath
import json
import math
import random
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
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out, n


def order_mod_prime(base, p, fac_pminus1):
    base %= p
    if base == 0:
        return None
    ordv = p - 1
    for q, e in fac_pminus1.items():
        for _ in range(e):
            if pow(base, ordv // q, p) == 1:
                ordv //= q
            else:
                break
    return ordv


def totient_of(n, primes):
    if n <= 1:
        return 1 if n == 1 else 0
    fac, _ = factor_small(n, primes)
    ph = n
    for q in fac:
        ph = ph // q * (q - 1)
    return ph


def discrete_log_prime(base, target, p, e):
    cur = 1
    t = target % p
    b = base % p
    for a in range(e):
        if cur == t:
            return a
        cur = cur * b % p
    return None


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
        if RNG.random() < 0.5:
            return None


def factor_complete(n, trial_primes, pollard_steps):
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
    info = {"remainder_bits": rem.bit_length() if rem > 1 else 0}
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


# ---------------------------------------------------------------- synthetic checks

def primitive_root_prime(d):
    fac, _ = factor_small(d - 1, sieve(d))
    for g in range(2, d):
        if all(pow(g, (d - 1) // q, d) != 1 for q in fac):
            return g
    raise ValueError(d)


def synthetic_checks():
    """Prime-modulus character formula + Parseval, brute vs character sums."""
    out = []
    for d in [5, 7, 11, 13, 17, 19, 23, 29]:
        g = primitive_root_prime(d)
        ind = {}
        cur = 1
        for t in range(d - 1):
            ind[cur] = t
            cur = cur * g % d
        phi = d - 1
        for trial in range(6):
            r = RNG.randint(1, 8)
            residues = [RNG.randint(1, d - 1) for _ in range(r)]  # units represented 1..d-1
            a = RNG.randint(1, d - 1)
            # brute subset residue counts (subsets of the multiset of prime residues;
            # residues may repeat, subsets are by index)
            counts = {}
            subsets = []
            for mask in range(1 << r):
                prod = 1
                idxs = []
                for i in range(r):
                    if mask >> i & 1:
                        prod = prod * residues[i] % d
                        idxs.append(i)
                counts[prod] = counts.get(prod, 0) + 1
                subsets.append((tuple(idxs), prod))
            nu_a = counts.get(a, 0)
            # character sums: chi_j(x) = exp(2 pi i j ind(x)/(d-1))
            def chi(j, x):
                return cmath.exp(2j * cmath.pi * j * ind[x] / phi) if x % d else 0j

            ainv = pow(a, -1, d)
            total = 0j
            parseval = 0.0
            for jj in range(phi):
                P = 1 + 0j
                for qres in residues:
                    P *= (1 + chi(jj, qres))
                parseval += abs(P) ** 2
                total += chi(jj, ainv) * P
            rhs = total / phi
            n_eq = sum(v * v for v in counts.values())
            out.append({
                "d": d, "r": r, "a": a, "nu_a_brute": nu_a,
                "formula_re": rhs.real, "formula_im": rhs.imag,
                "parseval_sum_chi_absP2": parseval,
                "phi_times_Neq": phi * n_eq,
                "ok": abs(rhs.real - nu_a) < 1e-8 and abs(rhs.imag) < 1e-8
                      and abs(parseval - phi * n_eq) < 1e-6,
            })
    return out


# ---------------------------------------------------------------- subgroup helper

def subgroup_index_and_membership(d, residues, a):
    """H = subgroup of (Z/d)^x generated by residues; return (|H|, a in H)."""
    if d == 1:
        return 1, True
    gens = [x % d for x in residues if math.gcd(x % d, d) == 1]
    H = {1 % d}
    frontier = [1 % d]
    while frontier:
        nxt = []
        for h in frontier:
            for gg in gens:
                v = h * gg % d
                if v not in H:
                    H.add(v)
                    nxt.append(v)
        frontier = nxt
    return len(H), (a % d) in H


# ---------------------------------------------------------------- main census

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--pmax", type=int, default=500)
    ap.add_argument("--trial", type=int, default=1000000)
    ap.add_argument("--ks", default="10,36,6,18")
    ap.add_argument("--pollard-steps", type=int, default=60000)
    ap.add_argument("--out", default=None)
    args = ap.parse_args()
    t0 = time.time()

    ks = [int(x) for x in args.ks.split(",") if x.strip()]
    trial_primes = sieve(args.trial)
    small_primes = sieve(max(args.pmax, args.trial))

    results = {"params": vars(args), "ks": {}, "synthetic": synthetic_checks()}
    results["synthetic_all_ok"] = all(r["ok"] for r in results["synthetic"])
    results["synthetic_max_parseval_err"] = max(
        abs(r["parseval_sum_chi_absP2"] - r["phi_times_Neq"]) for r in results["synthetic"])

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
            if dp != order_mod_prime(k, p, facpm1):
                continue
            aval = discrete_log_prime(4, k, p, dp)
            adm.append({"p": p, "d": dp, "a": aval, "phi_d": totient_of(dp, small_primes)})

        per_p = []
        counters_examples = []  # nuAll>0 but no odd sharp M>1 in class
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

            all_primes = fac_distinct
            Qprime = [q for q in all_primes if d % q != 0]
            omega_prime = len(Qprime)
            m_main = (2.0 ** omega_prime) / phid if phid else None
            row["all_prime_divisors"] = all_primes
            row["Qprime"] = Qprime
            row["omega_prime"] = omega_prime
            row["divMain"] = m_main
            row["two_in_Qprime"] = (2 in Qprime)

            # subset enumeration over Q' (residue mod d and integer product)
            counts_res = {}
            nu_all = 0
            nu_one = 0
            nu_prime_odd = 0
            nu_prime_big = 0
            nu_even = 0
            nu_sharp_odd_gt1 = 0
            nu_sharpcomp_odd = 0
            inclass_Ms = []
            for mask in range(1 << omega_prime):
                S = [Qprime[i] for i in range(omega_prime) if mask >> i & 1]
                prod_res = 1 % d if d > 1 else 0
                if d > 1:
                    prod_res = 1
                    for q in S:
                        prod_res = prod_res * (q % d) % d
                counts_res[prod_res] = counts_res.get(prod_res, 0) + 1
                inclass = (prod_res == aval % d) if d > 1 else True
                if not inclass:
                    continue
                M = 1
                for q in S:
                    M *= q
                nu_all += 1
                if len(inclass_Ms) < 12:
                    inclass_Ms.append(str(M))
                if M == 1:
                    nu_one += 1
                    continue
                if M % 2 == 0:
                    nu_even += 1
                    continue
                # odd M > 1, gcd(M,p)=1 is automatic except possibly factor p
                if M % p == 0:
                    continue
                if len(S) == 1:
                    nu_prime_odd += 1
                    if S[0] > p:
                        nu_prime_big += 1
                sharp = all(pow(k % r, M - 1, r) == 1 for r in S)
                if sharp:
                    nu_sharp_odd_gt1 += 1
                    if len(S) >= 2:
                        nu_sharpcomp_odd += 1

            N_eq = sum(v * v for v in counts_res.values())
            rms2 = (N_eq / phid - (2.0 ** (2 * omega_prime)) / (phid * phid)) if phid else None
            hsize, a_in_H = subgroup_index_and_membership(d, Qprime, aval)
            row.update({
                "nuAll": nu_all,
                "nuAll_M1": nu_one,
                "nuAll_even": nu_even,
                "nuAll_prime_odd": nu_prime_odd,
                "nuAll_prime_big": nu_prime_big,
                "nu_sharp_odd_gt1_inclass": nu_sharp_odd_gt1,
                "nu_sharpcomp_odd_inclass": nu_sharpcomp_odd,
                "errAll": (nu_all - m_main) if m_main is not None else None,
                "N_eq": N_eq,
                "RMS2_over_a": rms2,
                "RMS2_over_m": (rms2 / m_main) if (rms2 is not None and m_main) else None,
                "H_size": hsize,
                "H_index": (phid // hsize) if hsize else None,
                "a_in_H": a_in_H,
                "inclass_M_examples": inclass_Ms,
            })
            if nu_all > 0 and nu_sharp_odd_gt1 == 0:
                counters_examples.append({
                    "p": p, "d": d, "a": aval, "phi_d": phid,
                    "omega_prime": omega_prime, "divMain": m_main,
                    "nuAll": nu_all, "nuAll_M1": nu_one, "nuAll_even": nu_even,
                    "nuAll_prime_odd": nu_prime_odd,
                    "inclass_M_examples": inclass_Ms,
                    "H_index": row["H_index"], "a_in_H": a_in_H,
                })
            per_p.append(row)
            print(f"  p={p:4d} d={d:4d} a={aval:4d} om'={omega_prime:2d} m={m_main:.4g} "
                  f"nuAll={nu_all:3d} sharpOdd={nu_sharp_odd_gt1:2d} "
                  f"Hidx={row['H_index']} RMS2/m={row['RMS2_over_m']:.3g}"
                  if row["RMS2_over_m"] is not None else f"  p={p}", flush=True)

        comp = [r for r in per_p if r.get("complete") and "nuAll" in r]
        def ssum(key):
            return sum(r[key] for r in comp if r.get(key) is not None)
        rms_ratios = sorted(r["RMS2_over_m"] for r in comp if r.get("RMS2_over_m") is not None)
        agg = {
            "n_adm": len(adm),
            "n_complete": len(comp),
            "S_complete": ssum("phi_d") and sum(1.0 / r["phi_d"] for r in comp),
            "S_all_adm": sum(1.0 / r["phi_d"] for r in adm),
            "sum_divMain_complete": ssum("divMain"),
            "sum_nuAll_complete": ssum("nuAll"),
            "sum_err_signed_complete": ssum("errAll"),
            "sum_abs_err_complete": sum(abs(r["errAll"]) for r in comp),
            "sum_err2_complete": sum(r["errAll"] ** 2 for r in comp),
            "sqrt_sum_divMain": math.sqrt(ssum("divMain")) if comp else None,
            "sum_nu_sharp_odd_gt1": ssum("nu_sharp_odd_gt1_inclass"),
            "sum_nu_sharpcomp_odd": ssum("nu_sharpcomp_odd_inclass"),
            "sum_nu_prime_big": ssum("nuAll_prime_big"),
            "sum_nuAll_even": ssum("nuAll_even"),
            "sum_nuAll_M1": ssum("nuAll_M1"),
            "n_nuAll_pos": sum(1 for r in comp if r["nuAll"] > 0),
            "n_sharp_pos": sum(1 for r in comp if r["nu_sharp_odd_gt1_inclass"] > 0),
            "n_H_proper": sum(1 for r in comp if r["H_index"] and r["H_index"] > 1),
            "RMS2_over_m_median": rms_ratios[len(rms_ratios) // 2] if rms_ratios else None,
            "RMS2_over_m_min": rms_ratios[0] if rms_ratios else None,
            "RMS2_over_m_max": rms_ratios[-1] if rms_ratios else None,
            "counterexamples_nuAll_pos_sharp_zero": counters_examples,
        }
        results["ks"][str(k)] = {"adm": adm, "per_p": per_p, "agg": agg,
                                 "n_adm": len(adm), "n_complete": len(comp)}

    results["runtime_seconds"] = time.time() - t0
    out = args.out or "research/phase38/computational/phase38_divequid_probe.json"
    with open(out, "w") as fh:
        json.dump(results, fh, default=str)
    print(f"wrote {out} in {results['runtime_seconds']:.1f}s")
    print("synthetic_all_ok:", results["synthetic_all_ok"],
          "max_parseval_err:", results["synthetic_max_parseval_err"])
    for k, dat in results["ks"].items():
        a = dat["agg"]
        print(f"k={k} adm={dat['n_adm']} complete={dat['n_complete']} "
              f"sum_m={a['sum_divMain_complete']:.4g} sum_nuAll={a['sum_nuAll_complete']} "
              f"sum_err={a['sum_err_signed_complete']:.4g} "
              f"sum|err|={a['sum_abs_err_complete']:.4g} sum_err2={a['sum_err2_complete']:.4g} "
              f"sqrt(sum_m)={a['sqrt_sum_divMain']:.4g} "
              f"sharpOdd={a['sum_nu_sharp_odd_gt1']} sharpComp={a['sum_nu_sharpcomp_odd']} "
              f"primeBig={a['sum_nu_prime_big']} even={a['sum_nuAll_even']} M1={a['sum_nuAll_M1']} "
              f"RMS2/m med={a['RMS2_over_m_median']}")
        print(f"   counterexamples (nuAll>0, sharp=0): "
              f"{len(a['counterexamples_nuAll_pos_sharp_zero'])} "
              f"first ps={[e['p'] for e in a['counterexamples_nuAll_pos_sharp_zero'][:8]]}")


if __name__ == "__main__":
    main()
