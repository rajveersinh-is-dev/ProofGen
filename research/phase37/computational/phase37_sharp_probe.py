#!/usr/bin/env python3
"""Phase 37 (S2) sharpness-theory probe for Erdos 479.

Standard library only.  For k in {36,18,10,6} (+ k=2 control where cheap):
  * Synthetic prime-power validations (positive and lifting-obstruction).
  * Admissible-type prime pool: adm primes r with ord_r(4)=ord_r(k)=f,
    obtained by (a) sieve r <= SIEVE_R and (b) cyclotomic gcd
    gcd(Phi_d(4),Phi_d(k)) for d <= DMAX.  Merged/deduped.
  * Subsets of the pool (sizes 2,3; size 4 on f<=120 sub-pool):
    ord-Korselt sharpness (f_r | M-1), Korselt (r-1 | M-1),
    CRT-compat of alpha_r (alpha_r = log_4 k mod r), dual weight
    1/phi(lcm f_r).  Truncated dual constants C_k^{(D)} = sum of weights
    over compat+sharp subsets.
  * Small-q divisor census: for admissible p<=500, prime divisors
    q<=200000 of 4^p-k; f_q=ord_q(k); exact sharp pair/triple counts
    among them and model pair sums sum phi(f1)phi(f2)/phi(lcm)^2
    (with size guard f_i <= q_j-1) and sum 1/(f1 f2).
  * Prime-power search: r^2 | 4^p-k for p<=200, r<=50000; lifting
    exponent t with ord_{r^2}(k)=ord_r(k)*r^t; adm-type prime squares
    (ord_{r^2}(k)=ord_r(k)) count.

This is computational evidence for a heuristic research note only.
It proves nothing about infinitude / HT-AD for any k.

Usage:
  python phase37_sharp_probe.py [--out phase37_sharp_probe.json]
"""

import argparse
import json
import math
import random
import time
from itertools import combinations, combinations_with_replacement

RNG = random.Random(47937)

# ---------------------------------------------------------------- sieve

def sieve_primes(n):
    bs = bytearray(b"\x01") * (n + 1)
    if n >= 0:
        bs[0:1] = b"\x00"
    if n >= 1:
        bs[1:2] = b"\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if bs[i]:
            bs[i * i:n + 1:i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(2, n + 1) if bs[i]]


def spf_sieve(n):
    spf = list(range(n + 1))
    for i in range(2, int(n ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def factor_by_spf(n, spf):
    out = {}
    while n > 1:
        q = spf[n]
        e = 0
        while n % q == 0:
            n //= q
            e += 1
        out[q] = e
    return out


def factor_trial(n, primes):
    """Trial-divide by primes (list); return (facdict, remainder)."""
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


def phi_from_fac(fac):
    v = 1
    for q, e in fac.items():
        v *= (q - 1) * (q ** (e - 1)) if e >= 1 else 1
    return v


def phi_small(n, primes_small):
    """phi(n) for n whose prime factors are <= max(primes_small) (trial)."""
    if n <= 1:
        return 1
    fac = {}
    m = n
    for q in primes_small:
        if q * q > m:
            break
        while m % q == 0:
            fac[q] = fac.get(q, 0) + 1
            m //= q
    if m > 1:
        fac[m] = fac.get(m, 0) + 1
    return phi_from_fac(fac)


def order_from_fac(base, mod, fac_phi):
    """Order of base modulo `mod` given factorisation (dict) of phi(mod).
    Assumes gcd(base,mod)=1."""
    base %= mod
    if math.gcd(base, mod) != 1:
        return None
    # fac_phi is the factorisation of phi(mod) itself; its value is prod q^e.
    phiv = 1
    for _q, _e in fac_phi.items():
        phiv *= _q ** _e
    ordv = phiv
    for q, e in fac_phi.items():
        for _ in range(e):
            if pow(base, ordv // q, mod) == 1:
                ordv //= q
            else:
                break
    return ordv


def order_mod_prime(base, p, fac_pm1):
    return order_from_fac(base, p, fac_pm1)


def order_mod_prime_power(base, r, e, fac_rm1):
    """ord_{r^e}(base) for prime r, fac_rm1 = factorisation of r-1."""
    mod = r ** e
    fac = dict(fac_rm1)
    if e >= 2:
        fac[r] = fac.get(r, 0) + (e - 1)
    return order_from_fac(base, mod, fac)


def discrete_log_brute(base, target, mod, order):
    cur = 1 % mod
    t = target % mod
    b = base % mod
    for a in range(order):
        if cur == t:
            return a
        cur = cur * b % mod
    return None


def crt_combine(a1, m1, a2, m2):
    """x=a1 (mod m1), x=a2 (mod m2); None if incompatible."""
    g = math.gcd(m1, m2)
    if (a2 - a1) % g != 0:
        return None
    # solve a1 + m1*t = a2 (mod m2)
    m1g, m2g = m1 // g, m2 // g
    if m2g == 1:
        t = 0
    else:
        inv = pow(m1g % m2g, -1, m2g)
        t = (((a2 - a1) // g) * inv) % m2g
    x = a1 + m1 * t
    L = m1 * m2g
    return x % L, L


# ---------------------------------------------------------------- MR / Pollard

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
        d //= 2
        s += 1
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


def pollard_rho(n, max_steps=120000):
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    while True:
        y = RNG.randrange(1, n)
        c = RNG.randrange(1, n)
        m = 128
        g, r, q = 1, 1, 1
        x = ys = y
        steps = 0
        while g == 1 and steps < max_steps:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1 and steps < max_steps:
                ys = y
                for _ in range(min(m, r - k)):
                    y = (y * y + c) % n
                    q = q * abs(x - y) % n
                g = math.gcd(q, n)
                k += m
            r *= 2
            steps += r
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


def factor_large(n, trial_primes_small, trial_primes_mid):
    """Factor n (may be large).  Returns (facdict, unfactored_remainder_or_1).
    Protocol: trial<=10000, then if rem<1e12 trial to 1e6, MR-prime test,
    else Pollard-rho splits (bounded)."""
    fac, rem = factor_trial(n, trial_primes_small)
    if rem == 1:
        return fac, 1
    if rem < 10 ** 12:
        fac2, rem2 = factor_trial(rem, trial_primes_mid)
        for q, e in fac2.items():
            fac[q] = fac.get(q, 0) + e
        rem = rem2
        if rem == 1:
            return fac, 1
    # remainder: prime test / pollard recursion
    stack = [rem]
    unfactored = 1
    guard = 0
    while stack:
        cur = stack.pop()
        if cur == 1:
            continue
        if is_probable_prime(cur):
            fac[cur] = fac.get(cur, 0) + 1
            continue
        guard += 1
        if guard > 20:
            unfactored *= cur
            continue
        d = pollard_rho(cur)
        if d is None or d <= 1 or d >= cur:
            unfactored *= cur
            continue
        stack.append(d)
        stack.append(cur // d)
    return fac, unfactored


# ---------------------------------------------------------------- cyclotomic

def mobius_upto(n, primes):
    mu = [0] * (n + 1)
    if n >= 1:
        mu[1] = 1
    # simple sieve mobius
    is_composite = bytearray(n + 1)
    primes_seen = []
    for i in range(2, n + 1):
        if not is_composite[i]:
            primes_seen.append(i)
            mu[i] = -1
        for q in primes_seen:
            if i * q > n:
                break
            is_composite[i * q] = 1
            if i % q == 0:
                mu[i * q] = 0
                break
            mu[i * q] = -mu[i]
    return mu


def cyclotomic_pool(k, dmax, mu, trial_small, trial_mid, powers_cache):
    """Adm primes r with ord_r(4)=ord_r(k)=d<=dmax dividing gcd(Phi_d(4),Phi_d(k)).
    powers_cache: dict base->list[m^e for e in 0..dmax]."""
    pool = {}  # r -> dict(f, alpha, source)
    unfactored_bits = []
    gcds_gt1 = 0
    p4 = powers_cache[4]
    pk = powers_cache[k]
    for d in range(1, dmax + 1):
        num4 = den4 = numk = denk = 1
        for e in range(1, d + 1):
            if d % e:
                continue
            t = mu[d // e]
            if t == 1:
                num4 *= (p4[e] - 1)
                numk *= (pk[e] - 1)
            elif t == -1:
                den4 *= (p4[e] - 1)
                denk *= (pk[e] - 1)
        Phi4 = num4 // den4
        Phik = numk // denk
        g = abs(math.gcd(Phi4, Phik))
        if g <= 1:
            continue
        gcds_gt1 += 1
        fac, unfac = factor_large(g, trial_small, trial_mid)
        if unfac > 1:
            unfactored_bits.append(unfac.bit_length())
        for r in fac:
            if r <= 2 or k % r == 0:
                continue
            # verify exact orders = d without factoring r-1:
            if pow(4, d, r) != 1 or pow(k % r, d, r) != 1:
                continue
            ok = True
            dd = d
            # distinct prime factors of d
            tmp = dd
            primes_d = []
            q = 2
            while q * q <= tmp:
                if tmp % q == 0:
                    primes_d.append(q)
                    while tmp % q == 0:
                        tmp //= q
                q += 1 if q == 2 else 2
            if tmp > 1:
                primes_d.append(tmp)
            for ell in primes_d:
                if pow(4, d // ell, r) == 1 or pow(k % r, d // ell, r) == 1:
                    ok = False
                    break
            if not ok:
                continue
            if not is_probable_prime(r):
                continue
            alpha = discrete_log_brute(4, k, r, d)
            if alpha is None:
                continue
            pool[r] = {"r": r, "f": d, "alpha": alpha, "source": "cyclotomic"}
    return pool, {"gcds_gt1": gcds_gt1, "unfactored_bits": unfactored_bits}


# ---------------------------------------------------------------- validations

def analyse_M(k, p, M, facM):
    """facM: dict r->e.  Direct CompositeSharp per prime power, naive
    ord_r(k)|M-1, and ord_{r^e}(k)|M-1 per prime power."""
    out = {"k": k, "p": p, "M": M, "divides_4p_minus_k": (pow(4, p, M) == k % M) if M > 0 else None}
    # factorisations of r-1 for small r here
    details = []
    direct_sharp = True
    naive = True
    per_prime_power = True
    for r, e in facM.items():
        m = r ** e
        fac_rm1 = {}
        _n = r - 1
        _q = 2
        while _q * _q <= _n:
            while _n % _q == 0:
                fac_rm1[_q] = fac_rm1.get(_q, 0) + 1
                _n //= _q
            _q += 1 if _q == 2 else 2
        if _n > 1:
            fac_rm1[_n] = fac_rm1.get(_n, 0) + 1
        e4 = order_mod_prime_power(4, r, e, fac_rm1)
        ek = order_mod_prime_power(k, r, e, fac_rm1)
        fr = order_mod_prime(k, r, fac_rm1)
        t = None
        if fr and ek and ek % fr == 0:
            ratio = ek // fr
            # ratio should be power of r
            t = 0
            rr = ratio
            while rr > 1 and rr % r == 0:
                rr //= r
                t += 1
            if rr != 1:
                t = -999
        sharp_local = (e4 is not None and (p * (M - 1)) % e4 == 0)
        details.append({
            "r": r, "e": e, "ord_r_4": order_mod_prime(4, r, fac_rm1),
            "ord_r_k": fr, "ord_re_4": e4, "ord_re_k": ek, "lift_t": t,
            "sharp_local_direct": sharp_local,
            "ord_re_k_divides_Mminus1": (ek is not None and (M - 1) % ek == 0),
            "ord_r_k_divides_Mminus1": (fr is not None and (M - 1) % fr == 0),
        })
        direct_sharp = direct_sharp and sharp_local
        naive = naive and ((M - 1) % fr == 0)
        per_prime_power = per_prime_power and ((M - 1) % ek == 0)
    out["details"] = details
    out["CompositeSharp_direct"] = direct_sharp
    out["naive_ord_r_divides"] = naive
    out["per_prime_power_ord_eq"] = per_prime_power
    return out


def synthetic_validations():
    cases = [
        # (k,p,M,facM,label)
        (34, 5, 9, {3: 2}, "counterexample: naive holds, sharp fails (t=1)"),
        (16, 5, 9, {3: 2}, "same with k=16"),
        (10, 3, 9, {3: 2}, "positive prime-power: t=0, sharp holds"),
        (2, 23, 4681, {31: 1, 151: 1}, "k=2 squarefree sharp control (Phase36)"),
        (36, 11, 13 * 79, {13: 1, 79: 1}, "k=36 p=11 pair check"),
    ]
    out = []
    for k, p, M, facM, label in cases:
        rec = analyse_M(k, p, M, facM)
        rec["label"] = label
        out.append(rec)
    return out


# ---------------------------------------------------------------- main per-k

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="research/phase37/computational/phase37_sharp_probe.json")
    ap.add_argument("--ks", default="36,18,10,6,2")
    ap.add_argument("--dmax", type=int, default=240)
    ap.add_argument("--sieve-r", type=int, default=200000)
    ap.add_argument("--pmax-adm", type=int, default=500)
    ap.add_argument("--qsmall", type=int, default=200000)
    ap.add_argument("--pp-r", type=int, default=50000)
    ap.add_argument("--pp-pmax", type=int, default=200)
    args = ap.parse_args()
    t0 = time.time()
    ks = [int(x) for x in args.ks.split(",") if x.strip()]

    primes_1m = sieve_primes(1000000)
    trial_small = [q for q in primes_1m if q <= 10000]
    trial_mid = [q for q in primes_1m if q <= 1000000]
    small_primes_for_phi = [q for q in primes_1m if q <= 5000]
    spf_lim = max(args.sieve_r, args.qsmall, args.pmax_adm, 500000)
    spf = spf_sieve(spf_lim)
    primes_upto_spf = [i for i in range(2, spf_lim + 1) if spf[i] == i]
    mu = mobius_upto(args.dmax, primes_upto_spf)

    powers_cache = {}
    for base in set([4] + ks):
        powers_cache[base] = [pow(base, e) for e in range(args.dmax + 1)]

    results = {
        "params": {"ks": ks, "dmax": args.dmax, "sieve_r": args.sieve_r,
                   "pmax_adm": args.pmax_adm, "qsmall": args.qsmall,
                   "pp_r": args.pp_r, "pp_pmax": args.pp_pmax,
                   "note": "probable-prime (12-base MR) for large cyclotomic candidates; orders verified exactly"},
        "synthetic_validations": synthetic_validations(),
        "ks": {},
    }

    primes_qsmall = [q for q in primes_upto_spf if q <= args.qsmall]
    primes_pp_r = [q for q in primes_upto_spf if q <= args.pp_r]
    primes_pp_p = [q for q in primes_upto_spf if q <= args.pp_pmax]

    for k in ks:
        print(f"=== k={k} ===", flush=True)
        tk = time.time()
        kk = {"pool": {}, "cyclotomic_info": None}

        # ---- cyclotomic pool (only for target ks; k=2 control too) ----
        cyc_pool, cyc_info = cyclotomic_pool(k, args.dmax, mu, trial_small, trial_mid, powers_cache)
        kk["cyclotomic_info"] = cyc_info
        pool = {r: dict(v) for r, v in cyc_pool.items()}

        # ---- sieve pool r<=sieve_r ----
        sieve_pool_count = 0
        for r in primes_upto_spf:
            if r <= 2 or r > args.sieve_r:
                continue
            if k % r == 0:
                continue
            fac_rm1 = factor_by_spf(r - 1, spf)
            f4 = order_mod_prime(4, r, fac_rm1)
            if f4 is None:
                continue
            fk = order_mod_prime(k, r, fac_rm1)
            if fk != f4:
                continue
            sieve_pool_count += 1
            if r not in pool:
                alpha = discrete_log_brute(4, k, r, f4) if f4 <= 2000 else None
                pool[r] = {"r": r, "f": f4, "alpha": alpha, "source": "sieve"}
        kk["sieve_pool_adm_count_le_sieve_r"] = sieve_pool_count
        kk["pool_total"] = len(pool)

        # A_d distribution from merged pool, d<=dmax
        A_d = {}
        for v in pool.values():
            if v["f"] <= args.dmax:
                A_d[v["f"]] = A_d.get(v["f"], 0) + 1
        kk["A_d_le_dmax"] = {str(d): A_d.get(d, 0) for d in range(1, args.dmax + 1)}
        kk["pool_sum_A_le_dmax"] = sum(A_d.values())
        kk["pool_by_threshold"] = {
            str(D): sum(1 for v in pool.values() if v["f"] <= D)
            for D in [30, 60, 90, 120, 180, 240, 360, 600] if D <= args.dmax
        }

        # ---- subset enumeration on pool f<=dmax with alpha known ----
        pool_list = sorted(
            [v for v in pool.values() if v["f"] <= args.dmax and v["alpha"] is not None],
            key=lambda v: (v["f"], v["r"]))
        kk["pool_list_le_dmax_with_alpha"] = len(pool_list)

        def subset_stats(entries, size):
            n_sharp = n_sharp_compat = n_korselt_compat = 0
            w_sharp_compat = 0.0
            w_sharp_any = 0.0
            w_compat_any = 0.0
            examples = []
            sharp_any_examples = []
            w_sharp_randcompat = 0.0
            sum_prob_compat_sharp = 0.0
            by_maxf = {}
            for combo in combinations(entries, size):
                M = 1
                for v in combo:
                    M *= v["r"]
                L = 1
                for v in combo:
                    L = L * v["f"] // math.gcd(L, v["f"])
                sharp = all((M - 1) % v["f"] == 0 for v in combo)
                korselt = all((M - 1) % (v["r"] - 1) == 0 for v in combo)
                # CRT compat
                cur = (combo[0]["alpha"], combo[0]["f"])
                compat = True
                for v in combo[1:]:
                    nxt = crt_combine(cur[0], cur[1], v["alpha"], v["f"])
                    if nxt is None:
                        compat = False
                        break
                    cur = nxt
                w = 1.0 / phi_small(L, small_primes_for_phi)
                maxf = max(v["f"] for v in combo)
                if sharp:
                    n_sharp += 1
                    w_sharp_any += w
                    # expected compat weight if alphas were independent uniform units:
                    # Prob(compat)/phi(L) = [phi(L)/prod phi(f_i)]/phi(L) = 1/prod phi(f_i)
                    _prodphi = 1
                    for v in combo:
                        _prodphi *= phi_small(v["f"], small_primes_for_phi)
                    w_sharp_randcompat += 1.0 / _prodphi
                    sum_prob_compat_sharp += phi_small(L, small_primes_for_phi) / _prodphi
                    if len(sharp_any_examples) < 80:
                        sharp_any_examples.append({
                            "M": str(M), "factors": [str(v["r"]) for v in combo],
                            "f": [v["f"] for v in combo], "alpha": [v["alpha"] for v in combo],
                            "lcm_f": L, "compat": bool(compat),
                            "korselt": bool(korselt), "weight": w,
                            "randcompat_weight": 1.0 / _prodphi,
                        })
                    slot = by_maxf.setdefault("sharp_any_w", {})
                    for Dthr in (60, 120, 180, 240, 360, 600):
                        if maxf <= Dthr:
                            slot[f"maxf_le_{Dthr}"] = slot.get(f"maxf_le_{Dthr}", 0.0) + w
                if compat:
                    w_compat_any += w
                if sharp and compat:
                    n_sharp_compat += 1
                    w_sharp_compat += w
                    slot = by_maxf.setdefault("sharp_compat_w", {})
                    for Dthr in (60, 120, 180, 240):
                        if maxf <= Dthr:
                            slot[f"maxf_le_{Dthr}"] = slot.get(f"maxf_le_{Dthr}", 0.0) + w
                    if korselt:
                        n_korselt_compat += 1
                    if len(examples) < 60:
                        examples.append({
                            "M": str(M), "factors": [str(v["r"]) for v in combo],
                            "f": [v["f"] for v in combo], "lcm_f": L,
                            "alpha_mod_lcm": cur[0] if compat else None,
                            "korselt": korselt, "weight": w,
                        })
                elif korselt and compat:
                    n_korselt_compat += 1
            return {
                "size": size, "n_entries": len(entries),
                "n_sharp": n_sharp, "n_sharp_compat": n_sharp_compat,
                "n_korselt_compat": n_korselt_compat,
                "w_sharp_any_precompat": w_sharp_any,
                "w_sharp_randcompat_expectation": w_sharp_randcompat,
                "sum_prob_compat_over_sharp": sum_prob_compat_sharp,
                "w_sharp_compat": w_sharp_compat,
                "by_maxf_weights": by_maxf,
                "examples_sharp_any": sharp_any_examples,
                "examples_sharp_compat": examples,
            }

        print(f"  pool_le_dmax={len(pool_list)} enumerating pairs...", flush=True)
        st2 = subset_stats(pool_list, 2)
        print(f"  pairs: sharp={st2['n_sharp']} compat_sharp={st2['n_sharp_compat']} w={st2['w_sharp_compat']:.6f}", flush=True)

        # triples: restrict entry size if pool huge
        triples_entries = pool_list
        if len(triples_entries) > 170:
            triples_entries = [v for v in pool_list if v["f"] <= 150]
            print(f"  triples restricted to f<=150: {len(triples_entries)} entries", flush=True)
        st3 = subset_stats(triples_entries, 3)
        print(f"  triples: sharp={st3['n_sharp']} compat_sharp={st3['n_sharp_compat']} w={st3['w_sharp_compat']:.6f}", flush=True)

        # size4 on f<=120 subpool (if manageable)
        pool4 = [v for v in pool_list if v["f"] <= 120]
        if len(pool4) <= 90:
            st4 = subset_stats(pool4, 4)
        else:
            pool4 = [v for v in pool_list if v["f"] <= 80]
            st4 = subset_stats(pool4, 4)
            st4["restricted_note"] = "f<=80 due to pool size"
        st4["n_entries_f_le_120_or_restricted"] = len(pool4)
        print(f"  quads(f-small): sharp={st4['n_sharp']} compat_sharp={st4['n_sharp_compat']} w={st4['w_sharp_compat']:.6f}", flush=True)

        kk["subsets"] = [st2, st3, st4]
        kk["C_trunc_dmax_sizes234"] = st2["w_sharp_compat"] + st3["w_sharp_compat"] + st4["w_sharp_compat"]

        # Specimen (pre-data) random-pool model from A_d counts, sizes 2,3:
        # per f-multiset specimen, E[compat^sharp count]=1/phi(L)^2,
        # E[C contribution]=1/phi(L)^3 (uniform-alpha x uniform-residue model,
        # NO size guard; see MD for the size-guard caveat, esp. k=10 f=1).
        _spec = {}
        _ds = sorted(A_d)
        for _sz in ((2, 3) if k != 2 else ()):
            _ec = _ew = 0.0
            for _combo in combinations_with_replacement(_ds, _sz):
                _ways = 1
                _L = 1
                _cnt = {}
                for _dd in _combo:
                    _cnt[_dd] = _cnt.get(_dd, 0) + 1
                    _L = _L * _dd // math.gcd(_L, _dd)
                for _dd, _m in _cnt.items():
                    _ways *= math.comb(A_d[_dd], _m)
                if not _ways:
                    continue
                _ph = phi_small(_L, small_primes_for_phi)
                _ec += _ways / float(_ph * _ph)
                _ew += _ways / float(_ph ** 3)
            _spec[f"size{_sz}"] = {"E_compat_sharp_count": _ec, "E_C_weight": _ew}
        kk["specimen_model_sizes23_le_dmax"] = _spec

        # ---- small-q divisor census for admissible p<=pmax_adm ----
        # precompute f_q, phi_f, fac_f for q<=qsmall
        qdata = {}
        for q in primes_qsmall:
            if q <= 2 or k % q == 0:
                continue
            fac_qm1 = factor_by_spf(q - 1, spf)
            fq = order_mod_prime(k, q, fac_qm1)
            if fq is None:
                continue
            eq4 = order_mod_prime(4, q, fac_qm1)
            qdata[q] = {"f": fq, "e4": eq4, "phi_f": phi_from_fac(factor_by_spf(fq, spf)) if fq < len(spf) else None,
                        "fac_f": factor_by_spf(fq, spf) if fq < len(spf) else None,
                        "adm_type": (fq == eq4)}
            if qdata[q]["phi_f"] is None:
                # fq may exceed spf? fq<=q-1<=qsmall-1 < spf_lim, ok
                qdata[q]["phi_f"] = phi_from_fac(qdata[q]["fac_f"])

        adm_ps = []
        for p in primes_upto_spf:
            if p > args.pmax_adm:
                break
            if p <= 2 or k % p == 0:
                continue
            fac_pm1 = factor_by_spf(p - 1, spf)
            if order_mod_prime(4, p, fac_pm1) == order_mod_prime(k, p, fac_pm1):
                adm_ps.append(p)

        per_p_pair_model = []
        per_p_pair_naive = []
        per_p_pair_model_nosize = []
        exact_pairs = 0
        exact_triples = 0
        total_small_divisors = 0
        f_histogram = {"f_le_10": 0, "f_11_30": 0, "f_31_100": 0, "f_101_1000": 0, "f_gt_1000": 0}
        f_logs = []
        adm_type_divisors = 0
        caseii_divisors = 0
        pair_agg = {}
        S_X = 0.0
        for p in adm_ps:
            fac_pm1 = factor_by_spf(p - 1, spf)
            dp = order_mod_prime(4, p, fac_pm1)
            S_X += 1.0 / phi_from_fac(factor_by_spf(dp, spf))
            divs = []
            for q, qd in qdata.items():
                if pow(4, p, q) == k % q:
                    divs.append(q)
            total_small_divisors += len(divs)
            for q in divs:
                fq = qdata[q]["f"]
                f_logs.append(math.log10(fq) if fq > 1 else 0.0)
                if fq <= 10:
                    f_histogram["f_le_10"] += 1
                elif fq <= 30:
                    f_histogram["f_11_30"] += 1
                elif fq <= 100:
                    f_histogram["f_31_100"] += 1
                elif fq <= 1000:
                    f_histogram["f_101_1000"] += 1
                else:
                    f_histogram["f_gt_1000"] += 1
                if qdata[q]["adm_type"]:
                    adm_type_divisors += 1
                else:
                    caseii_divisors += 1
            # pairs
            pm = pn = pmns = 0.0
            for q1, q2 in combinations(divs, 2):
                f1, f2 = qdata[q1]["f"], qdata[q2]["f"]
                M = q1 * q2
                _exact = ((M - 1) % f1 == 0 and (M - 1) % f2 == 0)
                if _exact:
                    exact_pairs += 1
                # phi(lcm)
                fac1, fac2 = qdata[q1]["fac_f"], qdata[q2]["fac_f"]
                facL = {}
                for qq in set(fac1) | set(fac2):
                    facL[qq] = max(fac1.get(qq, 0), fac2.get(qq, 0))
                phiL = phi_from_fac(facL)
                prob = qdata[q1]["phi_f"] * qdata[q2]["phi_f"] / float(phiL * phiL)
                pmns += prob
                _size_ok = (f1 <= q2 - 1 and f2 <= q1 - 1)
                if _size_ok:
                    pm += prob
                pn += 1.0 / (f1 * f2)
                _key = (q1, q2)
                _rec = pair_agg.setdefault(_key, {
                    "q1": q1, "q2": q2, "f1": f1, "f2": f2, "occurrences": 0,
                    "exact_sharp": bool(_exact), "model_prob_nosize": prob,
                    "model_prob_sizeguard": prob if _size_ok else 0.0,
                    "naive_1_over_f1f2": 1.0 / (f1 * f2),
                })
                _rec["occurrences"] += 1
            per_p_pair_model.append(pm)
            per_p_pair_model_nosize.append(pmns)
            per_p_pair_naive.append(pn)
            # triples exact
            for combo in combinations(divs, 3):
                M = combo[0] * combo[1] * combo[2]
                if all((M - 1) % qdata[q]["f"] == 0 for q in combo):
                    exact_triples += 1

        def _mean(xs):
            return sum(xs) / len(xs) if xs else 0.0

        f_logs_sorted = sorted(f_logs)
        _n_adm = max(len(adm_ps), 1)
        _top_pairs = sorted(
            pair_agg.values(),
            key=lambda rec: rec["occurrences"] * rec["model_prob_sizeguard"], reverse=True)[:15]
        for _rec in _top_pairs:
            _rec["contrib_to_mean_model"] = _rec["occurrences"] * _rec["model_prob_sizeguard"] / _n_adm
            _rec["contrib_to_mean_naive"] = _rec["occurrences"] * _rec["naive_1_over_f1f2"] / _n_adm
        kk["smallq_census"] = {
            "pmax_adm": args.pmax_adm, "qsmall": args.qsmall,
            "n_adm_p": len(adm_ps), "S_X_at_pmax": S_X,
            "total_small_divisor_instances": total_small_divisors,
            "adm_type_instances": adm_type_divisors,
            "caseii_instances": caseii_divisors,
            "f_histogram": f_histogram,
            "f_log10_mean": _mean(f_logs),
            "f_log10_median": f_logs_sorted[len(f_logs_sorted) // 2] if f_logs_sorted else None,
            "f_log10_p90": f_logs_sorted[int(0.9 * len(f_logs_sorted))] if f_logs_sorted else None,
            "exact_sharp_pairs_smallq": exact_pairs,
            "exact_sharp_triples_smallq": exact_triples,
            "mean_per_p_pair_model_sizeguard": _mean(per_p_pair_model),
            "mean_per_p_pair_model_nosize": _mean(per_p_pair_model_nosize),
            "mean_per_p_pair_naive_1_over_f1f2": _mean(per_p_pair_naive),
            "top_pair_contributors_model": _top_pairs,
            "note": "smallq only (q<=qsmall); large-q small-f pool primes captured in dual pool sum, not here",
        }
        print(f"  smallq: adm_p={len(adm_ps)} div_instances={total_small_divisors} "
              f"exact_pairs={exact_pairs} mean_model={_mean(per_p_pair_model):.5f} "
              f"mean_naive={_mean(per_p_pair_naive):.5f} S={S_X:.3f}", flush=True)

        # ---- prime-power search r^2 | 4^p - k ----
        pp_hits = []
        for p in primes_pp_p:
            if p <= 2:
                continue
            for r in primes_pp_r:
                if r <= 2 or k % r == 0:
                    continue
                if pow(4, p, r * r) == k % (r * r):
                    fac_rm1 = factor_by_spf(r - 1, spf)
                    fr = order_mod_prime(k, r, fac_rm1)
                    fr2 = order_mod_prime_power(k, r, 2, fac_rm1)
                    e42 = order_mod_prime_power(4, r, 2, fac_rm1)
                    t = None
                    if fr and fr2 and fr2 % fr == 0:
                        ratio = fr2 // fr
                        t = 0
                        rr = ratio
                        while rr > 1 and rr % r == 0:
                            rr //= r
                            t += 1
                        if rr != 1:
                            t = -999
                    pp_hits.append({
                        "p": p, "r": r, "ord_r_k": fr, "ord_r2_k": fr2,
                        "ord_r2_4": e42, "lift_t": t,
                        "M_r2_sharp_direct": (e42 is not None and (p * (r * r - 1)) % e42 == 0),
                        "naive_ord_r_divides": (fr is not None and (r * r - 1) % fr == 0),
                    })
        kk["primepower_r2_search"] = {
            "hits": pp_hits,
            "n_hits": len(pp_hits),
            "note": f"p prime<={args.pp_pmax}, odd prime r<={args.pp_r}, r^2 | 4^p-k",
        }
        print(f"  pp r^2 hits: {len(pp_hits)} {[ (h['p'],h['r'],h['lift_t']) for h in pp_hits[:10]]}", flush=True)

        # ---- adm-type prime squares (t=0 segment) over sieve primes ----
        adm_sq_total = 0
        adm_sq_nolift = 0
        adm_sq_nolift_both = 0
        adm_sq_nolift_r_not_dvd_f = 0
        adm_sq_examples_nolift = []
        dual_w_primepower_sq = 0.0  # sum 1/phi(ord_{r^2}(4)) over k-nolift adm squares (omega=1 sector)
        dual_w_primepower_sq_both = 0.0  # same restricted to both-4-and-k nolift
        for r in primes_upto_spf:
            if r <= 2 or r > args.sieve_r or k % r == 0:
                continue
            fac_rm1 = factor_by_spf(r - 1, spf)
            fr = order_mod_prime(k, r, fac_rm1)
            f4 = order_mod_prime(4, r, fac_rm1)
            if fr != f4 or fr is None:
                continue
            fr2 = order_mod_prime_power(k, r, 2, fac_rm1)
            e42 = order_mod_prime_power(4, r, 2, fac_rm1)
            if fr2 is None:
                continue
            adm_sq_total += 1
            if fr2 == fr:
                adm_sq_nolift += 1
                _both_nolift = (e42 == f4)
                if _both_nolift:
                    adm_sq_nolift_both += 1
                if fr % r != 0:
                    adm_sq_nolift_r_not_dvd_f += 1
                    # weight for M=r^2 (prime-power, omega(M)=1): 1/phi(e42)
                    fac_e42 = factor_trial(e42, [q for q in primes_upto_spf if q <= 100000])[0]
                    # e42 may have prime factor r (<=sieve) handled; if remainder>1 phi incomplete -> use phi via factor_by_spf if e42<spf_lim else skip weight
                    if e42 < len(spf):
                        wgt = 1.0 / phi_from_fac(factor_by_spf(e42, spf))
                    else:
                        wgt = 0.0
                    dual_w_primepower_sq += wgt
                    if _both_nolift:
                        dual_w_primepower_sq_both += wgt
                    if len(adm_sq_examples_nolift) < 20:
                        adm_sq_examples_nolift.append({"r": r, "f": fr, "ord_r2_k": fr2, "ord_r2_4": e42, "weight": wgt})
        kk["adm_prime_squares"] = {
            "n_adm_type_r_le_sieve": adm_sq_total,
            "n_nolift_t0_k_only": adm_sq_nolift,
            "n_nolift_both_4_and_k": adm_sq_nolift_both,
            "n_nolift_and_r_not_dvd_f": adm_sq_nolift_r_not_dvd_f,
            "dual_weight_primepower_M_equals_r2_trunc": dual_w_primepower_sq,
            "dual_weight_primepower_both_nolift_trunc": dual_w_primepower_sq_both,
            "examples_nolift": adm_sq_examples_nolift,
            "note": "sieve-truncated r<=sieve_r; omega(M)=1 sector (M=r^2), not omega>=2 composite",
        }
        print(f"  adm squares: total={adm_sq_total} nolift={adm_sq_nolift} w={dual_w_primepower_sq:.5f}", flush=True)

        kk["runtime_s"] = time.time() - tk
        results["ks"][str(k)] = kk
        print(f"  k={k} done in {kk['runtime_s']:.1f}s C_trunc={kk['C_trunc_dmax_sizes234']:.6f}", flush=True)

    results["runtime_s"] = time.time() - t0
    with open(args.out, "w") as fh:
        json.dump(results, fh, default=str)
    print(f"wrote {args.out} in {results['runtime_s']:.1f}s")
    for ks_, dat in results["ks"].items():
        print(f"k={ks_}: C_trunc234={dat['C_trunc_dmax_sizes234']:.6f} "
              f"pool_le_dmax_alpha={dat['pool_list_le_dmax_with_alpha']} "
              f"smallq_exact_pairs={dat['smallq_census']['exact_sharp_pairs_smallq']} "
              f"mean_model={dat['smallq_census']['mean_per_p_pair_model_sizeguard']:.5f}")
    print("synthetic:")
    for rec in results["synthetic_validations"]:
        print(" ", rec["label"], "k=", rec["k"], "p=", rec["p"], "M=", rec["M"],
              "divides=", rec["divides_4p_minus_k"], "sharp=", rec["CompositeSharp_direct"],
              "naive=", rec["naive_ord_r_divides"], rec["details"])


if __name__ == "__main__":
    main()
