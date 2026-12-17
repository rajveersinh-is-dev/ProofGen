#!/usr/bin/env python3
"""Phase 29 (S3): mechanism hunts outside the HD' framework.

Hunt A -- coherent pools at k = 18 (Phase 14 criterion, exact form):
  pool candidates for an exponent E are the odd primes p <= 10^6 with
  2^E == 18 (mod p) (equivalently p | 2^E - 18).  A non-empty subset S
  is coherent iff, with L = lcm_{p in S} (p - 1), prod(S) == E (mod L).
  (Phase 14 / Phase14CoherentPool.lean: any common multiple L works iff
  the congruence holds modulo L_S = lcm(p-1), since L_S divides every
  common multiple.)  Every coherent hit is validated exactly by
  pow(2, n, n) == 18 % n for n = prod(S); a failure aborts the run.

  HEADLINE (as specified): even E only, 2 <= E <= 200.
  SUPPLEMENT (labelled, parity-compatible range): odd E, 1 <= E <= 199,
  same prime bound and same enumeration.  The supplement exists because
  the headline range is parity-vacuous (see PHASE29_MECHANISMS.md):
  prod(S) is odd, E is even, and L is even for every non-empty S of odd
  primes, so prod(S) == E (mod L) is impossible.  The enumeration is
  nevertheless run in full for both parities (subsets are actually
  tested), so the "none" verdict for even E is a computation, backed by
  the one-line parity argument.

Hunt B -- self-log prime frequency, base 4, even k in {18, 36, 6, 10}:
  For each odd prime p <= 10^6 let d_p = ord_p(4).  p is admissible for
  k iff ord_p(k) == d_p (equivalently k lies in <4> mod p and the
  discrete log a_p with 4^{a_p} == k (mod p), 0 <= a_p < d_p, satisfies
  gcd(a_p, d_p) == 1).  a_p is computed by Pohlig-Hellman over the
  factorisation of d_p (baby-step tables for the prime-order subgroups
  are built once per p and shared across the four k), and every a_p is
  verified by pow(4, a_p, p) == k % p (assertion; abort on failure).
  We count, per k and at checkpoints X: admissible p, those with a_p
  prime, those with a_p prime > 2, and the *verified* self-log cases
  a_p prime > 2 with pow(4, p, a_p) == k % a_p (i.e. a_p | 4^p - k),
  for which n = 2*p*a_p is additionally validated by
  pow(2, n, n) == k % n (Phase 11 selfLog_two_mul_mem_A hypotheses:
  a_p prime > 2, a_p < p since a_p < d_p <= p-1, 4^{a_p} == k (mod p),
  a_p | 4^p - k).

Standard library only; deterministic.  Runtime target < 15 minutes.
Output: phase29_pools_selflog.json next to this script.
This is a finite computation only; it proves nothing about infinitude.
"""

import bisect
import json
import math
import time
from collections import Counter
from pathlib import Path

XMAX = 1_000_000
E_MAX_A = 200
HUNT_B_KS = [18, 36, 6, 10]
CHECKPOINTS = [1000, 10000, 50000, 100000, 200000, 500000, 1000000]
# Phase 17 / Phase 20 reported admissible counts at X = 10^6 (base 4).
EXPECTED_ADM = {18: 15296, 36: 31267, 10: 17139}  # k=6 was not in those tracks
POOL_ENUM_CAP = 20  # subsets not enumerated above this candidate-pool size

OUT = Path(__file__).with_name("phase29_pools_selflog.json")


# ---------------------------------------------------------------------------
# Sieves
# ---------------------------------------------------------------------------

def sieve_primes(n: int) -> list[int]:
    flags = bytearray(b"\x01") * (n + 1)
    flags[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if flags[i]:
            flags[i * i:n + 1:i] = b"\x00" * ((n - i * i) // i + 1)
    return [i for i in range(n + 1) if flags[i]]


def spf_sieve(n: int) -> list[int]:
    spf = list(range(n + 1))
    for i in range(2, math.isqrt(n) + 1):
        if spf[i] == i:
            for j in range(i * i, n + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


# ---------------------------------------------------------------------------
# Hunt A -- coherent pools at k = 18
# ---------------------------------------------------------------------------

def lcm(a: int, b: int) -> int:
    return a // math.gcd(a, b) * b


def hunt_a(primes_odd: list[int], parity: str) -> dict:
    """Enumerate candidate pools and coherent subsets for one parity of E."""
    if parity == "even":
        e_values = list(range(2, E_MAX_A + 1, 2))
    else:
        e_values = list(range(1, E_MAX_A, 2))  # odd E <= 199 <= 200

    per_e = []
    all_hits: list[dict] = []
    pool_counter: Counter = Counter()
    max_pool_size = 0
    max_pool_record = None
    overflow_e: list[int] = []

    for E in e_values:
        cand = [p for p in primes_odd if pow(2, E, p) == 18 % p]
        pool_counter[len(cand)] += 1
        if len(cand) > max_pool_size:
            max_pool_size = len(cand)
            max_pool_record = {"E": E, "candidate_pool": cand}
        hits: list[dict] = []
        subsets_tested = 0
        if len(cand) > POOL_ENUM_CAP:
            overflow_e.append(E)
        else:
            # Depth-first include/exclude enumeration (Phase 14/15 style),
            # maintaining running product and running lcm of (p - 1).
            def rec(idx: int, prod: int, L: int, chosen: list[int]) -> None:
                nonlocal subsets_tested
                if idx == len(cand):
                    if chosen:
                        subsets_tested += 1
                        if prod % L == E % L:
                            n = prod
                            if pow(2, n, n) != 18 % n:
                                raise SystemExit(
                                    f"Hunt A validation failure E={E} S={chosen}")
                            hits.append({"E": E, "S": list(chosen), "n": n,
                                         "size": len(chosen), "validated": True})
                    return
                rec(idx + 1, prod, L, chosen)
                p = cand[idx]
                chosen.append(p)
                rec(idx + 1, prod * p, lcm(L, p - 1), chosen)
                chosen.pop()

            rec(0, 1, 1, [])
        all_hits.extend(hits)
        per_e.append({"E": E, "candidate_pool_prime_bound": XMAX,
                      "candidate_pool": cand, "pool_size": len(cand),
                      "subsets_tested": subsets_tested,
                      "coherent_hits": hits,
                      "enumerated": E not in overflow_e})

    max_size = max((h["size"] for h in all_hits), default=0)
    max_size_records = [h for h in all_hits if h["size"] == max_size] if all_hits else []
    return {
        "parity": parity,
        "E_range": [e_values[0], e_values[-1]],
        "E_count": len(e_values),
        "prime_bound": XMAX,
        "candidate_definition": "odd primes p <= 10^6 with pow(2,E,p) == 18 % p",
        "pool_size_distribution": {str(s): pool_counter[s] for s in sorted(pool_counter)},
        "max_candidate_pool_size": max_pool_size,
        "max_candidate_pool_record": max_pool_record,
        "pool_overflow_E_over_cap": overflow_e,
        "pool_enum_cap": POOL_ENUM_CAP,
        "total_subsets_tested": sum(r["subsets_tested"] for r in per_e),
        "max_coherent_size": max_size,
        "any_size_ge_4": any(h["size"] >= 4 for h in all_hits),
        "coherent_records": all_hits,
        "max_size_records": max_size_records,
        "distinct_validated_n": sorted({h["n"] for h in all_hits}),
        "per_E": per_e,
    }


# ---------------------------------------------------------------------------
# Hunt B -- Pohlig-Hellman discrete logs base 4
# ---------------------------------------------------------------------------

def factorize(n: int, spf: list[int]) -> dict[int, int]:
    f: dict[int, int] = {}
    while n > 1:
        q = spf[n]
        while n % q == 0:
            n //= q
            f[q] = f.get(q, 0) + 1
    return f


def order_mod(a: int, p: int, fac_pm1: dict[int, int]) -> int:
    o = p - 1
    for q, e in fac_pm1.items():
        for _ in range(e):
            if pow(a, o // q, p) == 1:
                o //= q
            else:
                break
    return o


def dlog_prime_order(gamma: int, target: int, q: int, baby: dict[int, int],
                     m: int, inv_step: int, p: int) -> int:
    """Solve gamma^x == target (mod p) for x in [0, q); gamma has order q."""
    cur = target
    for i in range(m + 1):
        j = baby.get(cur)
        if j is not None:
            x = i * m + j
            if pow(gamma, x, p) == target:
                return x % q
        cur = cur * inv_step % p
    raise SystemExit(f"Hunt B inner dlog failed gamma={gamma} q={q} p={p}")


def build_ph_data(p: int, d: int, fac_d: dict[int, int]) -> list[dict]:
    """Per-prime-power Pohlig-Hellman data for base 4 mod p (shared over k)."""
    data = []
    for q, e in sorted(fac_d.items()):
        Q = q ** e
        g1 = pow(4, d // Q, p)          # order Q
        gamma = pow(g1, Q // q, p)      # order q
        m = math.isqrt(q - 1) + 1       # ceil(sqrt(q))
        baby: dict[int, int] = {}
        cur = 1
        for j in range(m):
            baby.setdefault(cur, j)
            cur = cur * gamma % p
        inv_step = pow(pow(gamma, m, p), -1, p)
        data.append({"q": q, "e": e, "Q": Q, "g1": g1, "gamma": gamma,
                     "baby": baby, "m": m, "inv_step": inv_step})
    return data


def pohlig_hellman(h: int, p: int, d: int, ph_data: list[dict]) -> int:
    """Return a in [0, d) with 4^a == h (mod p); assumes h in <4>."""
    if d == 1:
        return 0
    result = 0
    modulus = 1
    for comp in ph_data:
        q, Q, g1 = comp["q"], comp["Q"], comp["g1"]
        h1 = pow(h, d // Q, p)          # in subgroup of order Q
        residual = h1
        b_i = g1                        # g1^{q^i}
        q_pow = 1                       # q^i
        x_comp = 0
        for _i in range(comp["e"]):
            t = pow(residual, Q // (q_pow * q), p)   # == gamma^{x_i}
            x_i = dlog_prime_order(comp["gamma"], t, q, comp["baby"],
                                   comp["m"], comp["inv_step"], p)
            x_comp += x_i * q_pow
            residual = residual * pow(b_i, -x_i, p) % p
            b_i = pow(b_i, q, p)
            q_pow *= q
        if pow(g1, x_comp, p) != h1:
            raise SystemExit(f"Hunt B PH component self-check failed p={p} Q={Q}")
        # CRT merge: result + modulus * t == x_comp (mod Q)
        t_merge = ((x_comp - result) * pow(modulus % Q, -1, Q)) % Q
        result += modulus * t_merge
        modulus *= Q
    return result % d


def hunt_b(primes: list[int], is_prime: bytearray, spf: list[int],
           pi_at: dict[int, int], t0: float) -> dict:
    counters = {k: {"adm": 0, "a_prime": 0, "a_gt2_prime": 0,
                    "a_eq_2": 0, "verified": 0} for k in HUNT_B_KS}
    verified_records = {k: [] for k in HUNT_B_KS}
    snapshots = {k: [] for k in HUNT_B_KS}
    cp_idx = 0

    def snapshot(X: int) -> None:
        for k in HUNT_B_KS:
            c = counters[k]
            pi_x = pi_at[X]
            snapshots[k].append({
                "X": X, "pi_X": pi_x,
                "adm_count": c["adm"], "a_prime_count": c["a_prime"],
                "a_prime_gt2_count": c["a_gt2_prime"], "a_eq_2_count": c["a_eq_2"],
                "verified_selflog_count": c["verified"],
                "adm_over_pi": c["adm"] / pi_x,
                "a_prime_over_pi": c["a_prime"] / pi_x,
                "verified_over_pi": c["verified"] / pi_x,
                "a_prime_over_adm": (c["a_prime"] / c["adm"]) if c["adm"] else None,
                "verified_over_adm": (c["verified"] / c["adm"]) if c["adm"] else None,
                "verified_over_a_prime_gt2": (
                    c["verified"] / c["a_gt2_prime"]) if c["a_gt2_prime"] else None,
            })

    odd_primes = [p for p in primes if p != 2]
    for p in odd_primes:
        while cp_idx < len(CHECKPOINTS) and p > CHECKPOINTS[cp_idx]:
            snapshot(CHECKPOINTS[cp_idx])
            cp_idx += 1
        fac_pm1 = factorize(p - 1, spf)
        d4 = order_mod(4, p, fac_pm1)
        adm_ks = []
        for k in HUNT_B_KS:
            if k % p == 0:
                continue
            if order_mod(k, p, fac_pm1) == d4:
                adm_ks.append(k)
        if not adm_ks:
            continue
        fac_d4 = factorize(d4, spf) if d4 > 1 else {}
        ph_data = build_ph_data(p, d4, fac_d4) if d4 > 1 else []
        for k in adm_ks:
            a = pohlig_hellman(k % p, p, d4, ph_data)
            # Exact verification of every discrete log (abort on failure).
            assert pow(4, a, p) == k % p, f"dlog wrong k={k} p={p} a={a}"
            assert math.gcd(a, d4) == 1, f"gcd != 1 k={k} p={p} a={a} d={d4}"
            c = counters[k]
            c["adm"] += 1
            a_is_prime = a >= 2 and bool(is_prime[a])
            if a == 2:
                c["a_eq_2"] += 1
            if a_is_prime:
                c["a_prime"] += 1
            if a_is_prime and a > 2:
                c["a_gt2_prime"] += 1
                assert a < p
                if pow(4, p, a) == k % a:
                    n = 2 * p * a
                    if pow(2, n, n) != k % n:
                        raise SystemExit(
                            f"Hunt B self-log validation failure k={k} p={p} a={a}")
                    c["verified"] += 1
                    verified_records[k].append(
                        {"k": k, "p": p, "a": a, "d": d4, "n": n, "validated": True})
    while cp_idx < len(CHECKPOINTS):
        snapshot(CHECKPOINTS[cp_idx])
        cp_idx += 1

    per_k = {}
    for k in HUNT_B_KS:
        c = counters[k]
        exp = EXPECTED_ADM.get(k)
        per_k[str(k)] = {
            "k": k, "base": 4,
            "expected_adm_phase17_20_at_1e6": exp,
            "adm_count_at_1e6": c["adm"],
            "count_match_expected": (c["adm"] == exp) if exp is not None else None,
            "a_prime_count_at_1e6": c["a_prime"],
            "a_prime_gt2_count_at_1e6": c["a_gt2_prime"],
            "a_eq_2_count_at_1e6": c["a_eq_2"],
            "a_prime_gt2_not_verified_count": c["a_gt2_prime"] - c["verified"],
            "verified_selflog_count_at_1e6": c["verified"],
            "verified_selflog_records": verified_records[k],
            "checkpoints": snapshots[k],
        }
    return per_k


# ---------------------------------------------------------------------------

def main() -> int:
    t0 = time.time()
    primes = sieve_primes(XMAX)
    primes_odd = [p for p in primes if p != 2]
    is_prime = bytearray(b"\x00") * (XMAX + 1)
    for p in primes:
        is_prime[p] = 1
    pi_at = {X: bisect.bisect_right(primes, X) for X in CHECKPOINTS}
    print(f"sieve done: pi(10^6)={len(primes)} ({time.time()-t0:.1f}s)", flush=True)

    print("Hunt A (even E, headline spec)...", flush=True)
    hunt_a_even = hunt_a(primes_odd, "even")
    print(f"  even: max_coherent={hunt_a_even['max_coherent_size']} "
          f"max_pool={hunt_a_even['max_candidate_pool_size']} "
          f"subsets={hunt_a_even['total_subsets_tested']} "
          f"({time.time()-t0:.1f}s)", flush=True)
    print("Hunt A (odd E, labelled supplement)...", flush=True)
    hunt_a_odd = hunt_a(primes_odd, "odd")
    print(f"  odd: max_coherent={hunt_a_odd['max_coherent_size']} "
          f"max_pool={hunt_a_odd['max_candidate_pool_size']} "
          f"subsets={hunt_a_odd['total_subsets_tested']} "
          f"({time.time()-t0:.1f}s)", flush=True)

    print("Hunt B sieve (spf)...", flush=True)
    spf = spf_sieve(XMAX)
    print("Hunt B (Pohlig-Hellman discrete logs)...", flush=True)
    hunt_b_per_k = hunt_b(primes, is_prime, spf, pi_at, t0)
    for k in HUNT_B_KS:
        r = hunt_b_per_k[str(k)]
        print(f"  k={k}: adm={r['adm_count_at_1e6']} "
              f"a_prime={r['a_prime_count_at_1e6']} "
              f"verified={r['verified_selflog_count_at_1e6']} "
              f"match={r['count_match_expected']} ({time.time()-t0:.1f}s)",
              flush=True)

    payload = {
        "probe": "phase29_pools_selflog",
        "description": (
            "Phase 29 (S3) two mechanism hunts outside HD': (A) coherent "
            "pools at k=18 under the exact Phase 14 criterion, even "
            "E<=200 headline with odd-E labelled supplement, candidate "
            "primes p<=10^6 dividing 2^E-18; (B) self-log prime frequency "
            "for base-4 admissible p<=10^6, k in {18,36,6,10}, with "
            "Pohlig-Hellman discrete logs and exact a_p | 4^p-k checks."),
        "runtime_seconds": round(time.time() - t0, 2),
        "pi_at_checkpoints": {str(x): pi_at[x] for x in CHECKPOINTS},
        "huntA_even_headline": hunt_a_even,
        "huntA_odd_supplement": hunt_a_odd,
        "huntA_parity_obstruction": (
            "For every non-empty S of odd primes, L (any common multiple "
            "of the p-1, or lcm of them) is even and prod(S) is odd; "
            "hence prod(S) == E (mod L) forces E odd.  An even-E coherent "
            "pool is therefore impossible for every k, every E and every "
            "prime bound -- the even-E hunt is vacuous before enumeration "
            "(enumeration was still run in full and found 0 hits)."),
        "huntB_per_k": hunt_b_per_k,
        "expected_adm_phase17_20": {str(k): v for k, v in EXPECTED_ADM.items()},
        "scope": (
            "Finite computation only. Hunt A restricts candidate primes "
            "to p<=10^6 (large prime divisors >10^6 of 2^E-18 are excluded "
            "by design of this hunt; Phase 15 treated full factorisations "
            "for E<=500). Hunt B covers p<=10^6 only. Neither hunt proves "
            "or disproves infinitude of A(k) for any k."),
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
    print(f"JSON written to {OUT} (total {payload['runtime_seconds']}s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
