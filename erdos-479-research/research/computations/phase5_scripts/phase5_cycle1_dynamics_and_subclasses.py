#!/usr/bin/env python3
"""Phase 5 Cycle 1b: Dynamical orbits x -> 2^x mod M, two-prime congruence classes,
and boundary checks on Phase 4 multiplicity claims.
"""
import json
import math
from pathlib import Path


def factorize(n: int) -> dict[int, int]:
    fac: dict[int, int] = {}
    x = abs(n)
    d = 2
    while d * d <= x:
        while x % d == 0:
            fac[d] = fac.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        fac[x] = fac.get(x, 0) + 1
    return fac


def ord_mod(a: int, m: int) -> int:
    if math.gcd(a, m) != 1:
        return 0
    x = a % m
    k = 1
    while x != 1:
        x = (x * a) % m
        k += 1
    return k


def main() -> None:
    # 1. Analyze residue classes for small two-prime witnesses in k ≡ 1, 3 (mod 6)
    # Specifically, for odd primes p != q, when is p*q ∈ A(k)?
    # iff 2^{p} ≡ k (mod q) AND 2^{q} ≡ k (mod p)!
    # By CRT, this defines a SINGLE residue class k ≡ k_{p,q} (mod p*q)!
    # Wait! p*q ∈ A(k) iff k ≡ 2^q (mod p) AND k ≡ 2^p (mod q)!
    # Let's check for small odd prime pairs (p, q): what is the unique residue class mod p*q,
    # and does that cover k ≡ 1, 3 (mod 6) where |2-k| = r^m?
    pair_classes = []
    small_odd_primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
    for i, p in enumerate(small_odd_primes):
        for q in small_odd_primes[i + 1 :]:
            rp = pow(2, q, p)
            rq = pow(2, p, q)
            # CRT for k ≡ rp (mod p), k ≡ rq (mod q)
            inv = pow(p, -1, q)
            t = ((rq - rp) * inv) % q
            k0 = (rp + p * t) % (p * q)
            pair_classes.append({
                "p": p,
                "q": q,
                "pq": p * q,
                "k_mod_pq": k0,
                "k_mod_p": rp,
                "k_mod_q": rq,
            })

    # 2. Check the dynamical map f(x) = 2^x mod M for odd M and see fixed points / cycles
    # Note: 2^x mod M only depends on x mod ord_M(2) when gcd(2, M) = 1.
    # For n ∈ A(k) with odd M | n, n | 2^n - k means n mod M = 0 and 2^n ≡ k (mod M).
    # What if we iterate n_{t+1} = 2^{n_t} - k + ...? Or check fixed points of x -> 2^x mod M?
    dyn_fixed = []
    for M in range(3, 200, 2):
        if M % 2 == 1:
            d = ord_mod(2, M)
            # Check residues x mod lcm(M, d) with 2^x - x ≡ k (mod M)? No, for fixed k,
            # x ∈ A(k) needs x | 2^x - k, i.e., 2^x ≡ k (mod x).
            # Check how many x in [1, lcm(M, d)] satisfy M | x and 2^x ≡ k (mod M) for k = 3, 5, 7.
            L = math.lcm(M, d)
            if L <= 20000:
                hits_k3 = [x for x in range(0, L, M) if pow(2, x, M) == 3 % M]
                if hits_k3:
                    dyn_fixed.append({
                        "M": M,
                        "ord_M_2": d,
                        "lcm_M_d": L,
                        "num_hits_k3": len(hits_k3),
                        "first_hit_k3": hits_k3[0],
                    })

    # 3. Check covering-like union of two-prime CRT classes mod L!
    # Wait: if k ≡ 1 or 3 (mod 6), we know A(k) has at least 1 solution > 1 (p | 2-k unless k=3).
    # When is p*q ∈ A(k) with p*q != |2-k|? Whenever k ≡ k_{p,q} (mod p*q) AND p*q != |2-k|!
    # Even better: what about prime-power solutions p^2 ∈ A(k) or 2^a * p^e ∈ A(k)?
    # For k ≡ 1, 3 (mod 6), v_2(k) = 0, so a = 0.
    # Check small solutions in [2, 1_000_000] for k in [-50, 50] with |2-k| = p^m:
    # specifically check which k in [-100, 100] with |2-k|=p^m (m>=2) had NO second solution <=1M!
    c1 = json.loads(Path("erdos-479-research/research/computations/phase5_results/cycle1_probes.json").read_text())
    prime_pow_gaps = []
    for g in c1["gap_cases_1M"]:
        if len(g["sols_le_1M"]) <= 1:
            prime_pow_gaps.append(g)

    out = {
        "num_pair_classes": len(pair_classes),
        "sample_pair_classes": pair_classes[:15],
        "dyn_k3_hits_count": len(dyn_fixed),
        "dyn_k3_sample": dyn_fixed[:15],
        "single_sol_gaps_in_1M": prime_pow_gaps,
    }
    out_path = Path("erdos-479-research/research/computations/phase5_results/cycle1_dynamics_subclasses.json")
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Wrote {out_path}; single_sol_gaps_in_1M count={len(prime_pow_gaps)}")
    for g in prime_pow_gaps:
        print(f"  k={g['k']}, |2-k|={g['abs_2_minus_k']} ({g['fac_2_minus_k']}), sols={g['sols_le_1M']}")


if __name__ == "__main__":
    main()
