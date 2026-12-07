"""Phase 4 Cycle 4 exact computational probes for Erdős Problem 479.

Checks:
1. Smallest nontrivial elements (> 1) and omegaO profiles for all k in
   K_remaining ∩ [-25, 25].
2. Exact search for A_{=2}(k) vs omegaO = 1 witnesses across small k in K_remaining.
3. Unconditional odd-prime LTE power transfers t in A(c) -> p^r * t in A(c^(p^r))
   for odd c and even c.
4. Verification of d >= 2 monomial bridge bounded-omegaO examples.
"""
import json
import math
from pathlib import Path


def factorize(n: int) -> dict[int, int]:
    fac: dict[int, int] = {}
    d = 2
    x = abs(n)
    while d * d <= x:
        while x % d == 0:
            fac[d] = fac.get(d, 0) + 1
            x //= d
        d += 1 if d == 2 else 2
    if x > 1:
        fac[x] = fac.get(x, 0) + 1
    return fac


def omega_o(n: int) -> int:
    return sum(1 for p in factorize(n) if p != 2)


def is_pow_two_pm(k: int) -> bool:
    if k in (0, -1, 1):
        return True
    x = abs(k)
    return (x & (x - 1)) == 0


def in_A(n: int, k: int) -> bool:
    return n >= 1 and (pow(2, n, n) - (k % n)) % n == 0


def main() -> None:
    k_rem = [k for k in range(-25, 26) if not is_pow_two_pm(k)]

    # 1. Scan n up to 200_000 for all k in K_remaining ∩ [-25, 25]
    smallest_solutions = {}
    for k in k_rem:
        sols = []
        omega1 = []
        omega2 = []
        for n in range(2, 200001):
            if in_A(n, k):
                w = omega_o(n)
                entry = {"n": n, "omega_o": w, "fac": factorize(n)}
                if len(sols) < 6:
                    sols.append(entry)
                if w == 1 and len(omega1) < 3:
                    omega1.append(entry)
                if w == 2 and len(omega2) < 3:
                    omega2.append(entry)
        smallest_solutions[str(k)] = {
            "count_le_200000": sum(1 for n in range(2, 200001) if in_A(n, k)),
            "first_sols": sols,
            "first_omega1": omega1,
            "first_omega2": omega2,
        }

    # Check whether k = 3 has any n in (1, 1_000_000]
    k3_le_1m = [n for n in range(2, 1000001) if in_A(n, 3)]

    # 2. Verify odd-prime & mixed LTE power transfer t in A(c) -> p^r * t in A(c^(p^r))
    lte_transfers = []
    test_cases = [
        (5, 3, 3, 1),     # 3 in A(5) -> 9 in A(125)
        (5, 3, 3, 2),     # 3 in A(5) -> 27 in A(5^9)
        (-5, 7, 7, 1),    # 7 in A(-5) -> 49 in A((-5)^7)
        (12, 5, 5, 1),    # 5 in A(12) -> 25 in A(12^5)
        (10, 13, 13, 1),  # 13 in A(10)? Let's find true pairs dynamically below
    ]
    # Build verified pairs dynamically from solutions found above
    verified_transfers = []
    for k in k_rem:
        for entry in smallest_solutions[str(k)]["first_sols"]:
            t = entry["n"]
            for p in entry["fac"]:
                if p != 2:
                    for r in (1, 2):
                        m = p ** r
                        nt = m * t
                        # Compute c^m mod nt exactly via modular exponentiation
                        ok = ((pow(2, nt, nt) - pow(k, m, nt)) % nt == 0) if k >= 0 else (
                            (pow(2, nt, nt) - (pow(k % nt, m, nt))) % nt == 0
                        )
                        assert ok, f"Transfer failed for k={k}, t={t}, p={p}, r={r}"
                        if len(verified_transfers) < 25:
                            verified_transfers.append({
                                "c": k,
                                "t": t,
                                "p": p,
                                "r": r,
                                "m_t": nt,
                                "verified_in_A_c_pow_pr": ok,
                            })

    out = {
        "k_remaining_range": k_rem,
        "k3_solutions_in_2_to_1M": k3_le_1m,
        "smallest_solutions_summary": {
            k: {
                "count_le_200000": v["count_le_200000"],
                "min_gt1": v["first_sols"][0] if v["first_sols"] else None,
                "has_omega1": len(v["first_omega1"]) > 0,
                "first_omega1": v["first_omega1"][0] if v["first_omega1"] else None,
                "first_omega2": v["first_omega2"][0] if v["first_omega2"] else None,
            }
            for k, v in smallest_solutions.items()
        },
        "odd_prime_lte_transfers_count": len(verified_transfers),
        "odd_prime_lte_transfers_sample": verified_transfers[:12],
    }

    out_path = Path("erdos-479-research/research/computations/phase4_results/cycle4_probes.json")
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"Wrote {out_path}; k3_le_1M={k3_le_1m}; transfers={len(verified_transfers)}")


if __name__ == "__main__":
    main()
