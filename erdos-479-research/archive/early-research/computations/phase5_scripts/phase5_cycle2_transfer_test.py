#!/usr/bin/env python3
"""Verify generalized mixed power transfer:
If t in A(c), m > 0, (2|m -> Even c), and for every odd prime p | m:
  p | 2^t - c   OR   (ord_p(2) | m * t  and  ord_p(c) | m)  -- test exact scope!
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
    if m <= 1 or math.gcd(a, m) != 1:
        return 0
    fac_m = factorize(m)
    phi = m
    for p in fac_m:
        phi = (phi // p) * (p - 1)
    d = phi
    for p in factorize(phi):
        while d % p == 0 and pow(a, d // p, m) == 1:
            d //= p
    return d


def in_A(n: int, k: int) -> bool:
    return n >= 1 and (pow(2, n, n) - (k % n)) % n == 0


def main() -> None:
    # Test 1: Does p | 2^t - c (without p | t or p-1 | m) always lift t in A(c) to m*t in A(c^m)?
    new_branch_examples = []
    for c in range(-20, 21):
        for t in range(1, 30):
            if not in_A(t, c):
                continue
            val = (1 << t) - c
            if val == 0:
                continue
            for p in factorize(val):
                if p == 2:
                    continue
                for r in (1, 2):
                    m = p ** r
                    if c % 2 != 0 or m % 2 != 0:
                        # odd m = p^r
                        nt = m * t
                        cm_mod = pow(c % nt, m, nt) if c >= 0 else ((-1) ** (m % 2) * pow((-c) % nt, m, nt)) % nt
                        ok = pow(2, nt, nt) == cm_mod
                        assert ok, f"Failed for c={c}, t={t}, p={p}, r={r}"
                        if t % p != 0 and m % (p - 1) != 0 and len(new_branch_examples) < 30:
                            new_branch_examples.append({
                                "c": c, "t": t, "p": p, "r": r, "m_t": nt,
                                "p_dvd_t": False, "p_sub_1_dvd_m": False, "p_dvd_2t_sub_c": True,
                                "verified": True,
                            })

    # Test 2: Check ord_p(2) | m*t and ord_p(c) | m vs p-1 | m when p nmid t, p nmid 2^t-c!
    # Wait: if b = v_p(t) >= 1, then t in A(c) already implies p | 2^t - c!
    # So the only time Branch 2 is needed is b = 0 (p nmid t, and p nmid 2^t - c).
    # For b = 0, m = p^e * u_m (p nmid u_m), we need p^e | 2^{m*t} - c^m.
    # If ord_p(2) | u_m * t and ord_p(c) | u_m (with p nmid c):
    # by LTE / lifting ord_{p^e}(a) | p^{e-1} * ord_p(a),
    # 2^{u_m * t} ≡ 1 (mod p) => 2^{p^{e-1} * u_m * t} ≡ 1 (mod p^e) => 2^{m*t} ≡ 1 (mod p^e)!
    # AND c^{u_m} ≡ 1 (mod p) => c^{p^{e-1} * u_m} ≡ 1 (mod p^e) => c^m ≡ 1 (mod p^e)!
    # WAIT: Notice we only needed p^{e-1} * ord_p(2) | m * t, i.e., ord_p(2) | (m / p) * t!
    #Wait: even better, since p^e | m, m = p^e * u_m => p^{e-1} * ord_p(2) | p^e * u_m * t iff ord_p(2) | p * u_m * t? Wait: ord_p(2) | p - 1, so gcd(ord_p(2), p) = 1!
    # Thus ord_p(2) | p * u_m * t iff ord_p(2) | u_m * t iff ord_p(2) | m * t!!
    # AND ord_p(c) | m (with p nmid c) iff ord_p(c) | u_m => c^{u_m} ≡ 1 (mod p) => c^{p^e * u_m} ≡ 1 (mod p^e) (actually mod p^{e+1}!)!
    # WAIT A SECOND! IS (ord_p(2) | m*t ∧ ord_p(c) | m ∧ p nmid c) ALWAYS SUFFICIENT FOR p^{e+b} | 2^{mt} - c^m?!
    # Check b >= 1: if b >= 1, p | t => p | 2^t - c already! So when b=0, we only need p^e | 2^{mt} - c^m!
    # Let's test this in Python across thousands of (c, m, t) triples!
    ord_branch_examples = []
    for c in range(-15, 16):
        if c == 0:
            continue
        for t in range(1, 20):
            if not in_A(t, c):
                continue
            for m in range(2, 50):
                if m % 2 == 0 and c % 2 != 0:
                    continue
                fm = factorize(m)
                ok_cond = True
                used_relaxed_ord = False
                for p in fm:
                    if p == 2:
                        continue
                    if ((1 << t) - c) % p == 0:
                        continue
                    if c % p == 0:
                        ok_cond = False
                        break
                    d2 = ord_mod(2, p)
                    dc = ord_mod(c % p, p)
                    if (m * t) % d2 == 0 and m % dc == 0:
                        if m % (p - 1) != 0:
                            used_relaxed_ord = True
                    else:
                        ok_cond = False
                        break
                if ok_cond:
                    nt = m * t
                    assert (pow(2, nt, nt) - pow(c, m, nt)) % nt == 0, f"Failed c={c}, m={m}, t={t}"
                    if used_relaxed_ord and len(ord_branch_examples) < 25:
                        ord_branch_examples.append({
                            "c": c, "t": t, "m": m, "m_t": nt, "verified": True
                        })

    out = {
        "new_branch_2t_sub_c_count": len(new_branch_examples),
        "new_branch_2t_sub_c_sample": new_branch_examples[:12],
        "relaxed_ord_branch_count": len(ord_branch_examples),
        "relaxed_ord_branch_sample": ord_branch_examples[:12],
    }
    Path("erdos-479-research/research/computations/phase5_results/cycle2_transfer_test.json").write_text(
        json.dumps(out, indent=2), encoding="utf-8"
    )
    print(f"2^t-c branch examples={len(new_branch_examples)}; relaxed ord branch examples={len(ord_branch_examples)}")
    print("Sample 2^t-c:", new_branch_examples[:4])
    print("Sample relaxed ord:", ord_branch_examples[:4])


if __name__ == "__main__":
    main()
