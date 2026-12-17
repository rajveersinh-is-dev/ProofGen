#!/usr/bin/env python3
"""Phase224TruthGate: exact census for OffDiagChiSqHyp222 / EqualValuePairHyp222.

EVIDENCE ONLY -- no proof claim.  All counts, chi^2 values and pair counts are
exact (int / fractions.Fraction).  Floats are used only for the displayed
target scales X*sqrt(X)/(log X)^k and for ratios against them.

Definitions (Phase221DyadicCS / Phase222ChiSq / Phase222Shortcut / Phase221MediumL):
  AP(X,l,a)  = {p <= X prime : 2l | p-1, p not | a}
               (exception-set effect is 0 for a in {4,6}, l>=3: E4' gives
                p in {2,l} and Ek' gives p in {2,l} u pf(k)={2,3,l}
                (KUM_C sec.0); such p are not 1 mod 2l).
  z_p        = canonical least-primitive-root character value: with g0(p) the
               least primitive root mod p, t_p = dlog_{g0(p)}(a) mod 2l.
               Computed by the quotient method (M2, KUM_C T6): eta =
               g0^((p-1)/(2l)) mod p, find t<2l with eta^t = a^((p-1)/(2l)),
               cross-checked against a full brute-force dlog table.
  N_v        = #{p in AP : t_p = v}, v in Z/(2l)  (the mu_{2l} classes)
  chi2_l     = sum_v (N_v - N/(2l))^2                      [= EP - N^2/(2l)]
  EP_l       = sum_v N_v^2 = #{(p,p') ordered : z_p = z_{p'}}
  offEq_l    = EP_l - N = #{p != p' : z_p = z_{p'}}        (offDiagPairs221)
  harm_l     = N(N-1)/(2l)                                 (harm222)
  diag_l     = N(2l-1)/(2l)                                (diagChiSq222)
  off_l      = chi2_l - diag_l = offEq_l - harm_l          (offDiagChiSq222)
  eqW_l      = 2l * offEq_l   (summand of EqualValuePairHyp222)

Named hypotheses tested:
  OffDiagChiSqHyp222 (a=4 and a=k separately, full levelRange169):
      |sum_l off_l| <= C * X*sqrt(X)/(log X)^6
  EqualValuePairHyp222 A (both a together, mediumRange221 only):
      sum_{l in medium} 2l*offEq_l^{(4)} + 2l*offEq_l^{(k)}
          <= C * X^2/(log X)^(A+1),   used downstream with A >= 4.

Primary census: X in {100,300,1000}, l in {3,5,7,11,13,17} with
l <= sqrt(X)*log(X), for a=4 and for a=6 (a=6 is the representative k=6
family; the a=4 family is the other conjunct of both hypotheses).
Supplementary: literal full-levelRange off sums, and the literal
mediumRange (empty at these X, so the literal EqualValuePairHyp222 sum
is 0 -- vacuous; the truncated equal-value sums are the informative ones).

Run:  uv run python research/phase224/computational/truth_gate.py
Writes truth_gate.json next to this script and prints summary tables.
"""

import json
import math
from fractions import Fraction
from pathlib import Path

XS = [100, 300, 1000]
ELLS_TRUNC = [3, 5, 7, 11, 13, 17]
A_VALUES = [4, 6]  # a=4 conjunct; a=6 representative of the a=k conjunct (k=6)
MAX_X = max(XS)


def sieve_primes(n):
    is_p = bytearray(b"\x01") * (n + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if is_p[i]:
            step = i
            start = i * i
            is_p[start:n + 1:step] = b"\x00" * ((n - start) // step + 1)
    return [i for i in range(n + 1) if is_p[i]]


def prime_factors(n):
    """Distinct prime factors of n>0 by trial division (n <= 1000 here)."""
    out = []
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            out.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        out.append(m)
    return out


def least_primitive_root(p):
    if p == 2:
        return 1
    facs = prime_factors(p - 1)
    g = 2
    while True:
        if all(pow(g, (p - 1) // q, p) != 1 for q in facs):
            return g
        g += 1


PRIMES = sieve_primes(MAX_X)
G0 = {p: least_primitive_root(p) for p in PRIMES}
# Full discrete-log tables (independent cross-check of the quotient method).
DLOG = {p: {pow(G0[p], e, p): e for e in range(p - 1)} for p in PRIMES if p > 2}


def residue_index(p, ell, a):
    """t_p = dlog_{g0(p)}(a) mod 2ell, via the quotient subgroup (exact)."""
    m = (p - 1) // (2 * ell)
    eta = pow(G0[p], m, p)
    target = pow(a % p, m, p)
    val = 1
    for t in range(2 * ell):
        if val == target:
            # cross-check against the full dlog table
            assert DLOG[p][a % p] % (2 * ell) == t, (p, ell, a)
            return t
        val = val * eta % p
    raise AssertionError(f"no residue for p={p} ell={ell} a={a}")


def frac_str(f):
    f = Fraction(f)
    return f"{f.numerator}/{f.denominator}"


def level_stats(X, ell, a):
    ap = [p for p in PRIMES if p <= X and (p - 1) % (2 * ell) == 0 and a % p != 0]
    counts = [0] * (2 * ell)
    for p in ap:
        counts[residue_index(p, ell, a)] += 1
    N = len(ap)
    mean = Fraction(N, 2 * ell)
    chi2 = sum((Fraction(c) - mean) ** 2 for c in counts)
    EP = sum(c * c for c in counts)
    off_eq = EP - N
    harm = Fraction(N * (N - 1), 2 * ell)
    diag = Fraction(N * (2 * ell - 1), 2 * ell)
    off = chi2 - diag
    # exact internal identities (Phase221/222)
    assert off == off_eq - harm
    assert chi2 == EP - Fraction(N * N, 2 * ell)
    assert sum(counts) == N
    return {
        "X": X, "ell": ell, "a": a, "N": N,
        "counts_Nv": counts,
        "chi2": frac_str(chi2), "chi2_float": float(chi2),
        "EP_equalPairs_incl_diag": EP,
        "offEq_equalValuePairCount": off_eq,
        "harm": frac_str(harm), "harm_float": float(harm),
        "diag": frac_str(diag), "diag_float": float(diag),
        "offChiSq": frac_str(off), "offChiSq_float": float(off),
        "equalWeighted_2l_offEq": 2 * ell * off_eq,
        "AP_primes": ap,
    }


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def main():
    out = {
        "task": "Phase224TruthGate (Kummer round 6)",
        "evidence_only": True,
        "definitions": {
            "AP": "p<=X prime, 2l|p-1, p not| a (exception sets E4'/Ek' have no effect here, KUM_C sec.0)",
            "character": "least primitive root g0(p), quotient method M2, cross-checked vs full dlog",
            "chi2_l": "sum_v (N_v - N/(2l))^2 = EP - N^2/(2l)",
            "offChiSq_l": "chi2_l - N(2l-1)/(2l) = offEq_l - N(N-1)/(2l)",
            "equalValue_l": "2l * offEq_l where offEq_l = #{p!=p': z_p=z_p'}",
            "OffDiagChiSqHyp222_scale": "X*sqrt(X)/(log X)^6, per a-family, |sum_l off_l| over full levelRange169",
            "EqualValuePairHyp222_scale": "X^2/(log X)^(A+1) over mediumRange221 only, both a; downstream A>=4, tested at A=4 (also A=0..3 recorded)",
        },
        "Ls_truncated": ELLS_TRUNC,
        "a_values": A_VALUES,
        "per_level": [],
        "by_X": {},
        "supplementary_full_levelRange": {},
        "literal_mediumRange": {},
    }

    for X in XS:
        logX = math.log(X)
        sqrtX_logX = math.sqrt(X) * logX
        scale_off = X * math.sqrt(X) / logX ** 6
        ells_used = [l for l in ELLS_TRUNC if l <= sqrtX_logX]
        entry = {
            "X": X, "logX": logX, "sqrtX_logX": sqrtX_logX,
            "ells_used_truncated": ells_used,
            "scale_X_sqrtX_over_log6": scale_off,
            "a": {},
        }
        for a in A_VALUES:
            rows = [level_stats(X, l, a) for l in ells_used]
            out["per_level"].extend(rows)
            sum_off = sum(Fraction(r["offChiSq"]) for r in rows)
            sum_chi2 = sum(Fraction(r["chi2"]) for r in rows)
            sum_eqw = sum(r["equalWeighted_2l_offEq"] for r in rows)
            sum_offeq = sum(r["offEq_equalValuePairCount"] for r in rows)
            sum_abs_off = sum(abs(Fraction(r["offChiSq"])) for r in rows)
            a_entry = {
                "sum_offChiSq_trunc": frac_str(sum_off),
                "sum_offChiSq_trunc_float": float(sum_off),
                "abs_sum_offChiSq_trunc_float": float(abs(sum_off)),
                "ratio_abs_sum_off_to_scale": float(abs(sum_off)) / scale_off,
                "sum_abs_offChiSq_trunc_float": float(sum_abs_off),
                "ratio_sum_abs_off_to_scale": float(sum_abs_off) / scale_off,
                "sum_chi2_trunc": frac_str(sum_chi2),
                "sum_chi2_trunc_float": float(sum_chi2),
                "ratio_sum_chi2_to_scale": float(sum_chi2) / scale_off,
                # structural normalisations: a=4 support obstruction predicts
                # ratio ~ const * sqrt(X)*(log X)^4; an unbiased a=k family
                # predicts chi2 ratio ~ const * (log X)^5/sqrt(X)
                "ratio_abs_sum_off_div_sqrtX_log4": (
                    float(abs(sum_off)) / scale_off) / (math.sqrt(X) * logX ** 4),
                "ratio_sum_chi2_div_sqrtX_log4": (
                    float(sum_chi2) / scale_off) / (math.sqrt(X) * logX ** 4),
                "ratio_sum_chi2_div_log5_over_sqrtX": (
                    float(sum_chi2) / scale_off) / (logX ** 5 / math.sqrt(X)),
                "sum_offEq_trunc": sum_offeq,
                "sum_equalWeighted_trunc": sum_eqw,
                "equalValue_ratios_by_A": {
                    f"A={A}": {"scale_X2_over_log^(A+1)": X * X / logX ** (A + 1),
                               "ratio": sum_eqw / (X * X / logX ** (A + 1))}
                    for A in range(5)
                },
            }
            entry["a"][str(a)] = a_entry
        # combined equal-value (both a), the EqualValuePairHyp222 LHS shape
        sum_eqw_both = sum(entry["a"][str(a)]["sum_equalWeighted_trunc"] for a in A_VALUES)
        entry["equalValue_both_a_trunc"] = {
            "sum_equalWeighted_both_a": sum_eqw_both,
            "ratios_by_A": {
                f"A={A}": {"scale_X2_over_log^(A+1)": X * X / logX ** (A + 1),
                           "ratio": sum_eqw_both / (X * X / logX ** (A + 1))}
                for A in range(5)
            },
        }
        out["by_X"][str(X)] = entry

        # --- supplementary: literal full levelRange169 off sums ---
        full_ells = [l for l in range(3, X + 1)
                     if is_prime(l) and l <= sqrtX_logX]
        full = {"ells_full_levelRange": full_ells, "n_levels": len(full_ells),
                "scale_X_sqrtX_over_log6": scale_off, "a": {}}
        for a in A_VALUES:
            rows = [level_stats(X, l, a) for l in full_ells]
            s_off = sum(Fraction(r["offChiSq"]) for r in rows)
            s_chi2 = sum(Fraction(r["chi2"]) for r in rows)
            s_eqw = sum(r["equalWeighted_2l_offEq"] for r in rows)
            full["a"][str(a)] = {
                "sum_offChiSq_full": frac_str(s_off),
                "sum_offChiSq_full_float": float(s_off),
                "ratio_abs_sum_off_to_scale": float(abs(s_off)) / scale_off,
                "sum_chi2_full_float": float(s_chi2),
                "ratio_sum_chi2_to_scale": float(s_chi2) / scale_off,
                "sum_equalWeighted_full": s_eqw,
                "ratio_equalWeighted_to_X2_log5(A=4)": s_eqw / (X * X / logX ** 5),
            }
        out["supplementary_full_levelRange"][str(X)] = full

        # --- literal mediumRange221 for EqualValuePairHyp222 ---
        lo = logX ** 0.25
        hi = logX ** 0.5
        med = [l for l in full_ells if lo <= l <= hi]
        out["literal_mediumRange"][str(X)] = {
            "medium_lo_(logX)^(1/4)": lo, "medium_hi_(logX)^(1/2)": hi,
            "medium_ells": med,
            "literal_equalValuePairHyp222_sum": 0 if not med else None,
            "note": "empty medium range at this X => literal LHS is 0 (vacuous); "
                    "truncated sums above are the informative census",
        }
        if med:
            raise AssertionError("unexpected nonempty medium range; recompute")

    # growth trends across X (truncated sums)
    def trend(key_a, field):
        vals = [out["by_X"][str(X)]["a"][str(key_a)][field] for X in XS]
        slopes = []
        for i in range(len(XS) - 1):
            if vals[i] > 0 and vals[i + 1] > 0:
                slopes.append(math.log(vals[i + 1] / vals[i]) / math.log(XS[i + 1] / XS[i]))
        return {"values": vals, "loglog_slopes_between_successive_X": slopes}

    out["growth_trends_truncated"] = {
        f"a={a} ratio_abs_sum_off_to_scale": trend(a, "ratio_abs_sum_off_to_scale")
        for a in A_VALUES
    }
    out["growth_trends_truncated"]["a=4 ratio_sum_chi2_to_scale"] = trend(
        4, "ratio_sum_chi2_to_scale")
    out["growth_trends_truncated"]["a=6 ratio_sum_chi2_to_scale"] = trend(
        6, "ratio_sum_chi2_to_scale")

    here = Path(__file__).resolve().parent
    (here / "truth_gate.json").write_text(json.dumps(out, indent=2) + "\n")

    # ---- printed summary ----
    print("=== TRUNCATED census, l in {3,5,7,11,13,17} (l <= sqrtX logX) ===")
    for X in XS:
        e = out["by_X"][str(X)]
        print(f"\nX={X}  logX={e['logX']:.4f}  ells={e['ells_used_truncated']}  "
              f"scale_XsqrtX/log^6 = {e['scale_X_sqrtX_over_log6']:.6g}")
        for a in A_VALUES:
            ae = e["a"][str(a)]
            print(f"  a={a}: sum_off={ae['sum_offChiSq_trunc_float']:.6g}  "
                  f"|sum_off|/scale={ae['ratio_abs_sum_off_to_scale']:.6g}  "
                  f"sum_chi2={ae['sum_chi2_trunc_float']:.6g}  "
                  f"sum_chi2/scale={ae['ratio_sum_chi2_to_scale']:.6g}  "
                  f"sum_2l*offEq={ae['sum_equalWeighted_trunc']}  "
                  f"eqRatio(A=4)={ae['equalValue_ratios_by_A']['A=4']['ratio']:.6g}  "
                  f"eqRatio(A=0)={ae['equalValue_ratios_by_A']['A=0']['ratio']:.6g}")
    print("\n=== growth of |sum_off|/scale (truncated) ===")
    for a in A_VALUES:
        t = out["growth_trends_truncated"][f"a={a} ratio_abs_sum_off_to_scale"]
        print(f" a={a}: ratios={['%.6g' % v for v in t['values']]}  "
              f"log-log slopes={['%.3f' % s for s in t['loglog_slopes_between_successive_X']]}")
    print("\n=== equal-value, both a (truncated), ratio to X^2/(logX)^(A+1) ===")
    for X in XS:
        e = out["by_X"][str(X)]["equalValue_both_a_trunc"]
        print(f" X={X}: sum={e['sum_equalWeighted_both_a']}  " +
              "  ".join(f"A={A}:{e['ratios_by_A'][f'A={A}']['ratio']:.4g}" for A in range(5)))
    print("\n=== literal mediumRange ===")
    for X in XS:
        m = out["literal_mediumRange"][str(X)]
        print(f" X={X}: medium ells={m['medium_ells']} (range "
              f"[{m['medium_lo_(logX)^(1/4)']:.3f},{m['medium_hi_(logX)^(1/2)']:.3f}])")
    print("\n=== SUPPLEMENTARY full levelRange ===")
    for X in XS:
        f = out["supplementary_full_levelRange"][str(X)]
        for a in A_VALUES:
            fe = f["a"][str(a)]
            print(f" X={X} a={a}: |sum_off_full|/scale={fe['ratio_abs_sum_off_to_scale']:.6g}  "
                  f"sum_chi2_full/scale={fe['ratio_sum_chi2_to_scale']:.6g}  "
                  f"sum_off_full={fe['sum_offChiSq_full_float']:.6g}")
    print(f"\nwrote {here / 'truth_gate.json'}")


if __name__ == "__main__":
    main()
