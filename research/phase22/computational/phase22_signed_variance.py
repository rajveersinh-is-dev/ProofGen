#!/usr/bin/env python3
"""Phase 22 (S1) truncated-variance diagnostic.

Reads the Phase 21 proxy aggregates
(research/phase21/computational/phase21_equidistribution_proxy.json,
X = 10^5, Q = 10^6, k in {18, 36, 10}) and computes, for the TRUNCATED
divisor sets B_Q(p), the class-variance sum

    V_Q(X) = sum_{p in P_k, p<=X} sum_a (N_{Q,a} - main_Q(p))^2
           = sum_n2 - sum_p omega_Q(p)^2 / phi(d_p),

using the identity sum_a (N_a - main)^2 = sum_a N_a^2 - omega^2/phi
(sum_a N_a = omega).  It also prints the Cauchy-over-p threshold
((1-delta)*Main_Q)^2 / #{p<=X} with delta = 1/2 that a specific-class
second-moment bound would have to beat to imply the signed hypothesis
via Cauchy-Schwarz over p (see PHASE22_SIGNED_THEORY.md, section 6).

This is a truncated diagnostic only: B_Q(p) omits prime divisors > Q,
so V_Q / Main_Q describe the truncated problem, not the full
errFour/mainFour.  Standard library only.
"""
import json
import math
from pathlib import Path

SRC = Path(__file__).resolve().parents[2] / "phase21" / "computational" / \
    "phase21_equidistribution_proxy.json"


def main() -> int:
    data = json.loads(SRC.read_text(encoding="utf-8"))
    print(f"source: {SRC}")
    print("k      X       adm     Main_Q   nu_Q   V_Q       V_Q/Main_Q  "
          "sum_omega_Q  CauchyThr(delta=1/2)  sqrt(adm*V_Q)")
    for k in sorted(data["per_k"], key=lambda s: int(s)):
        s = data["per_k"][k]["final"]
        main_q = s["main_q"]
        adm = s["adm_count"]
        v_q = s["sum_n2"] - s["sum_omega_q_sq_over_phi"]
        thr = (0.5 * main_q) ** 2 / adm if adm else float("nan")
        print(f"{k:<6} {s['X']:<7} {adm:<7} {main_q:<8.4f} {s['nu_q_sum']:<6} "
              f"{v_q:<9.3f} {v_q / main_q:<11.2f} {s['sum_omega_q']:<12} "
              f"{thr:<21.3e} {math.sqrt(adm * v_q):.2f}")
        assert v_q >= -1e-9, "variance sum must be nonnegative"
    print("PASS: V_Q >= 0 and sum_n2 >= sum omega_Q^2/phi at all rows "
          "(checksum on the Phase 21 aggregates).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
