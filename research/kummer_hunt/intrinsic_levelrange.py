#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Intrinsic (choice-free) level-range sums. EVIDENCE ONLY.

For each prime l in levelRange169(X) and a in {4,k} (k=6):
  N = #{p<=X: 2l | p-1} (AP count, exceptions empty as argued in report),
  c0 = #{p in AP: a^{(p-1)/(2l)} == 1 mod p}   (exact powmod test),
  condDev_a = |c0 - N/denom_a|,  denom_4 = l, denom_k = 2l.
Sum over l; compare with X/log^2 X and with canonical sumDev (1217 at 1e4)
and random-choice sumDev (~680 at 1e4).  Also model-main variant:
  |c0 - X/(denom_a*(l-1)*logX)|  (includes AP deviation).
"""
import json, math
from pathlib import Path
from kummer_survey import sieve

OUT = Path(__file__).with_name("intrinsic_levelrange.json")
XMAX = 10000

def main():
    is_p = sieve(XMAX)
    rows = []
    for X in (1000, 3000, 10000):
        Lmax = int(math.sqrt(X)*math.log(X)); logX = math.log(X)
        tot_cond = tot_cond4 = tot_condk = tot_model = 0.0
        maxratio = 0.0
        for l in range(3, Lmax+1):
            if not is_p[l]: continue
            AP = [p for p in range(3, X+1) if is_p[p] and (p-1) % (2*l) == 0]
            N = len(AP)
            for a in (4, 6):
                if a % 1 == 0 and a == 6:
                    APa = [p for p in AP if p != 2 and p != 3 and p != 5]  # p|k excluded; none satisfy 2l|p-1 for l>=3 anyway
                else:
                    APa = AP
                Na = len(APa)
                c0 = sum(1 for p in APa if pow(a % p, (p-1)//(2*l), p) == 1)
                denom = l if a == 4 else 2*l
                cond = abs(c0 - Na/denom)
                model_main = X/(denom*(l-1)*logX)
                model = abs(c0 - model_main)
                tot_cond += cond; tot_model += model
                if a == 4: tot_cond4 += cond
                else: tot_condk += cond
                if Na > 0:
                    maxratio = max(maxratio, cond/math.sqrt(Na))
        bound = X/(logX*logX)
        row = dict(X=X, Lmax=Lmax, sumCondDev=tot_cond, sumCondDev4=tot_cond4, sumCondDevk=tot_condk,
                   sumModelDev=tot_model, X_over_log2=bound, ratio_cond=tot_cond/bound,
                   ratio_model=tot_model/bound, max_cond_over_sqrtN=maxratio)
        rows.append(row); print(row)
    OUT.write_text(json.dumps(rows, indent=1)+"\n", encoding="utf-8")
    print(f"written {OUT}")

if __name__ == "__main__":
    raise SystemExit(main())
