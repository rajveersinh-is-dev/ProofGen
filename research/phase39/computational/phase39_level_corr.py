#!/usr/bin/env python3
"""Conditional level-success rates P(ok_l | ok_2) etc., X<=1e6, stdlib only."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from phase39_density_probe import primes_upto, factorize, order_mod, v_p_int, KS

def main():
    primes, spf = primes_upto(1_000_000)
    stats = {k: {"n":0, "ok":{l:0 for l in (2,3,5)}, "ok2_and":{l:0 for l in (3,5)},
                 "n_ok2":0, "prod_le_13":0} for k in KS}
    for p in primes:
        if p < 3: continue
        fac = factorize(p-1, spf); o4 = order_mod(4, p, fac)
        for k in KS:
            if k % p == 0: continue
            okk = order_mod(k, p, fac); s = stats[k]; s["n"] += 1
            oks = {l: v_p_int(o4, l) == v_p_int(okk, l) for l in (2,3,5,7,11,13)}
            for l in (2,3,5):
                if oks[l]: s["ok"][l] += 1
            if oks[2]:
                s["n_ok2"] += 1
                for l in (3,5):
                    if oks[l]: s["ok2_and"][l] += 1
            if all(oks.values()): s["prod_le_13"] += 1
    for k in KS:
        s = stats[k]
        print(f"k={k} n={s['n']} P_ok2={s['ok'][2]/s['n']:.4f} "
              f"P_ok3={s['ok'][3]/s['n']:.4f} P_ok3|ok2={s['ok2_and'][3]/s['n_ok2']:.4f} "
              f"P_ok5={s['ok'][5]/s['n']:.4f} P_ok5|ok2={s['ok2_and'][5]/s['n_ok2']:.4f} "
              f"P(all l<=13 ok)={s['prod_le_13']/s['n']:.4f} "
              f"prod_marginals_le13={s['ok'][2]/s['n']*0.7686*0.9197*0.9587*0.9838*0.9882:.4f}")

if __name__ == "__main__":
    main()
