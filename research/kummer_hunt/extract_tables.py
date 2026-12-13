#!/usr/bin/env python3
"""Print compact tables from the JSON outputs (for the report)."""
import json, math
from pathlib import Path
D = Path(__file__).parent
s = json.loads((D/"kummer_survey.json").read_text())
print("== survey k=6 rows X=1000,10000 ==")
for r in s["rows"]:
    if r["k"]==6 and r["X"] in (1000,10000):
        print(f"X={r['X']} l={r['l']} N={r['N4']} dev4={r['dev4']:.1f} devk={r['devk']:.1f} triv={r['trivial4']+r['trivialk']:.0f} sqrtN={r['sqrtN4']:.1f} dev/(X/log2)={r['dev_over_Xlog2']:.2f} avg4/sqrtN={r['avgNorm4_over_sqrtN4']:.2f} avgk/sqrtN={r['avgNormk_over_sqrtNk']:.2f}")
print("\n== levelrange ==")
for r in s["levelrange"]:
    print(r)
t = json.loads((D/"trend_large.json").read_text())
print("\n== trend ==")
for r in t: print(r["a"], r["l"], r["X"], r["N"], f"dev/N={r['dev_over_N']:.3f}", f"S1/N={r['norm1_over_N']:.3f}", f"splitdev/sqrtN={r['split_dev_over_sqrtN']:+.2f}", f"fracg2={r['frac_g0eq2']:.3f}", r["c_t"])
b = json.loads((D/"choice_bias.json").read_text())
print("\n== random choice ==")
for r in b["random_choice_levelrange"]: print(r)
print("\n== intrinsic head ==")
for r in b["intrinsic_X10000"]: print(r["k"],r["a"],r["l"],r["N"],r["split"],f"{r['split_dev_over_sqrtN']:+.2f}",r["order_counts"])
