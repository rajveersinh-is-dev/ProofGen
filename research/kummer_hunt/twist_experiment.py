#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Choice-sensitivity of S_j: canonical vs random vs adversarial twists.

EVIDENCE / COUNTEREXAMPLE-ILLUSTRATION ONLY, NEVER PROOF.

powResidueVal169 in Lean is Classical.choose of an existence statement whose
spec is only: z^(2l)=1, z=1 iff a^{(p-1)/(2l)}=1 (mod p), and (a=4 => z^l=1).
It does NOT specify which primitive character / generator is used at each p.
Here we exhibit, for l=3, a=4, the three regimes with the SAME intrinsic data
(split test and order of chi_p(4) at every p):
  (C) canonical: least primitive root g0(p);
  (R) random per-p unit twists v_p in (Z/6)^x = {1,5};
  (A) adversarial per-p twist aligning every non-split term to zeta6^2
      (t=2 -> v=1, t=4 -> v=5), which is realised by a genuine primitive
      root g0(p)^u with u coprime to p-1, u = v^{-1} mod 6 (checked below).
Twisting chi -> chi^v (v a unit mod 2l) corresponds to replacing the chosen
generator g by g^{v^{-1}}; it preserves z=1 iff split and preserves order.
"""
from __future__ import annotations
import cmath, json, math, random
from pathlib import Path
from kummer_survey import sieve, least_prim_root, full_dlog, prime_factors_distinct

OUT = Path(__file__).with_name("twist_experiment.json")
XMAX = 10_000

def norms_from_events(ev, l, twist):
    """ev = list of (p,tmod6); twist(p,t)->v. Returns (dict j->norm, dev4)."""
    z = cmath.exp(2j * math.pi / (2 * l))
    S = {}
    for j in range(2 * l):
        s = 0j
        for (p, t) in ev:
            s += z ** ((j * twist(p, t) * t) % (2 * l))
        S[j] = s
    dev4 = sum(abs(S[j]) for j in range(2*l) if j not in (0, l)) / (2*l)
    return {j: abs(v) for j, v in S.items()}, dev4

def main():
    is_p = sieve(XMAX)
    ev_by_X = {}
    for X in (1000, 10000):
        ev = []
        for p in range(3, X + 1):
            if not is_p[p] or (p - 1) % 6 != 0: continue
            g = least_prim_root(p)
            t = full_dlog(g, 4, p) % 6
            ev.append((p, t))
        ev_by_X[X] = ev

    out = {"XMAX": XMAX, "cases": []}
    for X, ev in ev_by_X.items():
        N = len(ev)
        c = {t: sum(1 for (_, tt) in ev if tt == t) for t in range(6)}
        # canonical
        nc, devc = norms_from_events(ev, 3, lambda p, t: 1)
        # adversarial
        def adv_v(p, t):
            return 5 if t == 4 else 1
        na, deva = norms_from_events(ev, 3, adv_v)
        # random twists, seeded
        rng = random.Random(20261213 + X)
        vmap = {p: rng.choice([1, 5]) for (p, _) in ev}
        nr, devr = norms_from_events(ev, 3, lambda p, t: vmap[p])
        rand_devs = []
        for trial in range(20):
            rng2 = random.Random(1000 * trial + X)
            vm = {p: rng2.choice([1, 5]) for (p, _) in ev}
            _, dv = norms_from_events(ev, 3, lambda p, t, vm=vm: vm[p])
            rand_devs.append(dv)
        rand_devs.sort()
        case = dict(X=X, N=N, counts_c_t_mod6=c,
                    canonical=dict(norms={str(j): nc[j] for j in nc}, dev4=devc, norm1=nc[1]),
                    adversarial=dict(norms={str(j): na[j] for j in na}, dev4=deva, norm1=na[1]),
                    random_one=dict(norms={str(j): nr[j] for j in nr}, dev4=devr, norm1=nr[1]),
                    random20_dev4_min=rand_devs[0], random20_dev4_median=rand_devs[10],
                    random20_dev4_max=rand_devs[-1],
                    sqrtN=math.sqrt(N),
                    X_over_log2=X/(math.log(X)**2))
        out["cases"].append(case)
        print(f"X={X} N={N} counts={c} sqrtN={math.sqrt(N):.2f} X/log2={X/math.log(X)**2:.2f}")
        print(f"  canonical  ||S1||={nc[1]:.2f} dev4={devc:.2f}  norms={[round(nc[j],1) for j in range(6)]}")
        print(f"  adversarial||S1||={na[1]:.2f} dev4={deva:.2f}  norms={[round(na[j],1) for j in range(6)]}")
        print(f"  random(1)  ||S1||={nr[1]:.2f} dev4={devr:.2f}; 20 trials dev4 min/med/max = {rand_devs[0]:.2f}/{rand_devs[10]:.2f}/{rand_devs[-1]:.2f}")

    # constructive generator realisation of the adversarial twist, p<=1000
    ok = tot = 0; examples = []
    for (p, t) in ev_by_X[1000]:
        v = 5 if t == 4 else 1
        target_u_mod6 = v  # v^{-1} mod 6 equals v for v in {1,5}
        u = target_u_mod6 if target_u_mod6 >= 1 else 6
        if u == 0: u = 6
        # smallest u >=1, u = v (mod 6) with (u, p-1)=1 ; u=5,11,... or 1,7,...
        found = None
        cand = v
        while cand < 6 * (p) + 12:
            if math.gcd(cand, p - 1) == 1:
                found = cand; break
            cand += 6
        if found is None: continue
        tot += 1
        g0 = least_prim_root(p)
        gp = pow(g0, found, p)
        fac = prime_factors_distinct(p - 1)
        prim = all(pow(gp, (p - 1)//q, p) != 1 for q in fac)
        t2 = full_dlog(gp, 4, p) % 6
        aligned = (t2 == (v * t) % 6)
        if prim and aligned:
            ok += 1
            if len(examples) < 5:
                examples.append(dict(p=p, t_canon=t, v=v, u=found, t_twisted=t2))
    out["generator_realisation"] = dict(p_le_1000_tot=tot, ok=ok, examples=examples)
    print(f"\ngenerator realisation p<=1000: {ok}/{tot} adversarial twists realised by a primitive root g0^u")
    print("examples:", examples)
    OUT.write_text(json.dumps(out, indent=1) + "\n", encoding="utf-8")
    print(f"written {OUT}")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
