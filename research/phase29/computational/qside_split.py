#!/usr/bin/env python3
"""Phase 29 (S1) truncated q-side split diagnostic, base 4.

Computes, for k in {10, 36}, admissible p <= XMAX (Phase 15/17/22
definition: odd prime p not dividing k, ord_p(k)=ord_p(4)=d_p,
4^{a_p} == k (mod p), 0<=a_p<d_p), the TRUNCATED pair set

  S^Q_X = {(p,q): p in P_k, p<=X, q prime, p<q<=QMAX, q | 4^p-k, q -| d_p}

by the Phase 17/22 DLP marking sieve: for each odd prime q<=QMAX let
e_q=ord_q(4) and alpha_q in [0,e_q) with 4^{alpha_q}==k (mod q) when
k in <4> mod q; then q | 4^p-k iff p == alpha_q (mod e_q).  Every emitted
hit is re-verified by pow(4,p,q)==k%q, and hits with q|d_p are dropped
(they cannot occur for q>p>=d_p, checked).

For each checkpoint X the truncated pairs are split by the q-side modulus:
  (a) e_q <= X,  (b) e_q > X,
and also reported is the sub-split e_q <= sqrt(X) inside (a).
Reported per regime: pair count N, distinct-q count, max multiplicity
(#p per q; the proof gives <=1 in (b)), Main_reg = sum_{pairs} 1/phi(d_p),
nu_reg = #{hits q==a_p (mod d_p)}, D_reg = nu_reg-Main_reg, sum|tau|.
Also: exact (untruncated in q) contribution of all q<=1000 at each X
(all such q are <= QMAX, and p<q<=1000 forces p<=1000, so this is a
constant once X>=1000 -- the correction to the naive AP bound).

This is a TRUNCATED lower bound for the true pair set: prime divisors
q>QMAX of 4^p-k (the bulk of the true big(p) at scale, and almost all
with e_q>X at large magnitude) are omitted.  Regime ratios for the
truncated set are NOT bounds for the true regime ratios; they illustrate
(N_reg >> Main_reg) and the singleton property only.  Standard library.
Exit nonzero iff an internal verification fails.
"""
from __future__ import annotations
import argparse, json, math, time
from pathlib import Path

KS = [10, 36]
XMAX = 50000
QMAX = 500000
CHECKPOINTS = [1000, 5000, 20000, 50000]
DIRECT_D = 4096

def sieve(n):
    s = bytearray(b"\x01") * (n + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i*i:n+1:i] = b"\x00" * (((n - i*i)//i) + 1)
    return [i for i in range(2, n+1) if s[i]]

def factor_small(n, primes):
    out = {}
    x = n
    for q in primes:
        if q*q > x: break
        while x % q == 0:
            out[q] = out.get(q, 0) + 1; x //= q
    if x > 1: out[x] = out.get(x, 0) + 1
    return out

def totient(n, primes):
    r = n
    for q in factor_small(n, primes): r = r//q*(q-1)
    return r

def order_mod(a, p, fac):
    a %= p; d = p-1
    for q, e in fac.items():
        for _ in range(e):
            if pow(a, d//q, p) == 1: d //= q
    return d

def bsgs(base, target, mod, d):
    """smallest x in [0,d) with base^x==target (mod mod), or None"""
    base %= mod; target %= mod
    if d == 1: return 0 if target == 1 else None
    if d <= 4096:
        v = 1
        for x in range(d):
            if v == target: return x
            v = v*base % mod
        return None
    m = math.isqrt(d)+1
    tab = {}; v = 1
    for j in range(m):
        tab.setdefault(v, j); v = v*base % mod
    step = pow(pow(base, m, mod), mod-2, mod); cur = target
    for i in range(m+1):
        j = tab.get(cur)
        if j is not None:
            c = i*m+j
            if c < d and pow(base, c, mod) == target: return c
        cur = cur*step % mod
    return None

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xmax", type=int, default=XMAX)
    ap.add_argument("--qmax", type=int, default=QMAX)
    ap.add_argument("--ks", type=int, nargs="+", default=KS)
    args = ap.parse_args()
    xmax, qmax, ks = args.xmax, args.qmax, args.ks
    checkpoints = [c for c in CHECKPOINTS if c <= xmax]
    if not checkpoints or checkpoints[-1] != xmax: checkpoints.append(xmax)
    t0 = time.time(); failures = []
    primes = sieve(max(xmax, qmax))
    # admissible records per k: p -> (d,a,phi)
    adm = {k: {} for k in ks}
    fac_cache = {}
    def fac(n):
        if n not in fac_cache: fac_cache[n] = factor_small(n, primes)
        return fac_cache[n]
    ord4 = {}
    for p in primes:
        if p > xmax: break
        if p > 2: ord4[p] = order_mod(4, p, fac(p-1))
    for k in ks:
        for p, d4 in ord4.items():
            if k % p == 0: continue
            if order_mod(k % p, p, fac(p-1)) != d4: continue
            a = bsgs(4, k % p, p, d4)
            if a is None or pow(4, a, p) != k % p or math.gcd(a, d4) != 1:
                failures.append(f"a_p fail k={k} p={p}"); continue
            adm[k][p] = (d4, a, totient(d4, primes))
    print(f"adm done { {k: len(v) for k,v in adm.items()} } ({time.time()-t0:.1f}s)", flush=True)
    # DLP solutions per odd prime q<=qmax: (q, e_q, {k: alpha_q})
    sols = []
    for q in primes:
        if q < 3: continue
        if q > qmax: break
        e = order_mod(4, q, fac(q-1))
        sol = {}
        if e <= DIRECT_D:
            tab = {}; v = 1
            for x in range(e):
                tab.setdefault(v, x); v = v*4 % q
            for k in ks:
                if k % q in tab: sol[k] = tab[k % q]
        else:
            m = math.isqrt(e)+1
            tab = {}; v = 1
            for j in range(m):
                tab.setdefault(v, j); v = v*4 % q
            step = pow(pow(4, m, q), q-2, q)
            for k in ks:
                h = k % q
                if h == 0 or pow(h, e, q) != 1: continue
                cur = h; found = None
                for i in range(m+1):
                    j = tab.get(cur)
                    if j is not None:
                        c = i*m+j
                        if c < e and pow(4, c, q) == h: found = c; break
                    cur = cur*step % q
                if found is not None: sol[k] = found
        if sol: sols.append((q, e, sol))
    print(f"DLP done: {len(sols)} q with solution ({time.time()-t0:.1f}s)", flush=True)
    # sweep APs over admissible p; hits[k][p] = list of (q,e_q)
    hits = {k: {p: [] for p in adm[k]} for k in ks}
    admflag = {}
    for k in ks:
        f = bytearray(xmax+1)
        for p in adm[k]: f[p] = 1
        admflag[k] = f
    for q, e, sol in sols:
        for k, alpha in sol.items():
            start = alpha
            if start < 3: start += e*((3-start+e-1)//e)
            f = admflag[k]; hd = hits[k]
            for pcand in range(start, xmax+1, e):
                if f[pcand]: hd[pcand].append((q, e))
    print(f"sweep done cumhits={sum(len(v) for kd in hits.values() for v in kd.values())} ({time.time()-t0:.1f}s)", flush=True)
    # verify every hit by direct powmod.  The sweep list includes q<=p
    # divisors (not in big(p)); those are filtered in aggregation, not
    # failures.  After the q>p filter, q|d_p must be empty (q>p>d_p).
    n_q_le_p = 0
    for k in ks:
        for p, lst in hits[k].items():
            d, a, phi = adm[k][p]
            for q, e in lst:
                if pow(4, p, q) != k % q:
                    failures.append(f"hit fail k={k} p={p} q={q}")
                if q <= p:
                    n_q_le_p += 1
                    continue
                if d % q == 0:
                    failures.append(f"q|d_p hit k={k} p={p} q={q} d={d}")
    print(f"hit verification done, failures={len(failures)}, q<=p sweep hits filtered={n_q_le_p} ({time.time()-t0:.1f}s)", flush=True)

    per_k = {}
    for k in ks:
        rows = []
        for X in checkpoints:
            thr = math.isqrt(X)
            # regime aggregates over truncated pairs p<=X, p<q<=qmax
            reg = {name: {"N":0, "Main":0.0, "nu":0, "sumabs":0.0, "qs":set(), "mult":{}}
                   for name in ("a_e_le_sqrtX", "a_sqrtX_lt_e_le_X", "b_e_gt_X", "all")}
            small_q = {"N":0, "Main":0.0, "nu":0}  # q<=1000, all such q<=qmax exact
            S = 0.0
            for p, (d, a, phi) in adm[k].items():
                if p > X: continue
                S += 1.0/phi
                for q, e in hits[k][p]:
                    if q <= p: continue
                    hit = 1 if (q % d == a) else 0
                    tau_abs = (1.0-1.0/phi) if hit else (1.0/phi)
                    names = ["all", "b_e_gt_X" if e > X else ("a_e_le_sqrtX" if e <= thr else "a_sqrtX_lt_e_le_X")]
                    for nm in names:
                        r = reg[nm]; r["N"] += 1; r["Main"] += 1.0/phi; r["nu"] += hit
                        r["sumabs"] += tau_abs; r["qs"].add(q); r["mult"][q] = r["mult"].get(q,0)+1
                    if q <= 1000:
                        small_q["N"] += 1; small_q["Main"] += 1.0/phi; small_q["nu"] += hit
            def summ(nm):
                r = reg[nm]
                return {"N_pairs_trunc": r["N"], "distinct_q_trunc": len(r["qs"]),
                        "max_p_per_q": max(r["mult"].values(), default=0),
                        "Main_trunc": r["Main"], "nu_trunc": r["nu"],
                        "D_trunc": r["nu"]-r["Main"], "sum_abs_tau_trunc": r["sumabs"]}
            out = {"X": X, "sqrtX": thr, "adm_count": sum(1 for p in adm[k] if p <= X),
                   "S_sum_inv_phi": S, "QMAX_trunc": qmax,
                   "all": summ("all"), "a_e_le_sqrtX": summ("a_e_le_sqrtX"),
                   "a_sqrtX_lt_e_le_X": summ("a_sqrtX_lt_e_le_X"), "b_e_gt_X": summ("b_e_gt_X"),
                   "q_le_1000_exact": {"N": small_q["N"], "Main": small_q["Main"],
                                       "nu": small_q["nu"], "D": small_q["nu"]-small_q["Main"]}}
            # internal checks: regime partition sums to all; b singleton
            for f in ("N_pairs_trunc", "nu_trunc"):
                if out["a_e_le_sqrtX"][f]+out["a_sqrtX_lt_e_le_X"][f]+out["b_e_gt_X"][f] != out["all"][f]:
                    failures.append(f"partition {f} mismatch k={k} X={X}")
            if abs((out["a_e_le_sqrtX"]["Main_trunc"]+out["a_sqrtX_lt_e_le_X"]["Main_trunc"]+out["b_e_gt_X"]["Main_trunc"])-out["all"]["Main_trunc"]) > 1e-9:
                failures.append(f"partition Main mismatch k={k} X={X}")
            if out["b_e_gt_X"]["max_p_per_q"] > 1:
                failures.append(f"b multiplicity >1 k={k} X={X}: {out['b_e_gt_X']['max_p_per_q']}")
            rows.append(out)
            al = out["all"]
            print(f"k={k} X={X} adm={out['adm_count']} Ntr={al['N_pairs_trunc']} "
                  f"MainTr={al['Main_trunc']:.3f} nuTr={al['nu_trunc']} DTr={al['D_trunc']:+.3f} | "
                  f"a(<=sqrt) N={out['a_e_le_sqrtX']['N_pairs_trunc']} D={out['a_e_le_sqrtX']['D_trunc']:+.3f} | "
                  f"a(mid) N={out['a_sqrtX_lt_e_le_X']['N_pairs_trunc']} D={out['a_sqrtX_lt_e_le_X']['D_trunc']:+.3f} | "
                  f"b N={out['b_e_gt_X']['N_pairs_trunc']} Main={out['b_e_gt_X']['Main_trunc']:.3f} "
                  f"nu={out['b_e_gt_X']['nu_trunc']} D={out['b_e_gt_X']['D_trunc']:+.3f} "
                  f"maxmult={out['b_e_gt_X']['max_p_per_q']} | q<=1000 D={out['q_le_1000_exact']['D']:+.3f}", flush=True)
        per_k[str(k)] = {"checkpoints": rows}
    payload = {"params": {"ks": ks, "xmax": xmax, "qmax": qmax, "checkpoints": checkpoints,
                          "label": "TRUNCATED q<=QMAX pair set only; true big(p) includes q>QMAX",
                          "note": "b-regime multiplicity<=1 verified; partition sums verified; "
                                  "q<=1000 contribution exact and constant for X>=1000"},
               "failures": failures, "per_k": per_k,
               "runtime_s": round(time.time()-t0, 1)}
    outp = Path(__file__).resolve().parent / "qside_split.json"
    outp.write_text(json.dumps(payload, indent=1)+"\n", encoding="utf-8")
    print(f"wrote {outp}; failures={len(failures)}; runtime={time.time()-t0:.1f}s")
    return 1 if failures else 0

if __name__ == "__main__":
    raise SystemExit(main())
