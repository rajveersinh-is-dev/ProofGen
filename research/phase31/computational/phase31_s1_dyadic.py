"""Phase 31 S1 dyadic audit computations (stdlib only, S1-prefixed names).

Parts:
 1. adm census for k=18,36 up to XMAX: ord_p(4), phi(ord), per-dyadic-block
    N_j, S_j=sum 1/phi, Main_mu_j=sum mu_p/phi, mu_p=log(p*log4)-log(log p),
    and t=((p-1)/2)/ord histogram.
 2. Exact low-block defect constants (full factorisation of 4^p-k attempted
    by Miller-Rabin + Pollard rho with caps; incomplete flags reported).
 3. Cyclotomic values Phi_d(4), bounds 3^phi<=Phi<=5^phi, Phi<=4^d-1, and
    (where factorisation completes) omega(Phi_d(4)).
 4. Absolute-bound table C(d) (max x count, log10), dyadic sums vs Main~c log X.
 5. Poisson typical-size table T(lam)=E|Pois(lam)-lam| per block.

Run: python research/phase31/computational/phase31_s1_dyadic.py [--xmax N]
"""
import argparse, json, math, random, time
from array import array
from fractions import Fraction
from itertools import compress

T0 = time.time()
def log(*a):
    print(f"[{time.time()-T0:6.1f}s]", *a, flush=True)

def build_spf(X):
    spf = array("i", range(X + 1))
    sq = int(X ** 0.5) + 1
    is_p = bytearray(b"\x01") * (X + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, sq + 1):
        if is_p[i]:
            start = i * i
            cnt = (X - start) // i + 1
            is_p[start::i] = b"\x00" * cnt
            spf[start::i] = array("i", [i]) * cnt
    primes = list(compress(range(2, X + 1), is_p[2:]))
    return spf, primes

def distinct_factors(n, spf):
    out = []
    while n > 1:
        q = spf[n]
        if q == n:
            out.append(n); break
        out.append(q)
        while n % q == 0:
            n //= q
    return out

def totient(n, spf):
    if n == 1: return 1
    r = n
    for q in distinct_factors(n, spf):
        r = r // q * (q - 1)
    return r

def order_from_factors(a, p, facs):
    d = p - 1; a %= p
    for q in facs:
        while d % q == 0 and pow(a, d // q, p) == 1:
            d //= q
    return d

def is_prob_prime(n):
    if n < 2: return False
    small = [2,3,5,7,11,13,17,19,23,29,31,37]
    for q in small:
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0:
        d //= 2; s += 1
    bases = [2,325,9375,28178,450775,9780504,1795265022] if n < 2**64 else small
    for a in bases:
        a %= n
        if a == 0: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
        else:
            return False
    return True

def pollard_rho(n, cap, rng):
    if n % 2 == 0: return 2
    if n % 3 == 0: return 3
    while True:
        x = rng.randrange(2, n - 1); c = rng.randrange(1, n - 1)
        y = x; d = 1; it = 0
        while d == 1 and it <= cap:
            x = (x * x + c) % n
            y = (y * y + c) % n; y = (y * y + c) % n
            d = math.gcd(abs(x - y), n); it += 1
        if d != n and d != 1: return d
        if it > cap: return None

def factor_complete(n, cap=200000, seed=47931):
    if n == 1: return []
    if n < 0: n = -n
    rng = random.Random(seed + (n % 1000003))
    out = []; stack = [n]
    while stack:
        m = stack.pop()
        if m == 1: continue
        if is_prob_prime(m):
            out.append(m); continue
        d = pollard_rho(m, cap, rng)
        if d is None or d == m: return None
        stack.append(d); stack.append(m // d)
    out.sort()
    prod = 1
    for q in out: prod *= q
    return out if prod == n else None

def mobius(n):
    cnt = 0; x = n; p = 2
    while p * p <= x:
        if x % p == 0:
            cnt += 1; x //= p
            if x % p == 0: return 0
        p += 1 if p == 2 else 2
    if x > 1: cnt += 1
    return -1 if cnt % 2 else 1

def phi_cyclo(d):
    num = 1; den = 1
    for e in range(1, d + 1):
        if d % e: continue
        mu = mobius(d // e); v = 4 ** e - 1
        if mu == 1: num *= v
        elif mu == -1: den *= v
    assert num % den == 0
    return num // den

def poisson_Eabs(lam):
    if lam == 0: return 0.0
    hi = int(lam + 30 * math.sqrt(lam + 1) + 100)
    term = math.exp(-lam); s = lam * term
    for nn in range(1, hi + 1):
        term *= lam / nn
        s += abs(nn - lam) * term
        if nn > lam and term < 1e-16: break
    return s

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--xmax", type=int, default=10_000_000)
    ap.add_argument("--out", default="research/phase31/computational/phase31_s1_dyadic.json")
    args = ap.parse_args()
    XMAX = args.xmax; KS = [18, 36]
    log("building spf up to", XMAX)
    spf, primes = build_spf(XMAX)
    log("primes:", len(primes))
    checkpoints = [x for x in (1000, 10000, 100000, 1000000, 10000000) if x <= XMAX]
    if checkpoints[-1] != XMAX: checkpoints.append(XMAX)
    records = {k: [] for k in KS}; ord4_cache = {}
    log("adm census start")
    for idx, p in enumerate(primes):
        if p < 3: continue
        facs = distinct_factors(p - 1, spf)
        d = order_from_factors(4, p, facs)
        ord4_cache[p] = d
        phid = totient(d, spf)
        mu = math.log(p * math.log(4)) - math.log(math.log(p))
        dfac = distinct_factors(d, spf) if d > 1 else []
        for k in KS:
            if k % p == 0: continue
            if pow(k % p, d, p) != 1: continue
            if all(pow(k % p, d // q, p) != 1 for q in dfac):
                records[k].append((p, d, phid, mu))
    log("census done", {k: len(v) for k, v in records.items()})

    def block_stats(recs, X):
        by = {}; S = 0.0; MainMu = 0.0; MainLog = 0.0
        for (p, d, phid, mu) in recs:
            if p > X: break
            j = d.bit_length() - 1
            b = by.setdefault(j, dict(j=j, N=0, S=0.0, MainMu=0.0, MainLog=0.0,
                                      MainMu_p_gt_halfX=0.0, MainMu_p_gt_sqrtX=0.0))
            b["N"] += 1; b["S"] += 1.0 / phid; b["MainMu"] += mu / phid
            b["MainLog"] += math.log(p) / phid
            if p > X / 2: b["MainMu_p_gt_halfX"] += mu / phid
            if p > math.sqrt(X): b["MainMu_p_gt_sqrtX"] += mu / phid
            S += 1.0 / phid; MainMu += mu / phid; MainLog += math.log(p) / phid
        return dict(X=X, S=S, MainMu=MainMu, MainLog=MainLog, lnX=math.log(X),
                    log2X=math.log2(X), blocks=[by[j] for j in sorted(by)])

    out = dict(XMAX=XMAX, KS=KS, checkpoints={})
    for k in KS:
        out["checkpoints"][str(k)] = [block_stats(records[k], X) for X in checkpoints]
    for k in KS:
        recs = records[k]; n = len(recs)
        ratios = sorted(d / p for (p, d, ph, mu) in recs)
        qs = {str(qq): ratios[min(n - 1, int(qq * n))] for qq in (0.10, 0.25, 0.50, 0.75, 0.90, 0.99)}
        out.setdefault("d_over_p_quantiles", {})[str(k)] = qs
        log(k, "d/p quantiles", qs)
        from collections import Counter
        th = Counter(); th_mainmu = Counter()
        for (p, d, phid, mu) in recs:
            t = ((p - 1) // 2) // d if d > 0 else 0
            th[t] += 1; th_mainmu[t] += mu / phid
        tot_mu = sum(th_mainmu.values())
        top_t = sorted(th)[:15]
        out.setdefault("t_histogram", {})[str(k)] = dict(
            mean_t=sum(t * c for t, c in th.items()) / n,
            mean_t_mainmu_weighted=sum(t * v for t, v in th_mainmu.items()) / tot_mu,
            frac_t_gt_16=sum(th[t] for t in th if t > 16) / n,
            mainmu_frac_t_gt_16=sum(th_mainmu[t] for t in th_mainmu if t > 16) / tot_mu,
            frac_t_gt_100=sum(th[t] for t in th if t > 100) / n,
            count={str(t): th[t] for t in sorted(th) if t <= 15 or th[t] >= 0.01 * n},
            count_frac={str(t): th[t] / n for t in top_t},
            mainmu_frac={str(t): th_mainmu[t] / tot_mu for t in top_t},
            frac_t_eq_1=th[1] / n,
            frac_t_le_3=sum(th[t] for t in th if t <= 3) / n,
            frac_t_le_6=sum(th[t] for t in th if t <= 6) / n,
            frac_t_le_12=sum(th[t] for t in th if t <= 12) / n)
        log(k, "t hist frac", out["t_histogram"][str(k)]["count_frac"],
            "mean_t", out["t_histogram"][str(k)]["mean_t"])

    def exact_D(k, p):
        d = ord4_cache[p]; a = None; val = 1
        for e in range(d):
            if val == k % p: a = e; break
            val = (val * 4) % p
        if a is None: return None
        fac = factor_complete(4 ** p - k, cap=120000)
        if fac is None: return None
        qs = sorted(set(fac))
        big = [q for q in qs if q > p and (d == 0 or d % q != 0)]
        om = len(big); nu = sum(1 for q in big if q % d == a) if d >= 1 else 0
        phid = totient(d, spf) if d >= 1 else 0
        if not phid: return None
        D = Fraction(nu) - Fraction(om, phid)
        return dict(p=p, d=d, a=a, omega=om, nu=nu, phi=phid, D=str(D), D_float=float(D))

    low = {}
    for k in KS:
        low[str(k)] = {}
        rec_by_p = {p: (d, ph) for (p, d, ph, mu) in records[k]}
        for j in range(0, 4):
            lo, hi = 1 << j, 1 << (j + 1)
            ps = sorted(p for p, (d, ph) in rec_by_p.items() if lo <= d < hi and p <= 200000)
            rows = []; total = Fraction(0); complete = True
            for p in ps:
                if p <= 2000:
                    r = exact_D(k, p)
                    if r is None:
                        complete = False; rows.append(dict(p=p, d=rec_by_p[p][0], status="INCOMPLETE_FACTOR"))
                    else:
                        rows.append(r); total += Fraction(r["D"])
                else:
                    complete = False; rows.append(dict(p=p, d=rec_by_p[p][0], status="SKIPPED_p>2000"))
            low[str(k)][str(j)] = dict(block_d_range=[lo, hi - 1], adm_p_listed=ps,
                                       complete=complete,
                                       block_constant=str(total) if complete else None, rows=rows)
        log("low blocks k=", k, {j: low[str(k)][str(j)]["block_constant"] for j in range(4)})
    out["low_blocks"] = low

    cyc = []
    for d in range(1, 65):
        Phi = phi_cyclo(d); ph = totient(d, spf)
        row = dict(d=d, phi_d=ph, Phindigits=len(str(Phi)), log2Phi=math.log2(Phi),
                   check_3phi_le_Phi_le_5phi=bool(3 ** ph <= Phi <= 5 ** ph),
                   check_Phi_le_4d=bool(Phi <= 4 ** d - 1),
                   omega_bound_log2=math.floor(math.log2(Phi)),
                   omega_bound_mixed=min(2 * d, math.floor(ph * math.log(5) / math.log(2))))
        if d <= 36:
            fac = factor_complete(Phi, cap=200000)
            if fac is None:
                row["omega_actual"] = None; row["factor_complete"] = False
            else:
                row["omega_actual"] = len(set(fac)); row["factor_complete"] = True
                row["sum_p_over_logp_over_prime_divisors"] = sum(q / math.log(q) for q in set(fac))
                row["max_prime_divisor"] = max(set(fac))
        cyc.append(row)
    out["cyclotomic"] = cyc
    log("cyclotomic done; all checks:", all(r["check_3phi_le_Phi_le_5phi"] and r["check_Phi_le_4d"] for r in cyc))

    def Cbound_log10(d):
        ph = totient(d, spf)
        om = min(2 * d, math.floor(ph * math.log(5) / math.log(2)))
        log10_maxterm = d * math.log10(4) - math.log10(d) if d >= 2 else math.log10((3 * math.log(4) + math.log(2)) / math.log(3))
        return math.log10(1 + 1.0 / ph) + math.log10(max(om, 1)) + log10_maxterm
    cfit = {}
    for k in KS:
        last = out["checkpoints"][str(k)][-1]
        cfit[str(k)] = last["MainMu"] / last["lnX"]
    absrows = []
    for j in range(0, 13):
        lo, hi = 1 << j, 1 << (j + 1)
        logs = [Cbound_log10(d) for d in range(lo, hi)]
        mx = max(logs); log10Bj = mx + math.log10(sum(10 ** (x - mx) for x in logs))
        Xj_log = hi * math.log(4)
        row = dict(j=j, d_range=[lo, hi - 1], log10_Bj_abs_bound=log10Bj, lnX_at_Xj=Xj_log)
        for k in KS:
            row[f"MainMu_model_at_Xj_k{k}"] = cfit[str(k)] * Xj_log
            row[f"log10_ratio_Bj_over_MainMu_k{k}"] = log10Bj - math.log10(cfit[str(k)] * Xj_log)
        absrows.append(row)
    out["absolute_bound"] = absrows
    out["cfit_MainMu_over_lnX_at_XMAX"] = cfit
    log("absolute bound done; cfit", cfit)

    pois = {}
    for k in KS:
        last = out["checkpoints"][str(k)][-1]
        thr1 = last["MainMu"] / (last["log2X"] + 2)
        rows = [dict(j=b["j"], MainMu_j=b["MainMu"], N=b["N"], S_j=b["S"],
                     T_epsilon1_ratio=poisson_Eabs(b["MainMu"]) / thr1 if thr1 else None,
                     poisson_Eabs=poisson_Eabs(b["MainMu"])) for b in last["blocks"]]
        pois[str(k)] = dict(threshold_eps1=thr1, rows=rows)
    out["poisson_typical_at_XMAX"] = pois
    out["runtime_sec"] = time.time() - T0
    with open(args.out, "w") as f:
        json.dump(out, f, indent=1)
    log("wrote", args.out, "runtime", out["runtime_sec"])
    for k in KS:
        print(f"\n=== k={k} checkpoints ===")
        for cp in out["checkpoints"][str(k)]:
            print(f"X={cp['X']:>9} S={cp['S']:.4f} MainMu={cp['MainMu']:.4f} "
                  f"S/loglogX={cp['S']/math.log(cp['lnX']):.4f} MainMu/lnX={cp['MainMu']/cp['lnX']:.4f}")
        cp = out["checkpoints"][str(k)][-1]
        print(f"-- blocks at X={cp['X']} (thr eps=1: {cp['MainMu']/(cp['log2X']+2):.4f}) --")
        print(" j    N        S_j     MainMu_j  frac   T/thr   frac_p>X/2  frac_p>sqrtX")
        for b, prow in zip(cp["blocks"], pois[str(k)]["rows"]):
            print(f"{b['j']:>2} {b['N']:>8} {b['S']:8.4f} {b['MainMu']:9.4f} "
                  f"{b['MainMu']/cp['MainMu']:6.3f} {prow['T_epsilon1_ratio']:7.3f}   "
                  f"{b['MainMu_p_gt_halfX']/b['MainMu'] if b['MainMu'] else 0:7.3f}    "
                  f"{b['MainMu_p_gt_sqrtX']/b['MainMu'] if b['MainMu'] else 0:7.3f}")
    print("\n=== low blocks ===")
    for k in KS:
        for j in range(4):
            lb = low[str(k)][str(j)]
            print(k, "j=", j, "d in", lb["block_d_range"], "complete=", lb["complete"],
                  "const=", lb["block_constant"], "adm_p=", lb["adm_p_listed"][:20])
    print("\n=== absolute bounds (log10) ===")
    for r in absrows:
        print(r["j"], r["d_range"], f"log10Bj={r['log10_Bj_abs_bound']:.2f}",
              f"log10 ratio k18={r['log10_ratio_Bj_over_MainMu_k18']:.2f} k36={r['log10_ratio_Bj_over_MainMu_k36']:.2f}")

if __name__ == "__main__":
    main()
