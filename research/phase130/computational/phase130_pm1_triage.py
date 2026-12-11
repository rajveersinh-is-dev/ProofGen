"""Phase 130 bounded post-run triage (NOT part of the main signed_equid130 run).

Pollard p-1 with prime powers to B=10^7 (built-in powmod, bases 2,3,5),
90s deadline per target, on the three complete-prefix blockers:
k=6 p=211 and k=10 p=163 (Phase125 residuals), k=18 p=167 (Phase130
known factors divided out). Run from repo root:
    python -u research/phase130/computational/phase130_pm1_triage.py
"""
import json, math, time
from pathlib import Path

def sieve(n):
    s = bytearray(b"\x01") * (n + 1); s[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if s[i]: s[i*i:n+1:i] = b"\x00" * (((n - i*i)//i) + 1)
    return [i for i in range(2, n+1) if s[i]]

primes = sieve(10_000_000)
pps = []
for q in primes:
    pe = q
    while pe * q <= 10_000_000: pe *= q
    pps.append(pe)
print("prime powers <=1e7:", len(pps))

def pm1(n, deadline):
    for base in (2, 3, 5):
        a = base % n
        for pe in pps:
            a = pow(a, pe, n)
            g = math.gcd(a - 1, n)
            if 1 < g < n: return g, base
            if g == n: break
            if time.time() > deadline: return None, "timeout"
    return None, None

p125 = json.loads(Path("research/phase125/computational/signed_equid_evidence.json").read_text())
targets = []
for k, p in ((6, 211), (10, 163)):
    r = [x for x in p125["per_k"][str(k)]["adm_rec_by_p"] if x["p"] == p][0]
    targets.append((k, p, int(r["residual"])))
d130 = json.loads(Path("research/phase130/computational/signed_equid130.json").read_text())
r18 = [x for x in d130["per_k"]["18"]["adm_rec_by_p"] if x["p"] == 167][0]
N18 = 4**167 - 18
rem = N18
for fs in r18["known_factors"]:
    f = int(fs)
    while rem % f == 0: rem //= f  # NOTE: known_factors stored with multiplicity in 130 JSON? verify below
targets.append((18, 167, rem))
print("k18 p167 known_factors:", r18["known_factors"], "residual bits:", rem.bit_length())
# sanity: known product * rem == N ?
kp = 1
for fs in r18["known_factors"]: kp *= int(fs)
print("k18 known*rem==N:", kp * rem == N18)
for k, p, m in targets:
    t = time.time()
    g, base = pm1(m, t + 90)
    print(f"k={k} p={p} bits={m.bit_length()} pm1_B=1e7: factor={g} base={base} secs={time.time()-t:.1f}", flush=True)
