# Phase 42 — Large-Tail Data (S2 Large-Tail Computer)

Exact computation of `|largeBadSetFour k X|` for
`k ∈ {36, 18, 10, 6, -30, 0, 1, -1}` and `X ∈ {10⁴, 10⁵, 10⁶, 10⁷}`.

Deliverables: `research/phase42/computational/phase42_largetail.py` (stdlib only),
`research/phase42/computational/phase42_largetail.json` (full machine-readable results),
this file. No Lean files were edited.

## 1. Definition computed

Exactly as in `ProofGen/Erdos479/Phase41UB.lean:347-351` (`log` = natural log;
**no admissibility condition**):

```
largeBadSetFour k X = { p prime, 3 ≤ p ≤ X :
    ∃ prime ℓ,  ℓ > √X·log X,  ℓ | t_p = (p−1)/2,  and
    4^(t_p/ℓ) ≡ 1  or  k^(t_p/ℓ) ≡ 1  (mod p) }.
```

Write `Bad4(X)`, `Badk(X)` for the parts triggered by `4` resp. `k` (with the
same large `ℓ`); the set is `Bad4 ∪ Badk`.

## 2. Method

- **Sieve / SPF.** Bytearray slice sieve for all primes `p ≤ 10⁷`; smallest-prime-factor
  array up to `5·10⁶ = max t_p` (`array('I')`, decreasing-prime strided slice assignment,
  validated against naive trial division for `n ≤ 5000`).
- **Largest-prime-factor reduction (main pass).** For a checkpoint `X`, put
  `Z = √X·log X`. Then `Z² = X(log X)² > X/2 ≥ t_p` (ratio `Z²/(X/2) = 2(log X)² ≥ 169`
  at the checkpoints), so `t_p` has **at most one** prime divisor `> Z`, and it must be the
  largest prime factor `L(p)` of `t_p`. Hence, with `m_p = t_p/L(p)`,
  `p` is counted iff `p ≤ X`, `L(p) > Z`, and `pow(4,m_p,p)=1` or `pow(k,m_p,p)=1`.
  One pass over all `p ≤ 10⁷` (SPF factorisation of `t_p`, one powmod per base) builds
  per-base candidate lists `(p, L(p))`, filtered per checkpoint by `p ≤ X`, `L(p) > Z_X`.
  Exact shortcuts (all cross-checked by §2 direct run): `k=1` always triggers;
  `k=-1` triggers iff `m_p` even (`p>2`); `k=0` or `p|k` never triggers (`pow = 0`, `m_p ≥ 1`).
- **Independent direct cross-check.** For every `(X,p)` the script re-factors `t_p`,
  iterates over *all* distinct prime divisors `ℓ > Z_X`, and evaluates generic built-in
  `pow` for base `4` and every `k` — no reduction, no shortcuts. **All 32 main cards agree
  exactly with the direct cards** (asserted in the script; per-pair values in the JSON
  under `cross_validation_direct_vs_main`). The counts for `k=1,-1,0` at `X ≤ 10⁶` also
  agree with the independent S1 script `research/phase42/computational/verify_large_tail.py` (part B).
- **π(X) validation.** Computed `π(10⁴)=1229`, `π(10⁵)=9592`, `π(10⁶)=78498`,
  `π(10⁷)=664579` — all match the known values. (π(X) includes `p=2`; the set only counts
  `p ≥ 3`. The headline ratio uses `π(X)` as specified; `card/(π(X)−1)` is also in the JSON.)
- **Float-threshold safety.** Distances from `Z_X` to the nearest integer are
  `0.034, 0.29, 0.49, 0.11` at the four checkpoints — far above double-precision error,
  so `ℓ > Z_X` is unambiguous.

### Order-characterisation check

If `p` is counted via a large `ℓ` and base `a ∈ {4,k}` with `p ∤ a`, then
`ord_p(a) | t_p/ℓ`, so `ord_p(a) ≤ t_p/ℓ < (X/2)/Z_X = √X/(2 log X) =: B_X`.
`ord_p(4)` always divides `t_p` (`4^t = 2^(p−1) = 1`); `ord_p(k)` divides `p−1 = 2t`.
Both are computed exactly by reduction over the distinct prime factors (`ord_p(1)=1`,
`ord_p(-1)=2` for `p>2`; `None` iff `p|k`, which can never trigger).
For **every** counted `p` the script verifies `ord_p(4) < B_X` **or** `ord_p(k) < B_X`
(in fact the triggering-side bound in each part). Result: **0 violations in all 32 cases.**

## 3. Checkpoint constants

| X | Z = √X·log X | B = √X/(2 log X) | π(X) (known ✓) |
|---|---|---|---|
| 10⁴ | 921.034037 | 5.428681 | 1229 |
| 10⁵ | 3640.706700 | 13.733597 | 9592 |
| 10⁶ | 13815.510558 | 36.191207 | 78498 |
| 10⁷ | 50969.893801 | 98.097124 | 664579 |

## 4. Results

`card` = `|largeBadSetFour k X|`; ratios are `card/π(X)` and `card·log X/X`.
`Bad4` is **0 at every checkpoint for every k** (see §5 caveat); intersection `Bad4 ∩ Badk` is therefore 0 throughout.

| k | card at X = 10⁴, 10⁵, 10⁶, 10⁷ | card/π(X) at 10⁴, 10⁵, 10⁶, 10⁷ | card·logX/X at 10⁴, 10⁵, 10⁶, 10⁷ |
|---|---|---|---|
| 36 | 0, 0, 0, **3** | 0, 0, 0, 4.514×10⁻⁶ | 0, 0, 0, 4.835×10⁻⁶ |
| 18 | 0, 0, 0, 0 | 0, 0, 0, 0 | 0, 0, 0, 0 |
| 10 | 0, 0, 0, 0 | 0, 0, 0, 0 | 0, 0, 0, 0 |
| 6 | 0, 0, 0, **3** | 0, 0, 0, 4.514×10⁻⁶ | 0, 0, 0, 4.835×10⁻⁶ |
| −30 | 0, 0, 0, 0 | 0, 0, 0, 0 | 0, 0, 0, 0 |
| 0 | 0, 0, 0, 0 | 0, 0, 0, 0 | 0, 0, 0, 0 |
| 1 | 149, 1730, 18557, 187005 | 0.121237, 0.180359, 0.236401, 0.281389 | 0.137234, 0.199174, 0.256374, 0.301416 |
| −1 | 36, 586, 7183, 77719 | 0.0292921, 0.0610926, 0.0915055, 0.116945 | 0.0331572, 0.0674657, 0.0992368, 0.125268 |

Decomposition: for `k=±1`, `Badk = card` and `Bad4 = 0`; for `k=0`, `Badk ≡ 0`
(`0^m ≡ 0`) so `card = Bad4 = 0` in range; for `k=6,36` at `X=10⁷`, `Badk = 3`, `Bad4 = 0`;
all other `(k,X)` have `Bad4 = Badk = 0`. As a sanity check that the pow tests are not
vacuously failing, the *unfiltered* (by `Z_X`) candidate counts over `p ≤ 10⁷` using
`L(p)` are nonzero: `|{p : 4^{m_p}=1}| = 1546`, and for `k = 36,18,10,6,-30`:
`1494, 930, 815, 812, 826` respectively. The checkpoint filter `L(p) > Z_X` (with
`p ≤ X`) removes all of them in range except the three `k=6,36` primes below.

### The three nonzero exceptional primes (X = 10⁷, k = 6 and k = 36)

Both `k=6` and `k=36` give exactly these three primes (recorded in the JSON,
`counted_detail`). Note `ord_p(4) ≮ B` here — the count is via `ord_p(k)`, showing the
“or” in the order characterisation is essential:

| p | t=(p−1)/2 | ℓ | m=t/ℓ | ord_p(k), k=6 / 36 | ord_p(4) |
|---|---|---|---|---|---|
| 3154757 | 1577378 | 71699 | 22 | 11 | 1577378 |
| 7383359 | 3691679 | 85853 | 43 | 43 | 3691679 |
| 8387947 | 4193973 | 66571 | 63 | 63 | 1397991 |

Here `B_{10⁷} = 98.097124`, and indeed `ord_p(k) ≤ m < B` while `ord_p(4) > B`.
Manually spot-checked: `2t+1=p`, `ℓ|t`, `6^m ≡ 36^m ≡ 1 (mod p)`, `4^m ≢ 1 (mod p)`.

### Order verification summary

- Violations of `ord_p(4) < B_X ∨ ord_p(k) < B_X` over all counted `p`: **0** (all 32 cases).
- `max ord_p(k)` over `Badk`-counted `p`: `63` for `(k,X) = (6,10⁷), (36,10⁷)` (the table above);
  `1` for `k=1` and `2` for `k=-1` at every checkpoint; `None`/vacuous elsewhere (`Badk` empty).
- `max ord_p(4)` over `Bad4`-counted `p`: vacuous (`None`) at every checkpoint, since the
  checkpoint-filtered `Bad4` is empty throughout the computed range — the `ord_p(4)` values
  shown in the table above are for `Badk`-counted primes, included to exhibit the disjunction.

## 5. Interpretation

- **k ∉ {±1}** (`36,18,10,6,-30,0`): card is `0` at `X ≤ 10⁶` and `≤ 3` at `X=10⁷`;
  `card/π(X) ≤ 4.514×10⁻⁶` and `card·logX/X ≤ 4.835×10⁻⁶` at `10⁷`. (The sequence is
  trivially not monotone — it starts at 0 — but its magnitude is at most a handful of
  primes against `π(10⁷)=664579`.) Mechanism: a counted prime needs a triggering order
  `< B_X = √X/(2 log X)`, i.e. `p | a^d−1` for some `d < B_X` and `a∈{4,k}` (for `k=0`
  only `a=4` can trigger); the number of such primes is `o(π(X))` since there are
  `≪ B_X` relevant `d` and `ω(a^d−1) ≪ d/log d` of them each, totalling `≪ B_X²/log B_X ≪ X/log X`.
- **k = 1**: `1^m ≡ 1` always, so the set is *exactly* `{p ≤ X : t_p has a prime factor > Z_X}`.
  The ratio **strictly increases** `0.121 → 0.180 → 0.236 → 0.281`; the order bound is vacuous
  (`ord_p(1)=1`). Heuristic (Dickman, `u = log(X/2)/log Z_X → 2`): the proportion tends to a
  positive constant (`1−ρ(2)=ln 2` for random `t_p`) — certainly not to `0`.
- **k = −1**: `ℓ > Z_X ≥ 921` is odd, so `(−1)^m ≡ 1` iff `m` is even iff `v₂(t_p) ≥ 1` iff
  `p ≡ 1 (mod 4)`; the set is `{p ≤ X : p ≡ 1 (4), t_p has a prime factor > Z_X}` (plus `Bad4`,
  empty in range). The ratio **strictly increases** `0.029 → 0.061 → 0.092 → 0.117`;
  again the order bound is vacuous (`ord_p(−1)=2`).
- `Bad4 = 0` at the checkpoints is a **finite-range observation only** (1546 unfiltered
  `4`-candidates exist with `p ≤ 10⁷`); it is not claimed for larger `X`, where `Bad4` primes
  with `ord_p(4) < B_X` and a large prime factor of `t_p` may well appear — still `o(π(X))`
  by the same order/divisor mechanism.

## 6. Verdict

> **[card/π(X) → 0 for k ∉ {±1} | NOT → 0 for k = ±1]**

Finite-range evidence: for `k ∈ {36,18,10,6,-30,0}` the card is `0` at all checkpoints
`X ≤ 10⁶` and at most `3` (`card/π(X) ≤ 4.514×10⁻⁶`) at `X=10⁷`; for `k=±1` the ratio is
`≥ 0.117` at `X=10⁷` and strictly increasing over the checkpoints. The limit itself is a
theory statement (order characterisation verified above + divisor counting for
`k ∉ {±1}`; exact large-prime-factor characterisations for `k=±1`), not something a finite
computation proves on its own.

## 7. Reproducibility

```
python research\phase42\computational\phase42_largetail.py
```

Stdlib only (Python 3.15.2 here). Runtime ≈ 7 s (sieve 0.4 s, SPF 0.3 s, main pass ≈ 3.5 s,
filter+orders ≈ 0.5 s, direct cross-check ≈ 2.2 s; exact timings recorded in the JSON).
The script asserts: SPF correctness (`n ≤ 5000`), `π(X)` against known values, main-vs-direct
card equality for all 32 `(k,X)` pairs, and zero order-bound violations. Output:
`phase42_largetail.json` (per-`(k,X)` card, `card/π`, `card·logX/X`, `Bad4/Badk`/intersection,
order maxima, direct-card cross-check, trends, verdict).
