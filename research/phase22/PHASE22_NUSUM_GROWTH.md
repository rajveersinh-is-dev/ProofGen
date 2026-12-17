# Phase 22 (S2) — νSum Growth (Signed Equidistribution, Truncated)

**Scope.** Base 4, even `k`, Erdős Problem 479. This report tests the growth of the
signed/equidistributed count

```
νSum(X) = Σ_{p ∈ P_k, p ≤ X} ν_p(k)   vs   (1/2)·Main(X),
Main(X) = Σ_{p ∈ P_k, p ≤ X} ω_p / φ(d_p),
```

where `P_k = {odd primes p ∤ k : ord_p(k) = ord_p(4)}`, `d_p = ord_p(4)`,
`a_p` is the unique `a ∈ [0, d_p)` with `4^a ≡ k (mod p)`,
`ω_p = #{prime q | 4^p − k : q > p, q ∤ d_p}`, and
`ν_p(k) = #{such q : q ≡ a_p (mod d_p)}`.

Exact `ν_p` requires factoring `4^p − k`, infeasible at the `p` ranges below.
All ν quantities here are therefore **truncated**:

```
ν_p^Q = #{prime q ∈ (p, Q] : q ∤ d_p, q | 4^p − k, q ≡ a_p (mod d_p)},
νSum_Q(X) = Σ_{p ∈ P_k, p ≤ X} ν_p^Q     [COMPUTED truncated lower bound],
```

so `ν_p^Q ≤ ν_p` and `νSum_Q(X) ≤ νSum(X)` termwise. Two Q regimes are reported
from the same sieve hits: **staged** `Q_X = min(10X, 10^6)` and **fixed**
`Q = 10^6` (the latter is exactly Phase 17's `nu_sum_trial`).

**Deliverables.**

- `research/phase22/computational/phase22_nusum.py` — computation (stdlib only;
  admissible set, BSGS `a_p`, and the base-4 DLP marking sieve adapted from
  `research/phase17/computational/phase17_hd_divergence2.py`);
- `research/phase22/computational/phase22_nusum.json` — machine-readable output;
- this report.

**Run.** `python research/phase22/computational/phase22_nusum.py`
(defaults `X_MAX = 10^6`, `QMAX = 10^6`, `k ∈ {10, 18, 36, −6, −30}` — the
Phase 17 set, so adm counts cross-check directly; `k = 6, 12` from the task list
omitted for the time budget / no Phase 17 reference). Runtime 25.45 s,
exit code 0, zero inconsistencies.

## Method and the denominator `main_lb`

- **Admissible set / DLP marking.** For each odd prime `q ≤ 10^6`,
  `D = ord_q(4)` and the solution of `4^a ≡ k (mod q)` in `⟨4⟩` (direct
  enumeration for `D ≤ 4096`, shared baby-step/giant-step otherwise) give
  `q | 4^p − k ⟺ p ≡ a (mod D)`, swept as an arithmetic progression over the
  admissible `p ≤ 10^6`. Every hit is re-verified by `pow(4, p, q) == k mod q`
  inside the valuation computation.
- **`main_lb^Q(X)` (rigorous ω lower bound, Phase 17 formula).**
  `main_lb^Q(X) = Σ_p ω_lb^Q(p)/φ(d_p)` with
  `ω_lb^Q(p) = ω_p^Q + 1_{rem_Q(p) > 1 certified}`, where
  `rem_Q(p) = (4^p − k)/T_Q(p)` and `T_Q(p)` is the exact Q-trial part
  `2^{v_2} Π q^{v_q}` (valuations by successive powmod tests, cap 8;
  `v_2(4^p − k) = v_2(k)` here since `v_2(|k|) ≤ 2 < 2p`).
  `bit_length(T_Q(p)) < bit_length(4^p − k)` certifies `rem_Q(p) > 1` without
  forming `4^p − k`; a prime factor of `rem_Q(p)` then exceeds `Q ≥ p, d_p`,
  so it is counted by `ω_p` but invisible to trial division, justifying the
  `+1`. Hence `ω_lb^Q(p) ≤ ω_p` and `main_lb^Q(X) ≤ Main(X)` rigorously.
  This applies Phase 17's large-`p` formula at every `p`; it omits only
  Phase 17's complete-factorization (bounded Pollard-Brent) refinement at the
  few small completely-factored `p`, so `main_lb` here is `≤` Phase 17's
  `main_lower_bound` termwise (verified below; difference `∈ [−0.4205, 0]`).
- **Ratios.** `ratio = νSum_Q(X) / main_lb^Q(X)` is a ratio of *two lower
  bounds* for the two sides of the signed hypothesis. It is **not** a rigorous
  bound on the true ratio `νSum(X)/Main(X)` in either direction (see caveats).

## Cross-validation (all zero mismatches)

| Check | Result |
|---|---|
| `a_p` / order verification in admissible computation | 0 failures |
| `adm_count` vs Phase 17 JSON, all 5 k × 7 checkpoints | **0 mismatches** (35/35) |
| Trial-hit lists vs direct `pow(4,p,q)` over all odd `q ≤ 10^6`, admissible `p ≤ 500` (117 pairs) | **0 hit mismatches** |
| `ν_p^Q` vs direct `pow(4,p,q)`, same 117 pairs, at `Q = 10^6` and every staged `Q_X` | **0 ν mismatches** |
| `νSum_{10^6}(X)` vs Phase 17 `nu_sum_trial`, all 5 k × 7 checkpoints | **0 mismatches** |
| Valuation cap reached (`v_q ≥ 8`) | 0 hits (9 pairs have `rem = 1` after trial division, correctly get no `+1`) |
| `main_lb^{fixed}(X) − Phase17.main_lower_bound(X)` | `∈ [−0.4205, 0]`; `= 0` for `k = 10`, constant per other k from `X = 10^3` on (the omitted complete-`p` refinement at tiny `p` only) |

## Results

Every ν count below is labelled **[COMPUTED truncated lower bound]**; νSum ≤ νSum
true, so `νSum_Q ≥ main_lb/2` at a checkpoint would be *evidence* (not proof) for
the signed hypothesis there. In fact the truncation turns out to be extremely
lossy in count terms: across all five `k` there are only **7 truncated ν hits in
total up to X = 10^6**, at `p ≤ 137`:

| k | (p, d_p, a_p) → ν-hit primes q ≤ 10^6 |
|---|---|
| 10 | (13, 6, 5) → {641} |
| 18 | (137, 34, 21) → {191} |
| 36 | (11, 5, 4) → {79}; (47, 23, 20) → {227} |
| −6 | (5, 2, 1) → {103} |
| −30 | (23, 11, 2) → {79}; (79, 39, 23) → {179} |

Consequently staged and fixed νSum are numerically identical at every checkpoint
≥ 10^3 (all hit primes are `≤ 641 ≤ Q_X` already at `X = 10^3`), and νSum_Q is
**constant** from `X = 10^3` to `10^6` for every `k`, while `main_lb` keeps
growing, so every ratio decreases strictly at every checkpoint.

### k = 10

| X | Q_staged | adm_count | νSum_staged | main_lb_staged | ratio_staged | νSum_fixedQ | main_lb_fixedQ | ratio_fixedQ |
|---|---|---|---|---|---|---|---|---|
| 1000 | 10000 | 39 | 1 | 1.6967 | 0.5894 | 1 | 1.9861 | 0.5035 |
| 10000 | 100000 | 290 | 1 | 2.1811 | 0.4585 | 1 | 2.4198 | 0.4133 |
| 50000 | 500000 | 1124 | 1 | 2.4696 | 0.4049 | 1 | 2.6261 | 0.3808 |
| 100000 | 1000000 | 2086 | 1 | 2.6987 | 0.3706 | 1 | 2.6987 | 0.3706 |
| 200000 | 1000000 | 3903 | 1 | 2.7833 | 0.3593 | 1 | 2.7833 | 0.3593 |
| 500000 | 1000000 | 9064 | 1 | 2.8612 | 0.3495 | 1 | 2.8612 | 0.3495 |
| 1000000 | 1000000 | 17139 | 1 | 2.9116 | 0.3434 | 1 | 2.9116 | 0.3434 |

### k = 18

| X | Q_staged | adm_count | νSum_staged | main_lb_staged | ratio_staged | νSum_fixedQ | main_lb_fixedQ | ratio_fixedQ |
|---|---|---|---|---|---|---|---|---|
| 1000 | 10000 | 35 | 1 | 1.2541 | 0.7974 | 1 | 1.5611 | 0.6406 |
| 10000 | 100000 | 242 | 1 | 1.8390 | 0.5438 | 1 | 1.9432 | 0.5146 |
| 50000 | 500000 | 1009 | 1 | 2.1078 | 0.4744 | 1 | 2.1374 | 0.4679 |
| 100000 | 1000000 | 1883 | 1 | 2.2161 | 0.4512 | 1 | 2.2161 | 0.4512 |
| 200000 | 1000000 | 3532 | 1 | 2.2808 | 0.4384 | 1 | 2.2808 | 0.4384 |
| 500000 | 1000000 | 8103 | 1 | 2.3554 | 0.4246 | 1 | 2.3554 | 0.4246 |
| 1000000 | 1000000 | 15296 | 1 | 2.4051 | 0.4158 | 1 | 2.4051 | 0.4158 |

### k = 36

| X | Q_staged | adm_count | νSum_staged | main_lb_staged | ratio_staged | νSum_fixedQ | main_lb_fixedQ | ratio_fixedQ |
|---|---|---|---|---|---|---|---|---|
| 1000 | 10000 | 70 | 2 | 3.7088 | 0.5393 | 2 | 4.6440 | 0.4307 |
| 10000 | 100000 | 495 | 2 | 5.2568 | 0.3805 | 2 | 5.6768 | 0.3523 |
| 50000 | 500000 | 2041 | 2 | 6.0725 | 0.3294 | 2 | 6.1627 | 0.3245 |
| 100000 | 1000000 | 3819 | 2 | 6.3337 | 0.3158 | 2 | 6.3337 | 0.3158 |
| 200000 | 1000000 | 7190 | 2 | 6.4907 | 0.3081 | 2 | 6.4907 | 0.3081 |
| 500000 | 1000000 | 16558 | 2 | 6.6610 | 0.3003 | 2 | 6.6610 | 0.3003 |
| 1000000 | 1000000 | 31267 | 2 | 6.7682 | 0.2955 | 2 | 6.7682 | 0.2955 |

### k = −6

| X | Q_staged | adm_count | νSum_staged | main_lb_staged | ratio_staged | νSum_fixedQ | main_lb_fixedQ | ratio_fixedQ |
|---|---|---|---|---|---|---|---|---|
| 1000 | 10000 | 39 | 1 | 2.2333 | 0.4478 | 1 | 2.3843 | 0.4194 |
| 10000 | 100000 | 276 | 1 | 2.6807 | 0.3730 | 1 | 2.8291 | 0.3535 |
| 50000 | 500000 | 1142 | 1 | 3.0017 | 0.3331 | 1 | 3.0261 | 0.3305 |
| 100000 | 1000000 | 2129 | 1 | 3.0987 | 0.3227 | 1 | 3.0987 | 0.3227 |
| 200000 | 1000000 | 4022 | 1 | 3.1677 | 0.3157 | 1 | 3.1677 | 0.3157 |
| 500000 | 1000000 | 9262 | 1 | 3.2444 | 0.3082 | 1 | 3.2444 | 0.3082 |
| 1000000 | 1000000 | 17452 | 1 | 3.2962 | 0.3034 | 1 | 3.2962 | 0.3034 |

### k = −30

| X | Q_staged | adm_count | νSum_staged | main_lb_staged | ratio_staged | νSum_fixedQ | main_lb_fixedQ | ratio_fixedQ |
|---|---|---|---|---|---|---|---|---|
| 1000 | 10000 | 39 | 2 | 2.4026 | 0.8324 | 2 | 2.5520 | 0.7837 |
| 10000 | 100000 | 260 | 2 | 2.7752 | 0.7207 | 2 | 2.9285 | 0.6829 |
| 50000 | 500000 | 1079 | 2 | 3.0985 | 0.6455 | 2 | 3.1403 | 0.6369 |
| 100000 | 1000000 | 2063 | 2 | 3.2214 | 0.6209 | 2 | 3.2214 | 0.6209 |
| 200000 | 1000000 | 3816 | 2 | 3.2836 | 0.6091 | 2 | 3.2836 | 0.6091 |
| 500000 | 1000000 | 8837 | 2 | 3.3603 | 0.5952 | 2 | 3.3603 | 0.5952 |
| 1000000 | 1000000 | 16887 | 2 | 3.4128 | 0.5860 | 2 | 3.4128 | 0.5860 |

## Growth fits (log–log slopes)

Fits over all 7 checkpoints (positive values). "log–log slope" is
`log(series)` vs `log(X)`; νSum_Q is constant, so its slope is exactly 0
(`r²` undefined for a constant series).

| k | νSum_staged slope | νSum_fixedQ slope | main_lb_staged slope | main_lb_fixedQ slope | main_lb_fixedQ vs loglog X slope | S(X) slope |
|---|---|---|---|---|---|---|
| 10 | 0.0000 | 0.0000 | 0.0799 | 0.0544 | 1.3400 | 0.0439 |
| 18 | 0.0000 | 0.0000 | 0.0916 | 0.0616 | 1.2247 | 0.0691 |
| 36 | 0.0000 | 0.0000 | 0.0853 | 0.0534 | 3.0780 | 0.0737 |
| −6 | 0.0000 | 0.0000 | 0.0568 | 0.0457 | 1.3124 | 0.0463 |
| −30 | 0.0000 | 0.0000 | 0.0522 | 0.0418 | 1.2538 | 0.0533 |

So **[COMPUTED truncated lower bound]** νSum_Q has zero growth on
`[10^3, 10^6]` for every `k` (no new hits at all for `137 < p ≤ 10^6`),
whereas `main_lb` grows slowly (log–log slopes `≈ 0.04–0.09`, consistent with
Phase 17's `log log X`-type growth). The ratio `νSum_Q/main_lb` is therefore
**not trending toward ≥ 1/2**; it declines monotonically for every `k`.

## Is the ratio ≥ 1/2?

- At `X = 10^3` the staged ratio is `≥ 1/2` for 4/5 values of `k` (all but
  `k = −6`, 0.4478). This early "pass" is partly an artefact of staging: the
  staged denominator uses the smaller `Q_X`, so `main_lb_staged < main_lb_fixed`
  for `X < 10^5` while the (tiny) ν hits are already captured. Against the
  fixed-`Q` Phase 17 denominator the `X = 10^3` ratios are
  0.5035, 0.5916, 0.3949, 0.4043, 0.7578 (k = 10, 18, 36, −6, −30 divided by
  Phase 17 `main_lower_bound` at their respective checkpoints — recomputed in
  the JSON as `ratio_fixedQ_over_phase17_main_lb`; at `X = 10^6` these are
  0.3434, 0.3946, 0.2782, 0.2954, 0.5714).
- At `X = 10^6` (staged = fixed, `Q_X = 10^6`): ratio `≥ 1/2` **only for
  `k = −30`** (0.5860; 0.5714 against Phase 17's denominator). The other four
  are 0.3434 (10), 0.4158 (18), 0.2955 (36), 0.3034 (−6) — all below 1/2 and
  falling.

## Why this does not refute the true signed hypothesis (caveats)

1. **The omitted `q > Q` part is the same order as the threshold.**
   For the overwhelming majority of admissible `p`, `4^p − k` has a large
   prime factor in the cofactor `rem_Q` (typically `rem_Q` itself prime).
   Under equidistribution that prime hits the class `a_p (mod d_p)` with
   probability `1/φ(d_p)`, so the expected omitted contribution to νSum is
   `≈ Σ_p ω_rem(p)/φ(d_p) ≈ S(X)`, which at `X = 10^6` is
   2.6579, 1.6619, 3.2582, 2.3638, 2.0904 (k = 10, 18, 36, −6, −30) — the same
   order as `main_lb/2` itself (1.4558, 1.2026, 3.3841, 1.6481, 1.7064).
   The truncated shortfalls at `X = 10^6` (−0.46, −0.20, −1.38, −0.65, +0.29)
   are all well inside this expected omitted mass. Omitted hits are not
   hypothetical: Phase 17's complete factorizations already give, for
   `k = 36`, `ν = 3` summed over just the completely factored small `p`,
   exceeding our truncated total of 2 over *all* `p ≤ 10^6` — i.e. at least
   one true ν-hit with `q > 10^6` is already known.
2. **Expectation check.** Under equidistribution `E[νSum_Q] ≈ main_trial^Q`
   (each trial ω-hit lands in class `a_p` with probability `1/φ(d_p)`).
   At `Q = 10^6`, `X = 10^6`: observed νSum_Q = 1, 1, 2, 1, 2 (total 7) vs
   `main_trial^{fixedQ}` = 1.7537, 1.2432, 4.4266, 2.1824, 1.5724 (total
   11.18). The deficit is within Poisson-scale noise for such tiny counts
   (the largest, `k = 36`: 2 observed vs 4.43 expected). Likewise zero *new*
   hits in `10^3 < p ≤ 10^6` has expected count
   `Δmain_trial ≈ 0.23 + 0.21 + 0.81 + 0.26 + 0.22 ≈ 1.73` across the five
   `k` (probability `≈ e^{−1.73} ≈ 18%` under a Poisson heuristic) — mildly
   unlucky, not anomalous.
3. **Both sides are lower bounds.** `main_lb ≤ Main`, so even
   `νSum_Q ≥ main_lb/2` would not rigorously imply `νSum ≥ Main/2`, and
   `νSum_Q < main_lb/2` does not refute it. The computation can only ever
   *support* the hypothesis at a checkpoint (when the truncated count already
   clears half the lower-bound main term, as `k = −30` does at all
   checkpoints and the others do only at `X = 10^3`), never refute it.

## Verdict

**Overall: WEAK** — on the truncated data the literal test
`νSum_Q(X) ≥ main_lb^Q(X)/2` is **[CONTRADICTED(truncated)] at `X = 10^6` for
`k = 10, 18, 36, −6`** (ratios 0.34, 0.42, 0.30, 0.30, all strictly decreasing
from `X = 10^3`, with νSum_Q completely flat — log–log slope exactly 0), and
**passes only for `k = −30`** (0.586). The truncated counts provide no support
for the signed hypothesis beyond that single case; but per caveats 1–3 above
this is **not a contradiction of the true signed hypothesis**: with only
1–2 truncated hits per `k`, Poisson noise dominates, and the omitted
`q > 10^6` contributions have expected size `≈ S(X)`, comparable to the
`Main/2` threshold itself. A decisive test would need the residue class of
the large cofactor prime(s) of `4^p − k` (i.e. partial information beyond
trial division to `10^6`), or a theoretical equidistribution input — exactly
the gap Phase 17/18's roadmap identifies. Within the truncated observable,
the hypothesis has no growing support: no new ν hits appear for any
`137 < p ≤ 10^6`.
