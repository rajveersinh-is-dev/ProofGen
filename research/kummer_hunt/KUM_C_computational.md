# KUM_C — Computational hunt for the Kummer remainder `KummerCharRemainder172`

**Lens:** computation / experiment. **Status: EVIDENCE ONLY, never proof.**
All counts and divisibility/power tests below are exact integer arithmetic
(sieves, `pow(a,e,p)` in Python, discrete logs by brute force / quotient
subgroup search). Floats are used only to display norms of algebraic
integers that are built from exact integer class-counts `c_t`.
No Lean file was edited; nothing here is a proof of
`KummerCharRemainder172`, `KMNCharRemainder169`, or Erdős 479.

Scripts + JSON (all in `research/kummer_hunt/`, stdlib Python only):

- `kummer_survey.py` → `kummer_survey.json` — canonical sizes of `S_j`,
  `dev4/devk`, trivial vs `√N` comparisons, full level-range sums, `k=6,10`.
- `trend_large.py` → `trend_large.json` — canonical trend to `X=10⁶` for
  `(a,l) ∈ {(4,3),(4,5),(6,3)}` (quotient method).
- `twist_experiment.py` → `twist_experiment.json` — canonical vs random vs
  adversarial per-`p` unit twists (`l=3,a=4`), generator realisation.
- `choice_bias.py` → `choice_bias.json` — decomposition by least primitive
  root `g₀(p)`; intrinsic split/order deviations; random-choice level sums.
- `split_indicator_test.py` → `split_indicator_results.json` — three methods
  (M1 full dlog, M2 quotient dlog, M3 intrinsic power tests), Parseval,
  non-determination exhibit, Phase-187 `dlog₄(k)` existence counts.
- `intrinsic_levelrange.py` → `intrinsic_levelrange.json` — choice-free
  split-deviation summed over the full level range.
- `extract_tables.py` — prints the tables quoted below.

Run: `uv run python research/kummer_hunt/<script>.py` (each <1 min except
`trend_large.py`, ~1 min).

---

## 0. What is being measured (exact definitions)

From `Phase172RemainderSplit.lean:133-163`, with
`kummerCharSum169 X ℓ a E j = Σ_{p∈apFinset169 X ℓ E} (powResidueVal169 p ℓ a)^j`
(`Phase169AvgCheb.lean:330`):

```
kummerDev172 X ℓ k =
  (2ℓ)⁻¹ Σ_{j∈[0,2ℓ)\{0,ℓ}} ‖S_j(4)‖  +  (2ℓ)⁻¹ Σ_{j∈[0,2ℓ)\{0}} ‖S_j(k)‖
KummerCharRemainder172 k :  ∃C>0, ∃X₀, ∀X≥X₀,
  Σ_{ℓ prime, 3≤ℓ≤√X·logX} kummerDev172 X ℓ k ≤ C·X/(logX)²
```

`apFinset169 X ℓ E = {p≤X prime : p∉E, 2ℓ∣p−1}`. Phase 97/128 give
`E4' ℓ k ⊆ {2,ℓ}` and `Ek' ℓ k ⊆ {2,ℓ} ∪ pf(k)` unconditionally; AP primes
satisfy `2ℓ∣p−1`, hence are `≠2,ℓ`, and for the `k` used here
(`k=6,10`) no prime divisor of `k` lies in AP for `ℓ≥3`
(`(3−1)/2=1`, `(5−1)/2=2`). So in all computations below
`AP = {p≤X prime : 2ℓ∣p−1}` (with `p∤a` enforced), and the exceptional-set
effect is `0` at these parameters (in general `O(1)` primes, listed as a
caveat for the largest `ℓ` where `N` is tiny).

**Canonical proxy used for `S_j`.** `powResidueVal169 p ℓ a` in Lean is
`Classical.choose` of `exists_powResidueVal169`, whose *spec*
(`powResidueVal169_spec`, `Phase169AvgCheb.lean:282-287`) is only

```
z^(2ℓ)=1,   (z=1 ↔ a^((p−1)/(2ℓ))=1 in ZMod p),   (a=4 → z^ℓ=1).
```

It does **not** specify which primitive character / generator of
`(ZMod p)ˣ` is used at each `p`. For computation I fix one definite,
spec-satisfying choice — the **least primitive root** `g₀(p)` — and set
`t_p(a)=dlog_{g₀(p)}(a) mod p`, `r_p = t_p mod 2ℓ`,
`S_j = Σ_p ζ_{2ℓ}^{j·r_p}`, with exact class counts
`c_t=#{p : r_p=t}`. I then compare against (i) seeded random generator
choices `g₀(p)^{u_p}` (one `u_p` per `p`, shared across all `ℓ,a`, as in
Lean's construction where the generator is drawn from `(ZMod p)ˣ` alone),
and (ii) adversarial per-`p` unit twists. This choice-dependence turns out
to be the main phenomenon (Ideas 1–2).

Note `Σ_j‖S_j‖/ℓ` in the tasking is `2×` the corresponding
`(2ℓ)⁻¹`-weighted part of `kummerDev172`; tables give `kummerDev172`
exactly as defined.

---

## 1. Results

### T1. Small `ℓ`, canonical (least-root) choice, `k=6` (`dev4` depends only on `a=4`, hence identical for `k=10`; `devk` for `k=10` is similar, see JSON)

`dev4=(2ℓ)⁻¹Σ_{j≠0,ℓ}‖S_j(4)‖`, `devk=(2ℓ)⁻¹Σ_{j≠0}‖S_j(k)‖`,
trivial `=(2ℓ−2)N/(2ℓ)+(2ℓ−1)N/(2ℓ)` with `N=N_AP`.

| X | ℓ | N | dev4 | devk | trivial | √N | dev₄/devₖ | avg‖S_j(4)‖/√N | avg‖S_j(k)‖/√N | dev/(X/log²X) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1000 | 3 | 80 | 21.0 | 6.8 | 120 | 8.9 | 3.1 | 3.51 | 0.92 | 1.33 |
| 1000 | 5 | 40 | 14.2 | 6.8 | 68 | 6.3 | 2.1 | 2.81 | 1.20 | 1.00 |
| 1000 | 7 | 28 | 10.2 | 2.9 | 50 | 5.3 | 3.5 | 2.25 | 0.59 | 0.63 |
| 1000 | 11 | 17 | 5.9 | 4.0 | 32 | 4.1 | 1.5 | 1.58 | 1.01 | 0.47 |
| 1000 | 13 | 13 | 6.2 | 3.4 | 24 | 3.6 | 1.8 | 1.87 | 0.98 | 0.46 |
| 10000 | 3 | 611 | **142.7** | 34.3 | 916 | 24.7 | **4.2** | **8.66** | 1.67 | 1.50 |
| 10000 | 5 | 306 | 82.3 | 27.6 | 520 | 17.5 | 3.0 | 5.88 | 1.76 | 0.93 |
| 10000 | 7 | 203 | 57.4 | 13.2 | 362 | 14.2 | 4.3 | 4.70 | 1.00 | 0.60 |
| 10000 | 11 | 125 | 41.9 | 9.4 | 233 | 11.2 | 4.5 | 4.12 | 0.88 | 0.43 |
| 10000 | 13 | 99 | 34.5 | 9.8 | 187 | 9.9 | 3.5 | 3.75 | 1.02 | 0.38 |

Reading: at fixed `ℓ`, `avg‖S_j(4)‖/√N` **grows** (e.g. `ℓ=3`: 1.51, 2.13,
3.51, 5.36, 8.66 at `X=100,300,1000,3000,10000`; log–log slope of
`avg‖S_j(4)‖` on `[10³,10⁴]` is `0.75–0.85`, vs slope of `N` `0.86–0.88` —
i.e. essentially **linear in `N`**, not `√N`). For `a=k=6`
`avg‖S_j‖/√N` stays `≈0.9–1.8` at `X≤10⁴` (slopes `0.37–0.70`), but see T4:
a smaller linear bias emerges by `10⁶`. At `ℓ=3,X=10⁴`, `dev4=142.7 > √X=100`
while `devk=34.3 < √X`; `Σ‖S_j(4)‖/ℓ = 285` vs trivial `815` vs `X/ℓ=3333`.

### T2. Full level-range sum `Σ_{ℓ≤√X·logX} kummerDev172` (`k=6`)

| X | Lmax=⌊√X logX⌋ | #levels | canonical sumDev | ratio /(X/log²X) | a=4 share | random-choice sumDev (3 seeds) | ratio | trivial sum | √N-proxy sum |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 100 | 46 | 13 | 24.0 | 5.10 | 56% | — | — | 45.6 | 26.9 |
| 300 | 98 | 24 | 63.1 | 6.85 | 55% | — | — | 137.6 | 63.7 |
| 1000 | 218 | 46 | 178.2 | 8.51 | 60% | 127–133 | 6.1–6.4 | 456.8 | 155.8 |
| 3000 | 438 | 83 | 431.9 | 9.23 | 65% | — | — | 1318.6 | 336.3 |
| 10000 | 921 | 156 | **1217.3** | **10.33** | **69%** | **662–693** | **5.6–5.9** | 4185.8 | 777.8 |

(`k=10` canonical is nearly identical: ratio 10.06 at `X=10⁴`, a=4 part
838.2 in both cases.) `levelCut172 X = ⌊√X/(logX)³⌋ = 0` for all
`X≤10⁴` (it first reaches `≥1` only around `X∼10⁸`), so the BV small-range
is empty at computable scales.

### T3. Twist experiment, `l=3, a=4` (same intrinsic data per `p` throughout)

Twisting `χ_p → χ_p^{v_p}`, `v_p∈(Z/6)ˣ={1,5}`, corresponds to replacing
the chosen generator `g₀(p)` by `g₀(p)^{v_p⁻¹}`; it preserves
“`z=1` iff split” and the order of `χ_p(4)` at every `p`.

| X | N | canonical `‖S₁‖` / dev4 | adversarial `‖S₁‖` / dev4 | random twists dev4 (20 trials) |
|---:|---:|---:|---:|---:|
| 1000 | 80 | 31.4 / 21.0 | 48.7 / 32.4 | min/med/max 2.7 / 3.5 / 9.6 |
| 10000 | 611 | **214.0 / 142.7** | **356.0 / 237.3** | 3.7 / **12.7** / 32.0 |

Adversarial twist: send every non-split `p` (`t=2→v=1`, `t=4→v=5`) to
`ζ₆²`, so `S₁ = c₀ + (N−c₀)ζ₆²`, `‖S₁‖/N→|⅓+⅔ζ₆²|=0.577` if `c₀/N→⅓`.
It is realised by a genuine primitive root `g₀(p)^u`,
`gcd(u,p−1)=1`, `u≡v (mod 6)`, for **80/80** AP primes `p≤1000` checked
exactly. Canonical least-root counts at `X=10⁴` are
`c=(200,0,329,0,82,0)` vs equidistributed `(204,0,204,0,204,0)`:
the `c₂` excess is `+125`, the split count deviation is `−3.7`
(see T5) — the signed sum cancels, the norms do not.

### T4. Large-`X` trend, canonical least-root (quotient method, exact)

| (a,ℓ) | X | N | c_t (t=0..2ℓ−1) | frac(`g₀=2`) | dev/N | ‖S₁‖/N | splitDev/√N |
|---|---|---:|---|---:|---:|---:|---:|
| (4,3) | 10³ | 80 | [24,0,46,0,10,0] | .350 | .262 | .393 | −0.30 |
| (4,3) | 10⁴ | 611 | [200,0,329,0,82,0] | .316 | .233 | .350 | −0.15 |
| (4,3) | 10⁵ | 4784 | [1559,0,2459,0,766,0] | .302 | .204 | .307 | −0.52 |
| (4,3) | 10⁶ | 39231 | [13032,0,20038,0,6161,0] | .299 | **.204** | **.306** | −0.23 |
| (4,5) | 10⁶ | 19617 | [3912,0,9128,0,2180,0,2245,0,2152,0] | .314 | **.271** | .389 | −0.08 |
| (6,3) | 10³ | 80 | [13,16,7,14,17,13] | .350 | .085 | .078 | −0.04 |
| (6,3) | 10⁴ | 611 | [93,134,84,99,121,80] | .316 | .056 | .024 | −0.36 |
| (6,3) | 10⁵ | 4784 | [767,969,676,836,943,593] | .302 | .049 | .028 | −0.44 |
| (6,3) | 10⁶ | 39231 | [6484,8119,5584,6566,7507,4971] | .299 | **.047** | **.027** | −0.28 |

`dev/N` for `a=4` stabilises at `≈0.20–0.27` (linear, no decay);
for `a=6` it decays only from `.085→.047` over `N:80→39231` and
`‖S₁‖/N` stabilises at `≈0.027` — a smaller but apparently nonzero
linear bias (class counts at `10⁶` deviate from `N/6=6539` by up to
`±1580`, while their order-class sums are exact, T5). At fixed `ℓ=3`
alone, canonical `dev4/(X/log²X)` grows `1.00→1.21→1.30→1.53`
(`X=10³…10⁶`), consistent with `dev4 ≈ 0.20·X/(2logX)`.

**Mechanism (exact, per stratum).** If `g₀(p)=2` then
`dlog₂(4)=2`, so *every* such `p` has `t_p(4)≡2 (mod 2ℓ)` for all `ℓ`.
At `X=10⁴,ℓ=3`: `g₀=2` primes are 193/611 (31.6%) and all lie in `c₂`;
`g₀=6` primes (54) put 24 in `c₂` vs 4 in `c₄`; `g₀=3,5,7,10` strata are
also `c₂`-skewed. For `a=6` the `g₀=6` stratum (54 primes) lies entirely
in `c₁` (`dlog₆6=1`), and `g₀=3` suppresses `c₀,c₂`. Any generator choice
that over-weights small representatives `{2,3,5,6,…}` therefore biases
classes `{dlog_g(a) mod 2ℓ : g small}` linearly. A generic (random-unit)
choice destroys the bias (T2/T3: `√N` scale restored).

### T5. Intrinsic (choice-free) statistics — split and order-class deviations

`condDev = |c₀ − N/denom|` with `denom₄=ℓ`, `denom_k=2ℓ`
(`c₀` = split count by exact test `a^{(p−1)/(2ℓ)}≡1 mod p`).

At `X=10⁴` (all `ℓ∈{3,5,7,11,13}`, `a∈{4,6,10}`):
`splitDev/√N ∈ [−0.48,+0.11]` — every case within `0.5√N`.
Order-class counts for `a=6,ℓ=3,X=10⁶`: order `(1,2,3,6)` counts
`(6484, 6566, 13091, 13090)` vs expected `(6539,6539,13077,13077)`:
deviations `≤55`, although individual `c_t` deviate by `±1580`
(the `t=1` excess `+1580` and `t=5` deficit `−1568` cancel inside the
order-6 class). For `a=4,ℓ=3,X=10⁶`: split `13032` vs `13077` (dev `−45`).

Summed over the **full level range** (choice-free, exact powmod):

| X | Σ_ℓ condDev₄+condDevₖ | ratio /(X/log²X) | Σ_ℓ model-main dev | max_ℓ condDev/√N_ℓ |
|---:|---:|---:|---:|---:|
| 1000 | 13.0 | 0.62 | 11.4 | 0.55 |
| 3000 | 29.9 | 0.64 | 25.6 | 0.55 |
| 10000 | **55.0** | **0.47** | 63.7 | 0.48 |

vs canonical `kummerDev` sum ratio `10.33` and random-choice ratio `5.8`
at `X=10⁴`. The intrinsic quantity is not only choice-free, it is
predicted to be `Σ_ℓ O(√(N_ℓ/ℓ)) ≈ √(X/logX)·loglogX`, i.e.
`o(X/log²X)` with a large margin, whereas the norm-sum under a generic
choice is predicted `Σ_ℓ O(√N_ℓ) ≈ const·X^{3/4}/logX`, ratio
`≈K·logX/X^{1/4}` (`K≈6` fitted at `10⁴`; crude crossover `ratio=1` at
`X∼10⁸–10⁹`).

### T6. splitIndicator / AP-count reconstruction (M1=M2, Parseval, non-determination)

- **M1 (full dlog)** vs **M2 (quotient dlog)**: `η=g₀^{(p−1)/(2ℓ)} mod p`
  (order `2ℓ` in `𝔽_p^*`), find `t<2ℓ` with `η^t ≡ a^{(p−1)/(2ℓ)}`.
  **0 mismatches** over all cases `(a,ℓ)∈{4,6,10}×{3,5,7,11,13}`, `X=10⁴`.
  M2 needs no full discrete log, no BSGS, and no factoring: one powmod
  plus a search of length `≤2ℓ` (BSGS unnecessary; subgroup is tiny).
- **Split identity (exact):** `splitCount = c₀ = (2ℓ)⁻¹Σ_j S_j` in every
  case (imaginary parts cancel exactly in the integer identity).
- **Parseval (exact):** `Σ_j|S_j|² = 2ℓ·Σ_t c_t²` (rounded LHS = RHS in
  all cases, e.g. `929790` for `(4,3,X=10⁴)`).
- **Non-determination:** canonical and adversarial twists for
  `(4,3,X=10⁴)` have *identical* intrinsic data (`N=611`, split `200`,
  order counts `{1:200, 3:411}`) but `Σ_{j≠0,3}‖S_j‖ = 855.9` vs `1423.9`.
  Hence AP totals + intrinsic power tests (which see only `c₀` and
  order classes) **cannot** determine `‖S_j‖`; the refined labelled
  counts `c_t` (i.e. a definite generator per `p`) are extra data.
  Conversely the *signed* sum `Σ_j S_j = 2ℓc₀` is intrinsic.
- **Phase-187 table is a different object:** its `a_p=dlog_{base}(k)`
  (for the pair census, `base=4`) exists on AP primes only rarely
  (`145/611` for `k=6,ℓ=3`; `82/306` for `ℓ=5`; `193/611` for `k=10,ℓ=3`
  at `X=10⁴`) and is not `t_p(a) mod 2ℓ`. The BSGS *method* transfers,
  but applied to the quotient subgroup (M2), not to `dlog₄(k)`.

---

## 2. Direct answers to the four tasked questions

1. **Size of `S_j` for `ℓ∈{3,5,7,11,13}`, `X≤10⁴`.** With the canonical
   least-root labelling: `a=4` shows **no `√X`/`√N` cancellation** —
   `‖S_j(4)‖≈0.3N` (`ℓ=3`), `dev4/N≈0.20–0.27` stable to `10⁶`;
   `Σ_j‖S_j‖/ℓ` is `≈0.09·(X/ℓ)` at `(3,10⁴)`, far below the trivial
   bound `(2ℓ−2)N/ℓ` but a constant fraction of `N`, hence `≫√X` for
   fixed `ℓ` as `X→∞`. `a=k` at `X≤10⁴` is closer to `√N`
   (`avg‖S_j‖/√N≈1`), but by `10⁶` it too carries a linear bias
   (`‖S₁‖/N≈0.027`, `dev/N≈0.047`). With a generic random generator
   choice both parts are `√N`-scaled (T2/T3). **Which is observed depends
   on the choice function — that dependence is the finding.**
2. **`ℓ`-average vs `X/log²X`.** Canonical: ratio grows
   `5.1→6.8→8.5→9.2→10.3` (`X=10²…10⁴`) — a `logX`-type growth driven by
   the `a=4` linear term (`Σβ_ℓN_ℓ ≈ β(X/logX)loglogX`), so **not**
   numerically plausible as stated for that labelling at any `C`
   (needs `C≥10.3` already at `10⁴`, trend upward). Generic choice:
   ratio `≈6.2→5.8`, slowly decaying like `K·logX/X^{1/4}`; plausible
   asymptotically but only with `X₀∼10⁸–10⁹` (crude extrapolation).
   Intrinsic split deviation: ratio `0.47–0.64` and predicted
   `→0` fast — **plausible now**.
3. **Domination.** Canonical: `a=4` dominates (69% of the level sum at
   `10⁴`; per-`ℓ` factor `3–4.5×` over `a=k`). Generic choice: balanced
   (`≈328` vs `335`). Intrinsically there is no `a=4` excess at all
   (split dev `−3.7` vs `‖S₁‖=214` at `(4,3,10⁴)`).
4. **splitIndicator / AP counts → `S_j`?** The expansion computes the
   *split count* exactly from `S_j` (`c₀=(2ℓ)⁻¹ΣS_j`), and M2 computes
   `c_t` (hence every `S_j`) exactly at finite `X` with no factoring —
   so finite computation is easy. But AP totals/intrinsic tests alone
   do **not** determine `‖S_j‖` (T6 non-determination); Phase-187's
   `a_p` table is the wrong discrete log. What AP/split data *does*
   determine is the signed combination that the downstream split-count
   asymptotics actually need.

---

## 3. Ranked ideas

### Idea 1 — The remainder is choice-dependent: least-root and adversarial labellings satisfy the `powResidueVal169` spec but violate the bound; stop trying to prove `KummerCharRemainder172` as stated

**Description.** `powResidueVal169_spec` pins down only
`z^{2ℓ}=1`, `z=1↔split`, `a=4⇒z^ℓ=1`. Any per-`p` choice of primitive
character (equivalently generator) satisfies it, including:
(a) least primitive root — `dev4/N→≈0.20` (`ℓ=3`, to `10⁶`), so at fixed
`ℓ=3` the single term already beats `C·X/log²X` for large `X` if the
Artin-type bias persists (`frac(g₀=2)→0.30`, all in `c₂`);
(b) adversarial twists aligning non-split terms (`‖S₁‖≈0.577N`,
generator-realised 80/80 at `p≤1000`; violation modulo the standard
fixed-field split density `c₀/N→⅓`, a classical Chebotarev input).
Hence no proof from the spec alone can exist; and since Lean proofs can
only use `Classical.choose_spec` properties of the opaque choice term,
the statement as formalised is not a well-posed target until the
character value is given a definite meaning.

**Why NEW.** Phases 169–172 treat `S_j` as intrinsic analytic objects
(blocker stated as “BDH-strength, `p`-dependent characters”) and never
test whether the *choice* of `p`-dependent character matters. The
computational record here (T3/T4) shows it matters qualitatively:
canonical `‖S₁‖=214`, random median `≈14`, adversarial `356` at the
same `(X,ℓ,a)` with identical intrinsic data. IDEA_C's census work
(Phase 187 `a_p` tables) likewise never varies the generator/labelling.

**Impact.** High (protective): prevents a wasted phase attempting an
unprovable-as-stated hypothesis, and explains *why* empirical `S_j`
sizes look anomalous for `a=4` specifically.

**Effort:** S (diagnostic, done here) / M (Lean certification, Idea 10).

**Exact next step.** In a scratch Lean file, define the least-root
variant `powResidueValLR p ℓ a` (via `Nat.find` least primitive root,
BSGS-free as in M2) and prove it satisfies the three clauses of
`powResidueVal169_spec`; record that `KummerCharRemainder172` for the
LR variant is the *stronger-looking but false-looking* statement
(dev/N table T4). Do not attempt its proof; use it as the regression
test that any repaired statement must pass (i.e. must be invariant
under `χ_p→χ_p^{v_p}`).

### Idea 2 — Replace the norm-sum by intrinsic split deviations (signed cancellation is the real phenomenon)

**Description.** Define, for `a∈{4,k}`,
`splitCount X ℓ a = #{p∈AP(X,ℓ): a^{(p−1)/(2ℓ)}=1 mod p}` (choice-free)
and the conditional deviation
`condDev_a(X,ℓ)=|splitCount − N_AP/denom_a|` (`denom₄=ℓ`, `denom_k=2ℓ`),
plus the model-main variant `|splitCount − X/(denom_a(ℓ−1)logX)|`.
Proposed replacement hypothesis:
`Σ_{ℓ∈levelRange} (condDev₄ + condDev_k) ≤ C·X/(logX)²` (and/or the
model-main version, which absorbs the AP deviation already handled by
`APDeviationHyp172`). Numerically ratio `0.47` at `X=10⁴` over the full
range (T5), vs `10.3` canonical / `5.8` generic for the norm-sum.
Assembly: Phase 169's `elemSplit_M4/Mk_complex169` already expresses
split counts as `(2ℓ)⁻¹Σ_j S_j` (signed); the split main-term deviation
needs only `|Σ_j S_j − mains|`, i.e. `condDev` + AP deviation — the
triangle inequality `|ΣS_j|≤Σ‖S_j‖` is what introduced both the strength
loss and the choice dependence.

**Why NEW.** No phase defines split-count deviations as the remainder;
169/170/172 all route through `Σ‖S_j‖` (170's `CubicCharSumSmall170`
included). T5/T6 show the signed sum cancels (`c₂` excess `+125`,
split dev `−3.7`) while norms do not — the cancellation the triangle
inequality discards is exactly between conjugate `j`'s.

**Impact.** High: repairs statement integrity, is numerically plausible
at accessible `X` with `C<1`, and matches the analytic input that fixed-
field Chebotarev actually supplies (split density in
`ℚ(ζ_{2ℓ},a^{1/(2ℓ)})`), with uniformity in `ℓ` as the remaining core.

**Effort:** M (Lean definitions + assembly variant) / L (proving the
hypothesis).

**Exact next step.** (i) Lean: define `splitCount169` and
`intrinsicDev172` mirroring `kummerDev172`'s weights; prove
`splitCount = (2ℓ)⁻¹·(S₀+S_ℓ+Σ_{excl}S_j)` for `a=4` (resp. all `j≠0`
for `a=k`) from existing `elemSplit_*` lemmas, hence
`KMNCharRemainder169_of_intrinsic172` (intrinsic + APDev ⟹ corrected
169 mains) with explicit constants. (ii) Computationally: extend
`intrinsic_levelrange.py` to `X=10⁵` and `k∈{6,10,18,36,−6}` and fit
`ΣcondDev / (X/log²X)` (expect `→0` like `(log²X·loglogX)/√X`).

### Idea 3 — Intrinsic order-class remainder (finer than split, still choice-free)

**Description.** For prime `ℓ`, intrinsic data per `p` is exactly the
order of `χ_p(a)` (equivalently `gcd(t_p,2ℓ)`), i.e. counts
`N_{ℓ,d}^a` for `d∣2ℓ` via exact tests `a^{d(p−1)/(2ℓ)}≡1`.
Propose bounding `Σ_d |N_{ℓ,d}^a − N_AP·φ(d')/(2ℓ)|` (with the appropriate
expected fractions; for `a=4` orders divide `ℓ`). This is strictly
stronger than Idea 2 (split = order-1 class) but still invariant under
all unit twists, and it is the finest twist-invariant statistic: unit
twists permute `t` within each `gcd`-class, so order counts are
precisely the orbit-invariant Fourier data (Möbius sums
`Σ_{gcd(j,2ℓ)=g} S_j` are determined by them).

**Why NEW.** T5 shows order-class deviations at `10⁶` are `≤55`
(`<0.3√N`) while labelled class deviations are `±1580`: the
least-root/labelling bias is *antisymmetric within Galois orbits*
(`t=1` excess cancels `t=5` deficit). No existing formulation isolates
this orbit-level equidistribution, which is the choice-free content of
“`c_t≈N/2ℓ`”.

**Impact.** Medium–high: the right target if downstream needs more than
split counts (e.g. sector densities by order, Phase 170 cubic
refinements), and a cleaner Chebotarev statement (Frobenius order in
the Kummer extension) than labelled equidistribution.

**Effort:** M (definitions/computation) / L (proof).

**Exact next step.** Compute order-class deviation sums over the full
level range at `X=10⁴,10⁵` for `a=4,6,10` (pow tests only, script
pattern in `split_indicator_test.py` M3), fit against
`Σ_ℓ √(N_ℓ)`; in Lean, define `orderCount169` via the pow-test
characterisation (no character values needed) and prove
`Σ_d orderCount = N_AP`, `orderCount_{d=1} = splitCount`.

### Idea 4 — Quotient-method census pipeline (M2): exact `c_t`/`S_j` at scale, no factoring, no BSGS

**Description.** M2 (T6) computes labelled counts from
`η=g₀^{(p−1)/(2ℓ)}`, target `a^{(p−1)/(2ℓ)}`: one powmod + ≤`2ℓ` search
per `(p,ℓ,a)`. Verified identical to full-dlog M1 (0 mismatches), and
already run to `X=10⁶` for `(4,3),(4,5),(6,3)`. Cost driver at larger
`X` is the least-primitive-root search per prime (factor `p−1` by sieve
SPF) and the `Σ_ℓ N_ℓ ≈ (X/logX)·loglog√X` AP pairs.

**Why NEW.** Phase-187 machinery solves `base^p≡k (mod q)` by BSGS for
the *pair* census; for Kummer sums the needed discrete log lives in a
quotient group of order `2ℓ`, where BSGS/factoring is overkill and the
Phase-187 `a_p=dlog₄(k)` table is the wrong object (exists on only
`145/611` AP primes, T6). Nobody has run the quotient census for
`S_j` (169/170 are Lean-only on this point).

**Impact.** Medium: the enabling tool for Ideas 3, 5, 6, 8 (all need
`c_t` or order counts at `10⁵–10⁶`); also certifies finite-`X` values
of any repaired remainder before investing in Lean.

**Effort:** S (exists) / M (scale to `10⁷`, all `ℓ≤√X logX`, optimise
primitive-root search with precomputed SPF and early-exit pow tests).

**Exact next step.** Extend M2 to all prime `ℓ≤√X·logX` at `X=10⁵`
(`k=6`): report canonical sumDev, intrinsic sumDev (Idea 2), and
order-class sums (Idea 3) in one pass sharing `g₀(p)` and powmods;
publish the JSON as the baseline for the `X₀` discussion in Idea 5.

### Idea 5 — Generic-choice baseline: even a “fixed” labelling needs `X₀∼10⁸`

**Description.** Under seeded random per-`p` generator choices (one
`u_p` per `p` shared across `ℓ`, as Lean's construction requires),
`ΣkummerDev` at `10⁴` is `662–693` (ratio `5.6–5.9`), vs canonical
`1217` (10.3) and trivial `4186`. Fitted model
`ratio ≈ K·logX/X^{1/4}` with `K≈6` predicts ratio `1` only at
`X∼10⁸–10⁹`. So even if one *definitively* fixed a generic-looking
labelling in Lean, the hypothesis would be numerically empty at all
computable scales and analytically much stronger than needed
(`√N_ℓ` per level vs intrinsic `√(N_ℓ/ℓ)`).

**Why NEW.** The `X/log²X` shape with unspecified `C,X₀` hides that the
norm-sum version's natural scale is `X^{3/4}/logX` (generic) or
`X·loglogX/logX` (canonical) — both `≫X/log²X` until astronomically
large `X` (generic) or forever (canonical a=4). No prior phase fits
this crossover; Phase 172's tail technology is for the AP part only.

**Impact.** Medium: kills “just pick a canonical generator and prove
the same bound” as a repair strategy; motivates Idea 2's weaker target.

**Effort:** S (done at `10⁴`) / M (fit at `10⁵–10⁶` under random choice
via M2 with per-`p` `u_p`, ~minutes).

**Exact next step.** Random-choice M2 run at `X=10⁵` (3 seeds, `k=6`):
fit `K` in `ratio/(logX/X^{1/4})`; if `K` stabilises, record the
predicted crossover and the implied `X₀` honestly in the repaired
statement's documentation (cf. Idea 2's `C<1` already at `10⁴`).

### Idea 6 — Small-generator bias law: predict labelled bias from Artin strata of `g₀(p)`

**Description.** Decompose AP primes by least primitive root
`g₀∈{2,3,5,6,7,10,11,…}` (T4 mechanism): stratum `g` contributes its
whole mass to class `dlog_g(a) mod 2ℓ`, with stratum fractions having
Artin-type limits (e.g. `g₀=2`: `0.350→0.316→0.302→0.299` at
`10³…10⁶`, heading to `≈0.29–0.30` among `p≡1 mod 6`). Hence labelled
bias coefficients `β_{a,ℓ}` (with `dev≈βN`) are *predictable* from
small-`g` strata: `a=4` gets `β≈0.20–0.27` (stratum `g=2` alone puts
`≈0.30` into `c₂`); `a=6,ℓ=3` gets `β≈0.047` (stratum `g=6` puts its
`≈9%` into `c₁`, partly cancelled by `g=3` suppression of `c₀,c₂`).
Testable generalisations: (i) other definite choices (largest primitive
root; least primitive root `>p/2`; primitive root `≡` fixed residue)
— each over-weights some small/structured representatives and should
show its own `β`; (ii) `k`-dependence for `a=k`: strata `g=k^{1/e}`
(e.g. `g=6` for `k=6`, `g=10` for `k=10`) should dominate `β_k`.

**Why NEW.** The bias is usually attributed vaguely to “`p`-dependent
characters”; here it is a concrete, measurable joint-distribution
phenomenon between `g₀(p)` and `t_p(a) mod 2ℓ`, with exact per-stratum
tables (`choice_bias.py`). It also explains why `a=4` is worst
(`4=2²`, and `2` is the commonest least primitive root).

**Impact.** Medium: gives a *criterion* for rejecting future labelling
proposals without running full `S_j` censuses, and a heuristic proof
that no “small representative” labelling works.

**Effort:** S–M (computation) / L (any unconditional Artin-type bounds —
explicitly not proposed).

**Exact next step.** For `ℓ=3,5`, `a=4`: tabulate `(frac_{g₀=g},
dlog_g(4) mod 2ℓ)` for `g≤13` at `X=10⁶` (M2, reuse `trend_large.py`
machinery) and check `Σ_g frac_g·ζ^{2ℓ·[t_g]}` predicts observed
`c_t/N` within `O(1/√N)`; repeat with “largest primitive root” labelling
and compare `β`.

### Idea 7 — Galois-orbit sums: the intermediate, twist-invariant Fourier remainder

**Description.** Replace `Σ_j‖S_j‖` by
`Σ_{orbits 𝒪}‖Σ_{j∈𝒪}S_j‖`, where orbits are unit-multiplication
orbits `{j·v : v∈(Z/2ℓ)ˣ}` (i.e. `gcd(j,2ℓ)` classes). Orbit sums are
invariant under any *global* unit twist and, summed with Möbius
weights, are determined by order-class counts (Idea 3); per-`p` twists
still move mass between `S_j` inside an orbit but the orbit sum
`Σ_{j∈𝒪}S_j = Σ_p Σ_{j∈𝒪}χ_p(a)^j` depends only on
`ord(χ_p(a))` (a Ramanujan-type sum over the orbit), hence is
choice-free. Numerically orbit sums should look like the intrinsic
deviations (T5), not like `‖S_j‖`.

**Why NEW.** Sits strictly between Idea 2 (only `j=0` class) and the
current norm-sum (all `j` separately); it is the finest remainder
expressible without labelling choices *in norm form*. Phases 169–172
never group `j` by `gcd(j,2ℓ)`.

**Impact.** Medium: if a future argument needs more than split counts
(e.g. `L²` control via Parseval `Σ|S_j|²=2ℓΣc_t²`, which *is*
labelling-dependent — T6), orbit norms are the provable surrogate.

**Effort:** M.

**Exact next step.** From existing `c_t` JSONs (canonical labellings),
compute orbit-sum norms for `(a,ℓ)=(4,3),(6,3),(4,5)` at `X=10⁴,10⁶`
and verify invariance under the T3 twists (canonical/random/adversarial
must give identical orbit-sum norms); fit vs `√N`.

### Idea 8 — Level-range tail for the intrinsic remainder is trivially small; the content is small/mid `ℓ`

**Description.** For `ℓ` with `N_ℓ≤2`, any (intrinsic or labelled)
deviation is `≤2`; there are `≤#{ℓ≤√X logX}≈2√X` prime levels, total
`O(√X)≪X/log²X`. At `X=10⁴`, 147/156 levels have `N≥1` yet
`ΣcondDev=55` total (T5) — the tail is not the issue. The analytic
content concentrates at small/mid `ℓ` where `N_ℓ` is large and
fixed-field-uniformity (conductor `∼ℓ^{?}·a^{?}`) must be controlled.
This mirrors Phase 172's AP-tail discharge (`apDev172_le172`,
`tailAPDev172_le`) but for the *intrinsic Kummer* part, where the
per-level bound needed is only `condDev ≤ √(N_ℓ/ℓ)·(log factors)`
(random-model) — already `≪` trivial `N_ℓ`.

**Why NEW.** Phase 172 discharges the AP tail by trivial counting
(`#AP≤X/(2ℓ)+1`) but leaves the Kummer part whole-range; T5 shows the
intrinsic Kummer tail is even easier (deviation, not count), while the
canonical norm-sum tail is *not* small in the same way (levels with
`N=1` contribute `≈2` each to `kummerDev`, `≈300` at `10⁴`).

**Impact.** Medium: focuses the analytic problem (uniform Chebotarev
for `ℓ` up to `√X logX` in fields of growing conductor) and suggests
the intrinsic version may be approachable by zero-density/BV methods
targeted at split conditions rather than full class equidistribution.

**Effort:** M (Lean tail lemma, paralleling `tailAPDev172_le`) /
L (mid-range analytic input).

**Exact next step.** Prove in Lean (scratch): for `ℓ>X^{1/4}` (say),
`Σ_{ℓ>X^{1/4}} condDev_a ≤ 2·#{levels}` trivially, hence
`≤ C·X/(logX)²` eventually; computationally, split T5's sum at
`ℓ=X^{1/4}` for `X=10⁴,10⁵` and confirm small-`ℓ` dominance
(`ℓ≤13` already gives the bulk at `10⁴` for the norm-sum; check for
intrinsic).

### Idea 9 — Repair Phase 170's cubic input intrinsically

**Description.** `CubicCharSumSmall170` asks
`Σ_{j∈{1,2,4,5}}‖S_j(4;ℓ=3)‖ ≤ X/(25logX)`. Canonical values:
`856` at `X=10⁴` vs bound `43`; random-choice `≈51` (borderline);
adversarial `1424`. The intrinsic replacement actually needed by
`not_AveragedChebotarevHypFour_of_cubic170` is a lower bound on the
split count: `split = A/3 + (signed vanishings)`, i.e.
`split ≥ A/3 − |c₀−N/3|` with `A=N_AP`. Numerically
`|c₀−N/3| = 3.7` at `10⁴` and `≤0.52√N` to `10⁶` (T4) — margin `>10×`
against the `X/logX`-scale threshold. So the `¬AC` route's analytic
input should be restated as an intrinsic cubic split-deviation bound
for the fixed field `ℚ(ζ₃,∛4)` (classical Chebotarev territory),
not a norm-sum over labellings.

**Why NEW.** Phase 170 (`PHASE170_FINAL_REPORT.md:15-19`) pinpoints the
cubic piece as `Σ‖S_j‖` and names `CubicCharSumSmall170`; the
choice-dependence and the signed-cancellation alternative (144× smaller
at `10⁴`: `3.7` vs `856/…` in the relevant combination) are new.

**Impact.** Medium–high: unblocks the `¬AveragedChebotarev` direction's
statement integrity (the AP piece is already unconditional in
Phase 170); fixed-`ℓ` Chebotarev is a standard input, unlike the
variable-`ℓ` norm-sum.

**Effort:** M (Lean restatement + assembly) / L (proof from Mathlib
Chebotarev — currently absent, per Phase 170 inventory; would remain a
named hypothesis, but now a *true-looking, choice-free* one).

**Exact next step.** Draft `CubicSplitDevSmall170 k`:
`∃X₁,∀X≥X₁, |splitCount X 3 4 − (apFinset169 X 3 (E4' 3 k)).card/3| ≤ X/(25·logX)`
(up to the constants in `Phase170NotAvgCheb.lean:387-460`), prove
`CubicSplitDevSmall170 → ℓ3SplitLowerHyp170 → ¬AC` reusing the
existing coeff arithmetic (`49/300−1/150`); verify constants against
`c₀` identity in `split_indicator_test.py`.

### Idea 10 — Certify spec-insufficiency in Lean (least-root/adversarial variants as regression tests)

**Description.** Formalise the diagnostic of Idea 1: define
`powResidueValLR` via least primitive root (deterministic `Nat.find`
on the predicate “`g` is a primitive root mod `p`”, which exists by
Mathlib's cyclicity of `(ZMod p)ˣ`), prove the three spec clauses, and
prove the *twist invariance failure* as a finite computation at a
concrete `(p,ℓ,a)` (e.g. `p=7,ℓ=3,a=4`: canonical `t=4`, twisted `t=2`,
both spec-satisfying, different `z`). This converts the meta-argument
“spec alone cannot imply the remainder” into a checked Lean artefact
preventing regressions if `powResidueVal169` is ever redefined.

**Why NEW.** No phase contains a second, competing definition of the
character value or a spec-equivalence test; `powResidueVal169` is used
as if intrinsic everywhere (169–172, 183 family ports).

**Impact.** Medium (protective): cheap insurance; also produces the
`Nat.find`-based definitional pattern if a definite labelling is ever
wanted for finite computations in Lean.

**Effort:** M.

**Exact next step.** Scratch file: `leastPrimRoot (p:ℕ) : ℕ` via
`Nat.find` (decidable predicate `orderOf (g:ZMod p)ˣ = p−1` on units);
`powResidueValLR p ℓ a := ζ_{2ℓ}^{dlog}` reusing the proof skeleton of
`exists_powResidueVal169` with `g:=leastPrimRoot p` in place of the
`obtain`; prove `powResidueValLR_spec` (same three clauses); `#eval`
the `p=7` twist pair (kernel `decide` on `ZMod 7` only — small).

---

## 4. Caveats

- Canonical = least primitive root. Lean's actual `Classical.choose`
  labelling is unknown and irrelevant: the point is that *every*
  property available in the tree (`powResidueVal169_spec`) is satisfied
  by labellings (least-root, adversarial, random) whose `kummerDev`
  sums differ by orders of magnitude (T2/T3). Statements about the
  Lean term must therefore be proved from the spec alone — and the spec
  does not imply the bound (Ideas 1, 10).
- Least-root falsity at fixed `ℓ=3` is numerical to `10⁶` plus an
  Artin-type heuristic for the `g₀=2` density limit; it is **not**
  proved here (Artin for `2` is itself deep). The adversarial variant's
  falsity needs only the fixed cubic split density `c₀/N→⅓`
  (classical Chebotarev), but that is also not in Mathlib.
- Random-choice and crossover numbers (`K≈6`, `X₀∼10⁸`) are fitted
  extrapolations from `X≤10⁴`, labelled as such.
- Exceptional sets: computations use `AP={2ℓ∣p−1}` justified by the
  Phase-97 subsets (Section 0); for the largest `ℓ` in T2 (`N` small)
  an `O(1)`-prime discrepancy would not change any conclusion.
- Floats appear only in displayed norms; all `c_t`, split counts, order
  counts, and Parseval identities are exact integers (Parseval checked
  by rounding to the exact integer RHS).

---

## Best three

1. **Idea 2 — Intrinsic split-deviation remainder.** The repair:
   choice-free, signed-cancellation-faithful, and numerically already
   at ratio `0.47` (vs `10.3` canonical) over the full level range at
   `X=10⁴`, with predicted scale `√(X/logX)·loglogX ≪ X/log²X`.
   Assembly from existing Phase-169 expansion lemmas is M-effort;
   the remaining analytic content (uniform split equidistribution in
   `ℓ`) is the genuine core, now correctly isolated.

2. **Idea 1 (+10) — Choice-dependence certification.** The warning:
   `KummerCharRemainder172` as stated quantifies over norms of sums
   built from an unspecified `Classical.choose` labelling; least-root
   (`dev/N≈0.20`, to `10⁶`) and adversarial (`‖S₁‖≈0.577N`, generator-
   realised) labellings satisfy every available spec clause yet break
   the bound, while random labellings restore `√N`. Certifying this in
   Lean (Idea 10) prevents a wasted proof programme and forces the
   intrinsic reformulation.

3. **Idea 4 (+3) — Quotient-method census + order-class statistics.**
   The tool and the finest invariant target: M2 computes exact
   `c_t`/`S_j` with no factoring/BSGS (0 mismatches vs full dlog),
   scales to `10⁶`, and reveals that order-class deviations are
   `≤0.3√N` where labelled classes deviate by `±0.04N` — the
   choice-free equidistribution (Idea 3) that fixed-field Chebotarev
   can actually prove, with the M2 pipeline as its finite-`X` oracle.
