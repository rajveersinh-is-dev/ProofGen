# Phase 23 (S2) — Consolidated Theory Dossier for `k = −3`

**Role.** k = −3 Theory Auditor. **Deliverable:** this file only. No Lean file was edited.
**Labels.** `[PROVED-LEAN]` kernel-checked in this repo · `[PROVED]` paper proof ·
`[COMPUTED]` finite computation with named script/bound · `[OPEN]` not settled.

## 0. Executive summary and corrections to the commissioning brief

`k = −3` is an odd-track (`base 2`) target: `A(−3) = {n ≥ 1 : n ∣ 2^n + 3}`,
admissible primes are `p ∈ admissibleTwoPrimes (−3)`, i.e. odd primes `p ∤ 3` with
`ord_p(−3) = ord_p(2)` (`ProofGen/Erdos479/Phase15OddSupply.lean:112-114`), with
`d_p = ord_p(2)`, `a_p` the unique `a < d_p` with `2^a ≡ −3 (mod p)`, `gcd(a_p,d_p)=1`
(`Phase15OddSupply.lean:118-151`).

Three statements in the brief need correction before they propagate:

1. **The "11/12 validated conversions" is Phase 12 data, re-used by Phase 13 — not a
   Phase 17 census.** Phase 17 is the base-4 smoothness programme and contains no
   `k = −3` divisor-spectrum census (`research/phase17/PHASE17_FINAL_REPORT.md`).
   The 11/12 figure is: among the 12 bounded-semigroup representations for `k = −3`
   in the Phase 12 spectrum probe (`p ≤ 20000`, base 2), 11 pass `CompositeSharp`
   and validate exactly, 1 fails sharpness (`research/phase12/PHASE12_SPECTRUM_SUBGROUP.md:75`,
   table line for `k = −3`), quoted as the selection rationale in
   `research/phase13/PHASE13_TARGET_SELECTION.md:21,46-47,58-61`.
2. **The Phase 22 base-2 chain for `k = −3` has no `abc` input.** The `abc + Σ1/p`
   chain is base 4 (`Phase22SignedEquid.lean:53-61`, even `k ≠ 0`). For base 2 the
   proved chain is `eventual ω₂ ≥ 1 + Σ1/pTwo divergence + signed ⟹ infinite`
   (`Phase22SignedEquid.lean:119-128`), and the file states explicitly that abc
   cannot supply the first input at base 2 (`:116-118`; obstruction
   `no_primorial_constant_for_base_two`, `Phase20AbcBridge.lean:132-138`).
   The `hk1 : −3 ≠ 1` hypothesis is real and trivially discharged (`:120`).
3. **The norm-form constraint `q ≡ 1 (mod 3)` is about `4^p + 3 = 2^{2p} + 3`,
   not about `2^p + 3`.** It gives no exclusion for the base-2 odd track; indeed
   `5 ∣ 2^5 + 3` and `5 ≡ 2 (mod 3)` (§4 below). Any statement "prime divisors of
   `2^p + 3` are `≡ 1 (mod 3)`" is **false**.

Headline: for `k = −3` specifically, exactly one infinitude-type statement is
unconditionally proved — admissible primes are infinite `[PROVED-LEAN]`. Every
route from there to `(A (−3)).Infinite` still passes through an open named supply
hypothesis (§2). Finite evidence is unusually favourable but entirely finite (§1),
and **no explicit element of `A(−3)` is currently a Lean theorem** (§1.5) — the
cheapest genuinely new formalizable deliverable is to change that (§5, R1).

---

## 1. What is known/proved for `k = −3` specifically

### 1.1 Admissible infinitude — PROVED (Dirichlet), and precisely how far it goes

- `[PROVED-LEAN]` `admissibleTwoPrimes_infinite {k} (hk0 : k ≠ 0) (hk1 : k ≠ 1)
  (hkm1 : k ≠ −1) : (admissibleTwoPrimes k).Infinite`
  (`ProofGen/Erdos479/Phase16OddInfinitude.lean:104`), with the exact iff
  `admissibleTwoPrimes_infinite_iff : (admissibleTwoPrimes k).Infinite ↔
  k ≠ 0 ∧ k ≠ 1 ∧ k ≠ −1` (`:372-444`; `k=0,1` give `∅`, `k=−1` gives `{3}`).
  Instantiated at `k = −3` all three side conditions are `by norm_num`.
- Mechanism `[PROVED-LEAN]`: Dirichlet prime `q ≡ −1 (mod M)` with
  `D = 2^a·|c| ∣ 2^q − k`, `c = 1 − 2k`, `a = v₂(k)` (`:107-127` and Part 1–5).
  For `k = −3`: `c = 7`, `a = 0`, `D = 7`; the Part-4 nonzero margin is the sharp
  value `2 − k − D = −2 = 1 + k` (attained, still `< 0`; the excluded `k = −1`
  gives `0` — `research/phase16/PHASE16_BASE2_INFINITUDE_DESIGN.md:519-523`).
- **Scope warning, in the Lean docstring itself** (`Phase16OddInfinitude.lean:101-103`):
  the auxiliary Dirichlet prime `q` is *not* the supply partner of
  `ReciprocalTwoPrimeSupply`, and admissible infinitude alone does not yield
  reciprocal supply. Infinitely many admissible `p` with no hit prime
  `q ∣ 2^p + 3`, `q ≡ a_p (mod d_p)`, is logically compatible with everything proved.
  Do not cite `admissibleTwoPrimes_infinite` as partial progress toward supply
  beyond "the index set is infinite".

### 1.2 Smoothness — 0 cases for `k = −3` up to `5·10⁵` (and `ω₂ ≥ 1` to `10⁶`)

Definitions (base 2): `ω₂(p) = #{q prime : q ∣ 2^p + 3, q > p}` (`omegaTwo`,
`Phase16HDBridgeTwo.lean:181`). `[PROVED-LEAN]` (Phase 17)
`omegaTwo_eq_zero_iff_smooth`: `ω₂(p) = 0` iff every prime divisor of `2^p − k`
is `≤ p`, i.e. `2^p + 3` is `p`-smooth (`research/phase17/PHASE17_FINAL_REPORT.md:19-21`).

- `[COMPUTED]` Phase 18 smoothness search (script
  `research/phase18/computational/phase18_smoothness_two.py`, exit 0, 0 inconsistencies):
  among 85,465 admissible pairs over eight odd `k` with `p ≤ 500000`, exactly three
  smooth cases exist — `(k,p) = (5,3), (27,5), (11,3)`, all with `|2^p − k| ≤ 5`.
  For `k = −3`: **11,706 admissible `p` checked (max 499979), smooth count 0**
  (`research/phase18/PHASE18_SMOOTHNESS_TWO_SEARCH.md:112,121-133`).
- `[COMPUTED]` Extended to `10⁶` by the divergence run: `ω_lb = 0` count for
  `k = −3` is 0 at every checkpoint, and `ω₂(p) ≥ 1` rigorously for every admissible
  `p ≤ 10⁶` (`research/phase18/PHASE18_HD_DIVERGENCE_TWO.md:127-135,232-239`).
  The 18 completely factored `k = −3` pairs there are
  `(5,1),(7,1),(11,1),(29,2),(53,2),(59,3),(79,3),(83,3),(97,5),(101,3),(107,2),
  (347,1),(461,1),(677,1),(821,2),(827,4),(2909,2),(3673,2)` (pair = `(p,ω₂)`, `:220-222`).

So the eventual-`ω₂ ≥ 1` hypothesis needed in §2 (C5) is computationally clean at
`k = −3` to `10⁶`, but remains `[OPEN]` unconditionally — the same status Phase 17
records for every fixed `k ∈ K_remaining` (`PHASE17_SMOOTH_VALUES_THEORY.md`, via
`PHASE17_FINAL_REPORT.md:41-47`). Smoothness is exactly the degeneracy that would
make `Main` bounded while `S` diverges; for `k = −3` it has never been observed.

### 1.3 Divergence data — `S(10⁶) = 2.531`, slopes ≈ 0.95–0.97

Base-2 analogues (Phase 18, odd `k ∈ {−3,5,9,27,−7}`, `X = 10⁶` reached for all five,
exit 0, 190.1 s, 0 inconsistencies; `research/phase18/PHASE18_HD_DIVERGENCE_TWO.md:13-31`):
`S(X) = Σ_{p admissible ≤ X} 1/φ(d_p)`, `Main_lb(X) ≤ Main(X) = Σ ω₂(p)/φ(d_p)` rigorously
(termwise `ω_lb ≤ ω₂`; `Main_lb → ∞` is **not** proved, `:19-21,258-259`).

| `k = −3` | value |
|---|---|
| admissible `#{p ≤ 10⁶}` | 22,164 |
| `S(10⁶)` | 2.531075 |
| `Main_lb(10⁶)` | 3.693441 |
| `ω_lb = 0` count | 0 |
| `S` slope vs `log log X` (`X ≥ 10³` / `X ≥ 10⁴`) | 0.952 / 0.942, `R² ≥ 0.9996` |
| `Main_lb` slope (`X ≥ 10³` / `X ≥ 10⁴`) | 1.299 / 1.132, `R² ≥ 0.9923` |
| last-segment (`5·10⁵ → 10⁶`) slopes | `S`: 0.968, `Main_lb`: 0.992 |

Source: `PHASE18_HD_DIVERGENCE_TWO.md:25-31,125-135,190-215`. Phase 20 independently
recomputed `S_k(10⁶) = 2.531` for `k = −3` (base 2), admissible density `0.282`,
`R_k = 0.857`, `S`-slope `0.952`, matching to `< 5×10⁻⁷`
(`research/phase20/PHASE20_RECIPROCAL_ATTACK.md:327-354`, row `:344`).

Honest reading: this is strong finite evidence that `Σ_{p∈admissibleTwo(−3)} 1/φ(d_p)`
diverges log-log-like — one of the two named inputs to `Main → ∞` — and, since
`1/p ≤ 1/φ(d_p)` termwise (`inv_le_invTotientTwo`, `Phase20AbcBridge.lean:185,215-228`),
weak evidence for `Σ 1/p` divergence too. It proves neither; fits span only
`log log X ∈ [1.93, 2.63]` (`PHASE18_HD_DIVERGENCE_TWO.md:260-263`).

### 1.4 Divisor-spectrum conversions — the 11/12, itemised

Protocol (Phase 12, `research/phase12/PHASE12_SPECTRUM_SUBGROUP.md:29-48`): odd primes
`p ≤ 20000`, base `2` for odd `k`; partial factorisation of `N = 2^p + 3`; `H_p` =
subgroup of `(ℤ/d_p)^×` generated by found prime divisors `> p` (primes `∣ d_p` ignored);
bounded-semigroup test with multiplicities from `N`; on a representation `M`:
`M ∣ N`, `M ≡ a_p (mod d_p)`, sharpness `ord_{r^e}(2) ∣ p(M−1)` for all `r^e ∥ M`
(`r ≤ 10⁶`), then exact validation `pow(2, pM, pM) == −3 % (pM)`.

For `k = −3` (`PHASE12_SPECTRUM_SUBGROUP.md:75`): `p_tested = 2260`, discrete log exists
1240, admissible (`gcd(a,d)=1`) **631**, `a ∈ H_p` for **343 (54.4%)**, bounded-semigroup
representations **12**, `CompositeSharp` failures **1**, validated **11**, self-log hits **5**.
The 11 validated representations (`:112-123`), with `n = p·M` recomputed and
re-validated by the auditor (`pow(2,n,n) == (−3) % n`, 11/11 pass; `M ∣ 2^p+3`):

| # | `p` | `d` | `a` | `M` | `n = pM` | type |
|---|---|---|---|---|---|---|
| 1 | 5 | 4 | 1 | 1 | 5 | trivial (`M=1`) |
| 2 | 7 | 3 | 2 | 131 | 917 | reciprocal pair |
| 3 | 11 | 10 | 3 | 293 | 3223 | reciprocal pair |
| 4 | 53 | 52 | 43 | 1187 | 62911 | reciprocal pair |
| 5 | 59 | 58 | 21 | 5531 | 326329 | reciprocal pair |
| 6 | 101 | 100 | 19 | 3919 | 395819 | reciprocal pair |
| 7 | 131 | 130 | 7 | 7 | 917 | self-log (`a_p = 7`) |
| 8 | 293 | 292 | 11 | 11 | 3223 | self-log |
| 9 | 1187 | 1186 | 53 | 53 | 62911 | self-log |
| 10 | 3919 | 1959 | 101 | 101 | 395819 | self-log |
| 11 | 5531 | 790 | 59 | 59 | 326329 | self-log |

Two facts the "11/12" headline omits, both load-bearing for a seed hunt:

- **The 11 representations collapse to 6 distinct `n`:** `{5, 917, 3223, 62911, 326329, 395819}`
  (auditor recomputation). Rows 2–6 and 7–11 are mirror images of the same five
  reciprocal pairs `(7,131), (11,293), (53,1187), (59,5531), (101,3919)`, read from
  the small side as pair witnesses and from the large side as self-log witnesses
  (`a_{131}=7`, `a_{293}=11`, `a_{1187}=53`, `a_{3919}=101`, `a_{5531}=59`; each verified:
  `2^a ≡ −3 (mod p)` and `a ∣ 2^p + 3`).
- **The conversion rate is conditional on an already-rare event.** 12/631 admissible
  `p` reach the semigroup at all (19.0‰, the highest per-mille rate after `k=36` at
  27.7‰ — `PHASE13_TARGET_SELECTION.md:20-21`); sharpness then discards only 1 of 12
  for `k = −3`, versus 20 of 25 for `k = 36` (`PHASE13_TARGET_SELECTION.md:45-47`).
  "Sharpness is not the binding filter at `k = −3`" is the correct statement;
  "the spectrum mechanism works at `k = −3`" without the 12/631 qualifier is not.
  Phase 12 also notes 2 of the 127 all-`k` attempts pass sharpness but fail the exact
  `2^n` check on the 2-adic part — not at `k = −3`, but a standing warning that
  semigroup + sharpness is a certificate only when the `2`-adic part is also checked
  (`PHASE12_SPECTRUM_SUBGROUP.md:190-193`).

Independent exact cross-check: the Phase 13 exact census (`p ≤ 130`, full factorisation,
0 unsplit; `research/phase13/PHASE13_K_NEG_THREE_CENSUS.md:19-34`) finds 11 admissible
`p` (`5,7,11,29,53,59,79,83,97,101,107`), 10 class representations, 6 sharp, 6 validated —
exactly rows 1–6 above restricted to `p ≤ 130`. Its findings: sharpness criterion exact
where computable (6/6 both ways in-window); the `p = M = 5` case exposed the necessary
hypothesis `Nat.Coprime p M` in the CRT argument (now marked `unknown`, matching
`trackF_composite_mem_A`, `Phase13FactorizedTarget.lean:407-417`); and *"no growth
signal: the largest validated `n` stays at 19 bits"* (`PHASE13_K_NEG_THREE_CENSUS.md:46-48`).
Phase 13's decision, still the honest one: the exact data does **not** justify expecting
the sharp semigroup at `k = −3` to be unbounded; the self-log mechanism (5 hits, the most
of any of the 18 `k` surveyed) is the only one that produced many witnesses
(`:52-56`; `PHASE13_TARGET_SELECTION.md:48`).

### 1.5 Explicit elements of `A(−3)` in Lean — search result: none

Search performed over `ProofGen/Erdos479/*.lean` for `(-3)`, `neg_three`, `negThree`,
`∈ A (-3`, and for the concrete numerals `917, 3223, 62911, 326329, 395819`:

- **0 theorems of the form `n ∈ A (-3)` exist.** 0 occurrences of any of the six
  concrete witnesses above. The Phase 11 witness section proves
  `3634 ∈ A (-30)`, `1738 ∈ A 36`, `15 ∈ A (-7)`, `1727 ∈ A 7`
  (`Phase11DivisorSpectrum.lean:254-288`) — `k = −3` is conspicuously absent.
- False positives accounted for: `Phase10StructuralAndObstructions.lean:445`
  `reciprocalTwo_mem_A ⟨-3, by norm_num⟩ …` is the `Even (−6)` proof inside the
  `10009593662 ∈ A (−6)` witness (`:420-445`), **not** `k = −3`. All `(-3)` hits in
  `Phase13FactorizedTarget.lean:221-241` belong to the norm-form theorem of §4
  (about `4^p + 3`, not membership in `A`).
- The machinery needed exists and is generic: `trackF_pair_mem_A`
  (`TrackFAnalyticDynamics.lean:183-209`), `selfLog_mem_A`
  (`Phase11DivisorSpectrum.lean:86-94`), `trackF_composite_mem_A`
  (`Phase13FactorizedTarget.lean:413-418`). So this is a one-afternoon gap, not a
  research gap (§5, R1).

Computational (non-Lean) witnesses for `A(−3)` currently known: the six `n` of §1.4,
plus `1` (trivial, `1 ∣ 2^1 + 3`). Phase 16's tower-search seed list
(`n ≤ 10⁵`) is `{1, 5, 917, 3223, 62911}` (`research/phase16/PHASE16_NESTED_TOWER_SEARCH.md:51`).

---

## 2. Conditional-on-supply statements worth formalising at `k = −3`

All of the following are one-line instantiations of proved generic theorems. They add
no new proof content, but they (a) fix the exact remaining hypotheses at `k = −3` in
one place, (b) prevent the two common mis-citations corrected in §0, and (c) give the
seed hunt a precise target predicate to aim at. Names below are proposals.

### C1–C4. Supply ⟹ infinite, instantiated

```lean
-- C1 (no side hypotheses at all):
theorem A_neg_three_infinite_of_reciprocalTwoPrimeSupply
    (hs : ReciprocalTwoPrimeSupply (-3)) : (A (-3)).Infinite :=
  reciprocalTwoPrimeSupply_implies_infinite hs
-- `Phase15OddSupply.lean:284-286`

-- C2 (solutionSet form; hk1 discharged):
theorem solutionSet_neg_three_infinite_of_reciprocalTwoPrimeSupply
    (hs : ReciprocalTwoPrimeSupply (-3)) : (solutionSet (-3)).Infinite :=
  reciprocalTwoPrimeSupply_implies_solutionSet_infinite (by norm_num) hs
-- `Phase15OddSupply.lean:289-292`

-- C3 (self-log supply; no side hypotheses):
theorem A_neg_three_infinite_of_selfLogSupplyOdd
    (hs : SelfLogSupplyOdd (-3)) : (A (-3)).Infinite :=
  selfLogSupplyOdd_implies_infinite hs
-- `Phase12SupplyEquivalence.lean:196-208`

-- C4 (exact dictionary at k = -3; hk2 : ∀ i, (-3) ≠ 2^i by positivity):
theorem reciprocalTwoPrimeSupply_neg_three_iff_trackF :
    ReciprocalTwoPrimeSupply (-3) ↔ TrackFPairHypothesis (-3) :=
  reciprocalTwoPrimeSupply_iff_trackF (fun i h => by
    have hpos : (0 : ℤ) < 2 ^ i := pow_pos (by norm_num) i; omega)
-- `Phase15OddSupply.lean:209-281`; hk2 usage at :220,:246
```

Recall what the hypotheses say at `k = −3` (`Phase15OddSupply.lean:190-194,196-198`):
`ReciprocalTwoPrimeSupply (−3)`: ∀ `B`, ∃ primes `B < p < q`, `a < ord_p(2)`,
`2^a ≡ −3 (mod p)`, `q ∣ 2^p + 3`, `q ≡ a [MOD ord_p(2)]` (the second divisibility
`p ∣ 2^q + 3` then follows from `two_pow_sub_dvd_iff_modEq_discreteLog`, `:84-108`).
`SelfLogSupplyOdd (−3)`: ∀ `B`, ∃ prime `p > B` and odd prime `a > 2`, `a < p`,
`2^a ≡ −3 (mod p)`, `a ∣ 2^p + 3` — i.e. `a = a_p` prime and dividing `2^p + 3`.
Both remain `[OPEN]`. Note C3 is *strictly stronger* than needed for supply in
general (C1 allows any hit prime `q`, composite-track partners aside) but is the
form the `k = −3` data actually exhibits (§1.4, rows 7–11).

### C5. The Phase 22 base-2 signed chain, instantiated — with *no* abc

```lean
theorem solutionSet_neg_three_infinite_of_signed_chain {B₀ : ℕ}
    (hω : ∀ p > B₀, p ∈ admissibleTwoPrimes (-3) → 0 < omegaTwo (-3) p)
    (hS : Filter.Tendsto (sumInvPrimeTwo (-3)) Filter.atTop Filter.atTop)
    (hs : SignedEquidHypTwo (-3)) :
    (solutionSet (-3)).Infinite :=
  solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_signedEquidTwo
    (by norm_num) hω hS hs
-- `Phase22SignedEquid.lean:119-128`
```

Decomposition of the remaining hypotheses, exactly as named in Lean:
- `hω` — eventual non-smoothness at `k = −3` (`Phase16HDBridgeTwo.lean:181` def).
  `[COMPUTED]` true to `10⁶` (§1.2); `[OPEN]` in general. **No abc input exists
  for base 2**: `no_primorial_constant_for_base_two` (`Phase20AbcBridge.lean:132`)
  kills the Phase 19 primorial/`AbcPow10` port, and `Phase22SignedEquid.lean:118`
  records "abc cannot supply the first at base 2". Do not write
  "abc + Σ1/p + signed ⟹ `A(−3)` infinite" — that sentence conflates the base-4
  theorem (`:53-61`, even `k ≠ 0` only) with the base-2 theorem.
- `hS` — divergence of `sumInvPrimeTwo (−3)` (`Phase20AbcBridge.lean:212`).
  `[OPEN]`; finite evidence §1.3 (note the computed `S = Σ 1/φ(d_p)` dominates
  `Σ 1/p` termwise, so §1.3 supports but does not establish `hS`).
- `hs` — `SignedEquidHypTwo (−3)`: `∃ X₀, ∀ X ≥ X₀, (1/2)·mainTwo (−3) X ≤ nuSumTwo (−3) X`
  (`Phase22SignedEquid.lean:101-102`). `[OPEN]`, heuristically true, not provable by
  Chebotarev/GRH/variance shortcuts (`research/phase22/PHASE22_SIGNED_THEORY.md:23-41`,
  verdict HT-AD `:684-724`).
- The intermediate bare form is also worth naming:
  `Tendsto (nuSumTwo (-3)) atTop atTop → ReciprocalTwoPrimeSupply (-3)`
  (`Phase22SignedEquid.lean:82-90`) and `→ (solutionSet (-3)).Infinite` with `hk1`
  (`:94-98`). Red-team caution (`PHASE22_FINAL_REPORT.md:54-57`): bare `nuSumTwo → ∞`
  is informally close to supply itself (repackaging); the ratio/signed form (`hs` + `hS`)
  carries the extra content. Name the signed form, not the bare form, as the target.

### C6. Admissible infinitude, instantiated (already proved; cite, don't reprove)

`(admissibleTwoPrimes (-3)).Infinite := admissibleTwoPrimes_infinite (by norm_num) (by norm_num) (by norm_num)`
(`Phase16OddInfinitude.lean:104`). Hypothesis-free after instantiation. Value: none
beyond documentation — subject to the §1.1 scope warning.

### Remaining-hypothesis ledger at `k = −3`

| hypothesis | status | evidence at `k = −3` |
|---|---|---|
| `ReciprocalTwoPrimeSupply (−3)` | OPEN | 5 reciprocal pairs total, all `q ≤ 5531` (§1.4) |
| `SelfLogSupplyOdd (−3)` | OPEN | 5 self-log hits, all `p ≤ 5531`; richest of 18 `k` surveyed |
| `Tendsto (nuSumTwo (−3))` | OPEN (≈ supply strength) | hits `ν_p > 0` only at the §1.4 pairs in all censuses |
| `hω` eventual `ω₂ ≥ 1` | OPEN | 0 failures to `10⁶` (§1.2) |
| `hS` `Σ_{adm} 1/p → ∞` | OPEN | `S_{1/φ}(10⁶) = 2.531`, slope 0.952 (§1.3) |
| `SignedEquidHypTwo (−3)` | OPEN | random-model only; truncated data cannot decide (Phase 22, S2) |
| unbounded sharp semigroup | OPEN | 12 semigroup hits / 631 admissible; no growth in `p` (§1.4) |

---

## 3. Seed taxonomy — what finite objects would / would not buy

**Standing rule (precise form).** Every infinitude theorem in the repo has a
`∀ B, ∃ … > B` supply hypothesis or a divergence hypothesis
(`reciprocalTwoPrimeSupply_implies_infinite`, `selfLogSupplyOdd_implies_infinite`,
`trackF_infinite_of_pairHypothesis` — `TrackFAnalyticDynamics.lean:214-219` —
and the Phase 22 chains). Every *seed* theorem is a one-step implication
`finite configuration → n ∈ A k`. There is no theorem of the form
`(∃ seed) → (A k).Infinite` for any `k`, and none can exist from the seed theorems
alone: a finite set `A(−3) = {5, 917, 3223, 62911, …}` containing every known seed
is compatible with all proved implications, because each adjoining/coherent step
requires a *fresh* prime with a congruence/divisibility that existing results do
not supply. Increasing the largest known element, or the count of known elements,
changes the finite evidence; it does not change the logical status. What a seed
*can* do is (i) break a proved-searched cap (depth/size maxima below), (ii) provide
a new base point for adjoining attempts, (iii) test growth heuristics.

| finite object | witness theorem (generic) | already known at `k=−3` | a new one WOULD show | would NOT show |
|---|---|---|---|---|
| reciprocal pair `(p,q)`, `p<q`, `q∣2^p+3`, `p∣2^q+3` ⇒ `pq ∈ A(−3)` | `trackF_pair_mem_A` (`TrackFAnalyticDynamics.lean:183`) | 5 pairs, max `n = 395819` (19 bits) | largest element grows beyond 19 bits; representations exist at large `p` | infinitude; any `∀B` statement; growth trend (single point) |
| self-log pair: `a_p` prime, `a_p ∣ 2^p+3` ⇒ `p·a_p ∈ A(−3)` | `selfLog_mem_A` (`Phase11DivisorSpectrum.lean:86-94`); `a_p < p` free since `a_p < d_p ≤ p−1` | 5 hits (mirrors of the pairs) | `SelfLogSupplyOdd` has instances at arbitrarily large *tested* `p`; strongest finite pattern available | `SelfLogSupplyOdd (−3)` itself (needs ∀B) |
| composite sharp `(p,M)`: `M∣2^p+3`, `M≡a_p (mod d_p)`, `Coprime p M`, `ord_M(2) ∣ p(M−1)` ⇒ `pM ∈ A(−3)` | `trackF_composite_mem_A` (`Phase13FactorizedTarget.lean:413`) | rows §1.4 are all prime `M` (or `M=1`); no composite-`M` validated example at `k=−3` | mechanism beyond prime partners; first genuinely composite witness | unbounded sharp semigroup (Phase 13's exact open question, `PHASE13_K_NEG_THREE_CENSUS.md:52-54`) |
| coherent pool: `S` odd primes, `p−1∣L`, `2^E≡−3 (mod p)` on `S`, `∏S≡E (mod L)` ⇒ `∏S∈A(−3)` | `coherent_pool_mem_A` (`Phase14CoherentPool.lean:60-95`) | exhaustive `E ≤ 120`: max size **1**, only `{5}` at `E=1`, `n=5` (`research/phase14/PHASE14_COHERENT_POOL.md:20-35`) | a size-≥2 pool breaks the observed cap; multiprime (non-pair) witness | infinite pool: fixed-`E` pools are finite (`finite_pool_of_ne_two_pow`, `Phase14CoherentPool.lean:100-108`; `−3 ≠ 2^E` ∀E); `E → ∞` across pools is again supply |
| nested-tower step: `n∈A(−3)`, `ord(2 mod oddPart n) ∣ ord_r(2)`, `r∣2^n+3`, `r∤2n` ⇒ `nr∈A(−3)` | `nested_order_adjoin_mem_A` (`Phase15NestedTower.lean:34-38`); Fermat form `:72-80` | strict search (Fermat `s≤8`, seeds `≤10⁵`): max depth **1** (`1→5`); at `n=917` every Fermat level fails (nesting or gcd=1) (`research/phase16/PHASE16_NESTED_TOWER_SEARCH.md:63,89,126-133,193`) | first depth-≥2 chain; first adjoining step from a large seed (`326329`, `395819` were above the Phase 16 seed bound) — a genuine mechanism break | an infinite tower: each step needs a fresh `r` with `r∣2^n+3` of nested order — that existence is the unproved supply in iterative form |

Ranking for a seed hunt, by information gained per finite object found:

1. **Depth-≥2 nested tower at `k=−3`** (adjoin a *new* prime to `917`, `3223`,
   `62911`, `326329` or `395819`, nested or not — the general
   `preseed_adjoin_prime_iff` step suffices). Currently every adjoining attempt
   from these seeds fails on nesting/divisibility in the searched ranges; one
   success refutes the "tower depth 1" empirical cap and produces an element of
   `A(−3)` with ≥3 prime factors (for the pair seeds), a type never seen at `k=−3`.
2. **Coherent pool of size ≥2** for some `E`: same multiprime novelty, and pools
   at varying `E` are the only seed type whose *definition* contains a potential
   iteration (`E := ∏S` self-reference is suggestive but unproved to iterate).
3. **Reciprocal/self-log pair with large `p`** (say `p > 10⁶`, beyond all current
   censuses at this `k`): directly tests the "no growth signal" verdict of
   §1.4. A pair with `p` large and `q = a_p` small (self-log shape) is the
   pattern the data favours; a pair with both large would be far stronger evidence
   for `ReciprocalTwoPrimeSupply`, since it also shows hit primes `q ≡ a_p (mod d_p)`
   occur at large `p`, not only via `M = a_p`.
4. **Composite sharp `M`**: valuable as mechanism diversification, but the
   Phase 12/13 data say sharpness is *not* the bottleneck at `k = −3` — semigroup
   membership (12/631) is. A composite example would not change that calculus.

In all four cases: record the object, formalise `n ∈ A(−3)` (§5 R1/R2), and state
explicitly "finite seed; implies nothing about infinitude without a supply mechanism".

---

## 4. Norm-form obstruction for `k = −3` — exact statement

**Theorem (Eisenstein constraint) `[PROVED-LEAN]`.**
`mod_three_eq_one_of_prime_dvd_four_pow_add_three {p q : ℕ} (hq : q.Prime)
(hq2 : q ≠ 2) (hq3 : q ≠ 3) (hdvd : q ∣ 4^p + 3) : q % 3 = 1`
(`ProofGen/Erdos479/Phase13FactorizedTarget.lean:229-230`).
Proof in one line: `x = 2^p` satisfies `x² ≡ −3 (mod q)`, so `y = (x−1)/2` satisfies
`y² + y + 1 = 0`, `ord(y) = 3`, hence `3 ∣ q−1` (`:226-228,240-264`).
Paper strengthening (`research/phase13/PHASE13_NORM_FORMS.md:19-31`): for
`x² + 3y²` with `gcd(x,y)=1`, odd prime `q ∣ x²+3y²` gives `q = 3` (iff `3∣x`) or
`q ≡ 1 (mod 3)` [via `(−3/q) = (q/3)`]; for `4^p + 3 = (2^p)² + 3·1²` neither
`q = 2` (value odd) nor `q = 3` (`4^p+3 ≡ 1 (mod 3)`) can occur, so **every**
prime divisor of `4^p + 3` is `≡ 1 (mod 3)`. The Lean hypotheses `q≠2, q≠3` are
redundant-but-harmless (Phase 15 red team P13-10,
`research/phase15/PHASE15_REDTEAM_AUDIT.md:58`).

**Consequences — base 4 only (`PHASE13_NORM_FORMS.md:33-48`).** Let `p` be base-4
admissible for `−3` (`d = ord_p(4)`, `a` with `4^a ≡ −3 (mod p)`, `gcd(a,d)=1`).
Every divisor `M` of `4^p + 3` is `≡ 1 (mod 3)`, hence a target-class divisor
`M ≡ a (mod d)` forces `a ≡ 1 (mod gcd(3,d))`; if `3 ∣ d` and `a ≡ 2 (mod 3)` then
**no** divisor of `4^p + 3` lies in the target class (`ν₄(p) = 0`). Computation
(base 4, `p < 5000`): 102 admissible, 88 with `3 ∣ d`, of which 48 compatible
(`a ≡ 1`) and **40 excluded** (`a ≡ 2`); e.g. `p=13 (d=6,a=5)`, `p=19 (d=9,a=2)`
excluded, `p=7 (d=3,a=1)` compatible.

**Scope limits — read before citing.**
1. **Base:** the theorem concerns `2^{2p} + 3`. For the odd track's `2^p + 3` it is
   false: `5 ∣ 2^5+3`, `5 ≡ 2 (mod 3)` (`PHASE13_NORM_FORMS.md:13`). It excludes
   nothing about `ν₂` at `k = −3`.
2. **Necessity only:** prime divisors lie in `ker χ₃`, an index-2 subgroup of
   `(ℤ/d)^×`; `a ∈ ker χ₃ ⇏ a ∈ H_p ⇏ a ∈` bounded semigroup. The trivial divisor
   `4^p+3` itself satisfies the character condition yet misses the target class
   `a_p (mod d_p)` for all but finitely many `p` (Lemma U,
   `admissibleFourPrimes_discreteLog_endpoint_finite`; `PHASE13_NORM_FORMS.md:88,124`).
   Phase 13 verdict: "real class exclusion; fixed-modulus dead end for supply" (`:103`).
3. **Formalisation status:** only the prime-divisor statement above is in Lean.
   The divisor-product form (`M ∣ 4^p+3 → M % 3 = 1`) and the no-witness corollary
   (L5/L6 of `PHASE13_NORM_FORMS.md:117-118`) are **not** formalised (auditor grep:
   0 hits for the proposed names in `ProofGen/`).

---

## 5. Recommended formalisable statements for the lead (ranked)

- **R1 (do first; closes §1.5).** Kernel-checked witnesses in a new
  Phase 23 module, following the `Phase11DivisorSpectrum.lean:254-288` pattern
  (`by decide` on `ZMod` equalities; exponent reduction `pow_add`/`pow_mul` for
  the `2^5531` divisibility, as in `Phase10StructuralAndObstructions.lean:426-445`):
  `5 ∈ A (-3)` (direct: `(5:ℤ) ∣ 2^5 + 3` by `norm_num`),
  `917 ∈ A (-3)` via `selfLog_mem_A (p:=131) (a:=7)` (mirrors §1.4 row 7),
  and if cheap `3223`, `62911`, `326329`, `395819 ∈ A (-3)` via
  `trackF_pair_mem_A` on the five pairs. These are the first `∈ A (-3)` theorems
  in the project; each is a finite check, no new proof idea needed.
- **R2.** The §2 instantiations C1–C3 and the Phase 22 chain C5 as named
  corollaries at `k = −3`, with `hk1`/`hk2` discharged by `norm_num`/positivity.
  Purpose: a single, correctly-scoped target statement ("the three remaining
  inputs are `hω, hS, hs` — no abc") to replace the conflated form.
- **R3.** Norm-form corollaries L5/L6 (§4, item 3), explicitly labelled base 4.
  Low priority for the odd track; formalise only if the lead wants the
  base-4 exclusion on record. Do not state any mod-3 claim about `2^p + 3`.
- **Not recommended:** reproving admissible infinitude at `k = −3` (C6 is a
  citation); any "finite seed ⟹ infinite" formulation (false-to-known-methods,
  §3 standing rule); any bare `nuSumTwo → ∞` target without the signed ratio (§2, C5 note).

## Sources

Phase 12 spectrum: `research/phase12/PHASE12_SPECTRUM_SUBGROUP.md`,
`research/phase12/computational/phase12_spectrum_subgroup.json`.
Phase 13: `PHASE13_TARGET_SELECTION.md`, `PHASE13_K_NEG_THREE_CENSUS.md`
(+ `computational/phase13_k_neg_three_exact.json`), `PHASE13_NORM_FORMS.md`,
`PHASE13_FINAL_REPORT.md`. Phase 14: `PHASE14_COHERENT_POOL.md`.
Phase 15: `PHASE15_REDTEAM_AUDIT.md`. Phase 16:
`PHASE16_BASE2_INFINITUDE_DESIGN.md`, `PHASE16_NESTED_TOWER_SEARCH.md`.
Phase 17: `PHASE17_FINAL_REPORT.md`, `PHASE17_SMOOTH_VALUES_THEORY.md`.
Phase 18: `PHASE18_SMOOTHNESS_TWO_SEARCH.md`, `PHASE18_HD_DIVERGENCE_TWO.md`,
`PHASE18_FINAL_REPORT.md`. Phase 20: `PHASE20_RECIPROCAL_ATTACK.md`.
Phase 22: `PHASE22_SIGNED_THEORY.md`, `PHASE22_FINAL_REPORT.md`.
Lean: `Phase11DivisorSpectrum.lean`, `Phase12SupplyEquivalence.lean`,
`Phase13FactorizedTarget.lean`, `Phase14CoherentPool.lean`,
`Phase15OddSupply.lean`, `Phase15NestedTower.lean`, `Phase16OddInfinitude.lean`,
`Phase16HDBridgeTwo.lean`, `Phase20AbcBridge.lean`, `Phase22SignedEquid.lean`,
`TrackFAnalyticDynamics.lean` (all under `ProofGen/Erdos479/`).
Auditor re-verification: §1.4 witness table recomputed with
`pow(2,n,n) == (−3) % n` (11/11) and self-log congruences for rows 7–11 (5/5).
No `lake build` was run (no Lean edited); no claim here upgrades any `[OPEN]` item.
