# Phase 47 — Verification-Route Audit (S2)

**Scope.** For new search hits `n ∈ A(k)` (`A k = {n : ℕ | 0 < n ∧ (n:ℤ) ∣ 2^n − k}`,
`ProofGen/Erdos479/Statement.lean:34-35`), which *kernel-verified* Lean
formalization route is cheapest, by shape of `n`? Deliverable is this file only;
no Lean files were edited by S2. Scratch checks were run in temp files under
`C:\Users\davea\AppData\Local\Temp\opencode\phase47_scratch\`, each importing
`ProofGen.Erdos479.Phase46Euler` (plus `Phase11DivisorSpectrum` for the two
self-log replicas), via `lake env lean <file>` on
`leanprover/lean4:v4.36.0` (`lean-toolchain`). No `sorry`, no `native_decide`
anywhere below (project rules, `AGENTS.md` §§1,3,5).

**Timing caveat.** First-round timings were polluted by concurrent Phase-47
search processes on the same machine (100% CPU; a control case went
9.6s → 42s). All timings quoted in §3 as "clean" are re-runs after load dropped,
with a fixed import baseline: `example : 5 ∈ A (-3) := ⟨by norm_num, by decide⟩`
(importing `Phase46Euler`) = **9.3s** wall. Deltas over baseline are the
decide/kernel cost. Success/failure (kernel verdicts) are load-independent.

---

## 1. Inventory of existing witness theorems

Route tags: **D** = direct `decide` on `∈ A`; **Z** = single-modulus
`ZMod n` decide (possibly exponent-split); **P-even** = 2-anchored pair;
**P-odd** = odd pair; **SL** = self-log pair; **C** = manual CRT assembly
(`Nat.Coprime.mul_dvd`); **N** = squarefree network iff; **S** = sharp /
Carmichael composite criterion.

### 1.1 Direct-decide witnesses (`Phase23HTAD.lean:471-498`)

All of the form `⟨by norm_num, by decide⟩` under
`set_option exponentiation.threshold 1000000` + `set_option maxRecDepth 100000`
(the `5 ∈ A (-3)`, line 473, needs neither):

| seed | theorem | route |
|---|---|---|
| 5, 917, 3223, 62911, 326329, 395819 ∈ A(-3) | `five_mem_A_neg_three`, `mem_A_neg_three_{917,3223,62911,326329,395819}` | **D** (settings above) |

### 1.2 Pair / chain witnesses (`Phase9DirectSeed.lean`)

Generic lemmas used: `trackF_pair_mem_A` (`TrackFAnalyticDynamics.lean:183`,
odd `p·q`) and `reciprocalTwo_mem_A` (`Phase9ReciprocalOrders.lean:73`,
`2·p·q`). Residues are proved by *doubling chains* in `ZMod q`:
`(2:ZMod q)^8 = 256 := by decide`, then `^16, ^32, …` by
`rw [show 16 = 8*2 by norm_num, pow_mul, …]; decide`, finishing with a
`pow_add` decomposition of the exponent; the small-prime side often uses an
order split `exp = ord*t + r` with `(2:ZMod p)^ord = 1` by `decide`.
Conversion both ways via `ZMod.intCast_zmod_eq_zero_iff_dvd`.

| seed | factorization | theorem (line) | route |
|---|---|---|---|
| 7 ∈ A 9 | prime | `gap_nine_witnesses` (43) | **D** small |
| 2228071 ∈ A 9 | 17·131063 | `gap_nine_witnesses` (43) | **P-odd** (`trackF_pair_mem_A`) |
| 16888457 ∈ A 9 | 239·70663 | `gap_nine_witnesses` (43) | **P-odd** |
| 5 ∈ A 27 | prime | `gap_twenty_seven_second_witness` (125) | **D** small |
| 174934013 ∈ A 27 | 11213·15601 | `gap_twenty_seven_second_witness` (125); alias `mem_A_27_174934013` (`Phase25MV.lean:193`) | **P-odd** (chains to 2^8192 both sides) |
| 31 ∈ A (-29) | prime | `gap_neg_twenty_nine_second_witness` (194) | **D** small |
| 1502261 ∈ A (-29) | 47·31963 | `gap_neg_twenty_nine_second_witness` (194) | **P-odd** (`trackF_pair_mem_A`, applied at file line 267) |
| 2 ∈ A 6 | prime | `even_six_anchored_witness` (272) | **D** small |
| 6611474 ∈ A 6 | 2·211·15667 | `even_six_anchored_witness` (272); alias `mem_A_6_6611474` (`Phase27BM.lean:212`) | **P-even** |
| 16666 ∈ A 10 | 2·13·641 | `reported_witnesses_verified` (332) | **P-even** |
| 167716 ∈ A 12 | 4·23·1823 | `reported_witnesses_verified` (332) | **C** manual (4 via `pow_dvd_pow`; 23 via ord-11 split; 1823 via `(2:ZMod 1823)^92 = 12` + `ZMod.pow_card`) |
| 125714 ∈ A 12 | 2·239·263 | `reported_witnesses_verified` (332) | **P-even** |
| 2, 10 ∈ A (-6) | — | `k_neg_six_tk_1030_not_mem` (535) | **D** small |
| 1030 ∈ A (-6) | 2·5·103 | same (proof at 538-564) | **C** manual (ord splits mod 5, mod 103) |

### 1.3 Self-log witnesses (`Phase11DivisorSpectrum.lean`)

Generic lemmas: `selfLog_two_mul_mem_A` (66, even `k`, base 4, concludes
`2·p·a ∈ A k`) and `selfLog_mem_A` (86, base 2, concludes `p·a ∈ A k` — note:
no parity hypothesis on `k` in the statement). Both hypotheses
`(4:ZMod p)^a = k` resp. `(a:ℤ) ∣ 4^p − k` are discharged by plain `decide`
in every concrete use (exponents ≤ 227 except §1.8).

| seed | theorem (line) | pair |
|---|---|---|
| 3634 = 2·79·23 ∈ A (-30) | `selfLog_witness_neg_thirty` (256) | p=79, a=23, **SL-even** |
| 1738 = 2·79·11 ∈ A 36 | `selfLog_witness_thirty_six` (265); alias `mem_A_36_1738` (`Phase24AvgChar.lean:394`) | p=79, a=11, **SL-even** |
| 21338 = 2·227·47 ∈ A 36 | `mem_A_36_21338` (`Phase24AvgChar.lean:398`) | p=227, a=47, **SL-even** |
| 15 = 5·3 ∈ A (-7) | `selfLog_witness_neg_seven` (274) | p=5, a=3, **SL-odd** |
| 1727 = 157·11 ∈ A 7 | `selfLog_witness_seven` (283) | p=157, a=11, **SL-odd** |
| 13·1727 = 22451 ∈ A (7^13) | `powerTransfer_witness` (293) | Fermat-on-base transfer `mem_A_prime_mul_of_prime_dvd_two_pow_sub` (214) applied to 1727 |

### 1.4 Network / sharp-composite witnesses (`Phase10*`)

| seed | theorem | route |
|---|---|---|
| 2838 = 2·3·11·43 ∈ A (-8) | `k_neg_eight_non_cyclic_mem_A` (`Phase10ReciprocalNetworks.lean:524`) | **N**: `squarefree_anchored_network_mem_A_iff` (151) at c=1, S={3,11,43}, conditions by `decide` |
| 27962 = 2·11·31·41 ∈ A 4 | first conjunct of `k_four_c2_unweighted_cycle_counterexample` (537) | **N** at c=1 (the c=2 analogue is *false* — cautionary) |
| 215326 = 2·23·4681 ∈ A 2 (4681=31·151) | `composite_only_two_witness` (595) | **S**: `two_mul_prime_mul_composite_mem_A_iff` (305) + `CompositeSharp` by case split r∈{31,151} |
| 10009593662 = 2·83·60298757 ∈ A (-6) | `k_neg_six_new_pair_witness` (`Phase10StructuralAndObstructions.lean:412`) | **P-even**, ord-82 split mod 83 + doubling chain mod 60298757 |
| 9227438 = 2·11·419429 ∈ A 14 | `k_14_new_pair_witness` (451) | **P-even**, ord-10 split mod 11 + chain mod 419429 |

Negative control (not a seed): `81370 ∉ A (-6)` despite a directed 3-cycle
(`Phase10ReciprocalNetworks.lean:501`) — pairwise cycle conditions alone are
*not* sufficient for ≥3 odd primes; use the network iff (§2.4), not a cycle.

### 1.5 Single-modulus / CRT witnesses elsewhere

| seed | theorem | route |
|---|---|---|
| 10669 ∈ A 6 | inside `even_ne_zero_exists_two_gt_one_mem_A` (`SubclassClassification.lean:1314`, proof at 1321-1329; **no standalone named theorem**) | **Z**: `(2:ZMod 10669)^10669 = 6` by `rw [show 10669 = 100*106+69, pow_add, pow_mul]; decide` — no `set_option` |
| 4700063497 = 19·47·5263229 ∈ A 3 | `witness_4700063497_mem_A_three` (`LocalObstructions.lean:95`) | **C**: three components via ord splits (18, 23) and `ZMod.pow_card` (n = 5263229·893), assembled by `IsCoprime.mul_dvd` |
| 57 ∈ A 65 | `fifty_seven_mem_A_sixty_five` (`HigherOrderMonomialChains.lean:307`) | **Z** on composite modulus 57: `(2:ZMod 57)^57 = 65` via ord split 57 = 18·3+3 |
| 2 ∈ A k (k even) | `two_mem_A_of_even` (`LocalObstructions.lean:89`) | closed form |
| p ∣ 2−k ⇒ p ∈ A k | `prime_mem_A_iff` (`LocalObstructions.lean:69`) | closed form (any prime) |

### 1.6 Parametric families (no fixed seed; n or k symbolic)

- `3^m ∈ A (-1)` ∀m — `mem_A_neg_one_omegaO_le_one_iff` (`BoundedSupport.lean:101`). **Prime-power shape, all exponents, symbolic proof.**
- `2^a · p ∈ A (2^(2^a))` ∀ odd prime p — `two_pow_two_pow_mul_prime_mem_A` (`BoundedSupport.lean:167`).
- `85 ∈ A (2−5^m)` (m≡12 mod 16), `365 ∈ A (2+5^m)` (m≡15 mod 72),
  `133 ∈ A (2−7^m)` (m≡1 mod 3) — `Phase6PrimePowerGap.lean:475,502,527`,
  via `two_prime_add_mul_prime_pow_mem_A` (405) / `crt_prime_pair_gap_family_signed_mem_A` (441).
  Analogues `185`, `745`, `217`, `15 ∈ A (2±3^…)` in `Phase7PrimePowerGap`, `Phase8TransferGraph`, `TransferAndMultiplicity`.
- Generic composite-partner lemmas (apply to any future hit of the shape):
  `composite_spectrum_mem_A` (`Phase11DivisorSpectrum.lean:180`),
  `carmichael_divisor_mem_A` (`Phase13FactorizedTarget.lean:69`),
  `mem_A_of_compHit` (`Phase36Comp.lean:44`),
  `mem_A_of_sharpCompHit` (`Phase37Sharp.lean:41`),
  `two_pow_mul_prod_prime_pow_mem_A_iff_orderOf` (`WeakenedReductions.lean:573`, Finset/prime-power general form).

### 1.7 Prime-power criterion lemmas (routes, §2.3)

`odd_prime_pow_mem_A_iff` (`Phase6PrimePowerGap.lean:362`),
`prime_sq_mem_A_iff` (`TransferAndMultiplicity.lean:582`).

### 1.8 New Phase-47 file present in the tree during this audit (sister subagent)

`ProofGen/Erdos479/Phase47Seeds.lean` (untracked at audit time) contains four
self-log witnesses, formalized exactly as in §1.3:

| seed | theorem | pair | settings |
|---|---|---|---|
| 3763 = 53·71 ∈ A 12 | `mem_A_12_3763` (32) | `selfLog_mem_A` p=71, a=53 | none |
| 1803962 = 2·179·5039 ∈ A 12 | `mem_A_12_1803962` (42) | `selfLog_two_mul_mem_A` p=5039, a=179 | `set_option maxRecDepth 10000` only |
| 1010 = 2·5·101 ∈ A 14 | `mem_A_14_1010` (51) | `selfLog_two_mul_mem_A` p=101, a=5 | none |
| 2951 = 13·227 ∈ A 20 | `mem_A_20_2951` (60) | `selfLog_mem_A` p=227, a=13 | none |

S2 checked this file read-only: `lake env lean ProofGen/Erdos479/Phase47Seeds.lean`
→ **exit 0** (one warning: exponent 5039 exceeds default threshold 256; warning,
not an error — see §2.5). **Status note:** when S2 first encountered this file
it was untracked and unimported; by the final check in this audit it had been
tracked and imported (`ProofGen.lean:108`). S2 did not run a full `lake build`
or `#print axioms` on it (deliverable constraint) — before citing these four
as library seeds in a signed-off build, the integrator should confirm the
full `lake build` including this import exits 0 and audit axioms per
`AGENTS.md` §4.

---

## 2. Cheapest route per hit shape

### 2.0 Universal shortcut (try first for n ≤ 10^7): direct `decide`

For *any* shape, if `n` is at most a few million, the cheapest formalization
by far is the one-liner (kernel-verified, §3):

```lean
set_option exponentiation.threshold 10000000 in   -- must exceed n (the exponent)
set_option maxRecDepth 100000 in
theorem mem_A_… : n ∈ A k := ⟨by norm_num, by decide⟩
```

The repo-standard settings are `exponentiation.threshold 1000000` +
`maxRecDepth 100000` (§1.1). **The threshold must exceed the exponent `n`**;
the default is 256 and failure is immediate (§3: 1738 and 10669 both fail
without settings). ZMod-pow goals are exempt in practice (binary `npow`):
`(2:ZMod n)^n = k := by decide` passed with *no* settings at n=1738, 10669,
and the split variant `rw [show n = 100*t+r …, pow_add, pow_mul]; decide`
(repo route for 10669) also passed.

**Hard ceiling for direct route:** at `n = 174934013` direct `decide` fails in
the kernel — `(kernel) the kernel refused to evaluate Nat.pow because the
result would exceed the maximum numeral size; increase the
LEAN_NAT_MAX_SIZE…` — even with threshold 10^9 / maxRecDepth 10^6, and setting
`LEAN_NAT_MAX_SIZE=1000000000` through `lake env` did not lift it in S2's
scratch test. A committed proof must pass plain `lake build` (`AGENTS.md` §3),
so do not design routes that depend on a non-default environment. Direct
route: **proven ≤ 6,611,474** (scratch, §3), **proven impossible at
174,934,013** under default settings; bracket (10^7, 1.75×10^8) untested —
use the shape routes below there (the repo does exactly this for 174934013).

### 2.1 n = 2·p·q (p<q odd primes, k even)

Use `reciprocalTwo_mem_A` (`Phase9ReciprocalOrders.lean:73`):
needs `(p:ℤ) ∣ 2^(2q) − k` and `(q:ℤ) ∣ 2^(2p) − k` (cross divisibilities;
Fermat `ZMod.pow_card` inside the lemma lifts them to `2^(2pq)`).
Residue proofs, repo pattern:

- small prime side: order split — `exp = ord*t + r`, `(2:ZMod p)^ord = 1` and
  `(2:ZMod p)^r = k` by `decide`, then `pow_add, pow_mul` (e.g. mod 83, ord 82;
  mod 11, ord 10; mod 131063 the exponent is just 17, no split needed).
- large prime side: doubling chain `(2:ZMod q)^8 = 256`
  (or the true reduced value) by `decide`, squaring up via `pow_mul`
  to `2^16, 2^32, …`, final `pow_add` binary decomposition of `2p`.

Cheaper when the pair is *self-log* (`q := a` is the base-4 discrete log of
`k` mod `p`): `selfLog_two_mul_mem_A` (`Phase11DivisorSpectrum.lean:66`)
reduces the two goals to `(4:ZMod p)^a = (k:ZMod p)` and `(a:ℤ) ∣ 4^p − k`,
both `by decide` in all repo uses (exponents ≤ 5039, §1.8). This is the
route for 1738, 21338, 3634, 1010, 1803962.

Repo scale proof: n = 10,009,593,662 works this way (exponents after
reduction ≤ 166; the 60M modulus only enters tiny `ZMod` decides).

### 2.2 n = p·q (odd primes p≠q; k odd or even)

Use `trackF_pair_mem_A` (`TrackFAnalyticDynamics.lean:183`): needs
`(q:ℤ) ∣ 2^p − k` and `(p:ℤ) ∣ 2^q − k`. Residues as in §2.1 (chains /
order splits). Self-log specialization: `selfLog_mem_A`
(`Phase11DivisorSpectrum.lean:86`) with goals `(2:ZMod p)^a = k` and
`(a:ℤ) ∣ 2^p − k` — but if `p` is large, prove the second goal in `ZMod a`
form (`(2:ZMod a)^p = k` via order split mod `a`) rather than as an `Int`
pow decide with exponent `p` (cf. how `Phase9DirectSeed` proves the
`11213 ∣ 2^15601 − 27` side: full chain mod 11213, exponent 15601 split in
binary). Repo scale: n = 174,934,013 (primes ≈ 1.5×10^4, chains to 2^8192).

### 2.3 n = p^e (prime power)

- `e = 1`: `prime_mem_A_iff` (`LocalObstructions.lean:69`): `p ∈ A k ↔ (p:ℤ) ∣ 2 − k`.
  Trivial `decide`/`norm_num`; unbounded in `p`.
- general `e ≥ 1`, odd p: `odd_prime_pow_mem_A_iff`
  (`Phase6PrimePowerGap.lean:362`):
  `p^e ∈ A k ↔ ((p^e:ℕ):ℤ) ∣ 2^(p^(e−1)) − k` (Euler totient; exponent drops
  by factor p). Remaining goal `(2:ZMod (p^e))^(p^(e−1)) = (k:ZMod (p^e))`:
  `decide` directly (binary pow in `ZMod` — scratch-tested at
  `p^e = 1093^2`, exponent 1093, modulus 1,194,649: pass, ~baseline), or
  reduce the exponent via an explicit small period: exhibit `d` with
  `(2:ZMod (p^e))^d = 1` by `decide` and `d ∣ p^(e−1) − t` by `decide`, where
  `(2:ZMod (p^e))^t = k` by `decide` for small `t`; combine by
  `pow_add`/`pow_mul`.
- `e = 2`: `prime_sq_mem_A_iff` (`TransferAndMultiplicity.lean:582`):
  `ℓ^2 ∈ A k ↔ (2:ℤ)^ℓ ≡ k [ZMOD ℓ^2]` — exponent drops from `ℓ^2` to `ℓ`.
- **Do not** try to prove `orderOf (2:ZMod (p^e)) = d` (or any `orderOf`
  equality) `by decide`: scratch test `orderOf (2:ZMod 17) = 8 := by decide`
  **fails** — `decide` gets stuck at `(orderOf 2).beq 8` after unfolding
  `Classical.propDecidable` (orderOf is noncomputable). Always go through
  `orderOf_dvd_iff_pow_eq_one.mpr` applied to an explicit `by decide` power
  equality, as the repo does everywhere.
- Symbolic all-`e` family already in repo: `3^m ∈ A (-1)` (§1.6).
- For `n = p^e ≤ 10^7` the §2.0 direct one-liner is still cheapest
  (scratch: `1194649 ∈ A 2` direct pass).

### 2.4 n with ≥3 prime factors

Two repo patterns; pick by anchor:

1. **Anchored squarefree** `n = 2^c · ∏_{p∈S} p` (k even context):
   `squarefree_anchored_network_mem_A_iff` (`Phase10ReciprocalNetworks.lean:151`)
   reduces to `((2^c:ℕ):ℤ) ∣ k` and, per prime,
   `(4:ZMod p)^(2^(c−1) · ∏_{erase p}) = (k:ZMod p)`. Discharge each prime
   by `decide`, or by an order split when the exponent is large
   (`exp = ord_p · t + r`, `(4:ZMod p)^ord = 1`, `(4:ZMod p)^r = k`).
   Concrete: 2838, 27962 (§1.4). Warning: the *cycle* weakening is false
   in general (81370 counterexample, §1.4) — use the iff, not a cycle guess.
2. **Manual CRT** (any factorization, incl. prime powers and odd n):
   prove each component `((mᵢ:ℕ):ℤ) ∣ 2^n − k` — for a prime-power component
   this is `(2:ZMod (p^e))^n = k` by decide/split — then assemble pairwise
   with coprimality, the house pattern in every concrete repo proof:
   `(Nat.isCoprime_iff_coprime.mpr (by decide : Nat.Coprime a b)).mul_dvd h₁ h₂`
   (or `IsCoprime.mul_dvd` on ℤ casts; `Nat.Coprime.mul_dvd_of_dvd_of_dvd`
   in Finset induction, `WeakenedReductions.lean:532`).
   No `Int.modEq_and_modEq_iff_*` CRT lemma is used anywhere in the repo
   (grep: zero hits) — `mul_dvd` assembly *is* the CRT route here.
   Concrete scale proof: 4700063497 = 19·47·5263229 ∈ A 3 (§1.5).
3. **Composite partner** `n = 2·p·M`, `M` composite (even k):
   `composite_spectrum_mem_A` (`Phase11DivisorSpectrum.lean:180`) needs
   `M ∣ 4^p − k`, `M ≡ a [MOD orderOf (4:ZMod p)]` with `(4:ZMod p)^a = k`,
   plus `CompositeSharp p M`. Discharge sharpness via
   `carmichael_divisor_mem_A` (`Phase13FactorizedTarget.lean:69`, Korselt:
   `r−1 ∣ M−1` ∀ prime `r ∣ M`, `M` squarefree) or directly as in
   `mem_A_of_sharpCompHit` (`Phase37Sharp.lean:41`): for each `r^e ∣ M`,
   `orderOf (4:ZMod (r^e)) ∣ p·(M−1)` — prove by exhibiting the explicit
   period power `= 1` by `decide` + `orderOf_dvd_iff_pow_eq_one` (never
   `decide` the orderOf, §2.3).
4. Fully general Finset form (incl. prime powers, any `2^a` anchor):
   `two_pow_mul_prod_prime_pow_mem_A_iff_orderOf` (`WeakenedReductions.lean:573`).
   Heavier plumbing than (2) for concrete numerals; prefer manual CRT.

### 2.5 Settings cheat-sheet (exact lines)

```lean
-- Direct A-decide, n ≤ 10^6 (repo standard, Phase23HTAD):
set_option exponentiation.threshold 1000000 in
set_option maxRecDepth 100000 in
-- Direct A-decide, n ≤ 10^7 (scratch-tested at 1803962, 6611474):
set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
-- Self-log with large Int-pow residue (Phase47Seeds:39 — works, but emits
-- "exponent 5039 exceeds the threshold 256" warning; cleaner to also raise
-- threshold above the exponent):
set_option maxRecDepth 10000 in
```

Rules learned from scratch tests (§3):

- `exponentiation.threshold` must exceed every `Nat`/`Int` pow exponent that
  `decide` must evaluate, else it is not evaluated and the fallback recursion
  dies at `maxRecDepth` (default 512) — observed at exponents 1738, 10669.
- Raising only `maxRecDepth` *can* rescue moderate exponents (5039 at
  maxRecDepth 10000, with warning) because the unaccelerated recursion then
  completes; raising the threshold is faster and cleaner.
- `ZMod` pow goals (`(2:ZMod m)^e = …`) need neither setting at tested
  sizes (e ≤ 10669, m ≤ 1.2×10^6): binary `npow` + kernel `Fin` arithmetic.
- The direct-route ceiling is the kernel numeral-size cap (§2.0), not these
  settings.

---

## 3. Scratch-test log (temp files, `lake env lean`, clean-machine reruns)

Baseline (import `Phase46Euler` + trivial decide): **9.3s**.
Files in `…\Temp\opencode\phase47_scratch\`. "Δ" = elapsed − baseline.

| # | file / statement | settings | result | elapsed (clean) |
|---|---|---|---|---|
| 1 | `TestControl`: 5 ∈ A(-3) direct | none | exit 0 | 9.3s (Δ≈0) |
| 2 | `T10669_direct_A_noset`: 10669 ∈ A 6, `⟨_, by decide⟩` | none | **FAIL**: warning "exponent 10669 exceeds the threshold 256" + error "maximum recursion depth has been reached" | 9.8s |
| 3 | `T10669_direct_A_set`: same | thr 10^6, depth 10^5 | exit 0 | 9.6s (Δ≈0.3s) |
| 4 | `T10669_zmod_noset`: `(2:ZMod 10669)^10669 = 6` | none | exit 0 | 10.1s (Δ≈0.8s) |
| 5 | `T10669_zmod_set`: same | thr 10^6, depth 10^5 | exit 0 | 9.9s |
| 6 | `T10669_split_repo`: exact repo route (`SubclassClassification` 100·106+69 split) | none | exit 0 | 9.3s (first run, Δ≈0) |
| 7 | `T1738_direct_A_noset`: 1738 ∈ A 36 direct | none | **FAIL** (same threshold/recursion errors) | 9.8s |
| 8 | `T1738_direct_A_set`: same | thr 10^6, depth 10^5 | exit 0 | 10.0s (Δ≈0.7s) |
| 9 | `T1738_zmod_noset`: `(2:ZMod 1738)^1738 = 36` | none | exit 0 | 9.6s |
| 10 | `T1738_split_zmod`: 1738 ∈ A 36 via split 100·17+38 | none | exit 0 | 10.3s |
| 11 | `T1738_selflog_replica`: `selfLog_two_mul_mem_A` (p=79,a=11) replica | none | exit 0 | 9.5s |
| 12 | `T21338_direct_A_set`: 21338 ∈ A 36 direct | thr 10^6, depth 10^5 | exit 0 | 9.8s (Δ≈0.5s) |
| 13 | `T62911_direct_A_set`: 62911 ∈ A(-3) direct | thr 10^6, depth 10^5 | exit 0 | 10.8s (Δ≈1.5s) |
| 14 | `T395819_direct_A_set`: 395819 ∈ A(-3) direct | thr 10^6, depth 10^5 | exit 0 | 10.7s (Δ≈1.4s) |
| 15 | `T1803962_direct_A_bigset`: 1803962 ∈ A 12 direct | thr 10^7, depth 10^5 | exit 0 | 10.6s |
| 16 | `T6611474_direct_A_bigset`: 6611474 ∈ A 6 direct | thr 10^7, depth 10^5 | exit 0 | 10.2s |
| 17 | `T174934013_direct_A_bigset`: 174934013 ∈ A 27 direct | thr 10^9, depth 10^6 | **FAIL**: kernel refused `Nat.pow` (numeral-size cap, §2.0); also fails with `LEAN_NAT_MAX_SIZE=1000000000` via `lake env` | 10.1s |
| 18 | `T1803962_selflog_replica_set`: self-log replica of §1.8 | maxRecDepth 10000 | exit 0, with threshold warning (exponent 5039 > 256) | 26.1s under load (not clean; pass/fail is the datum) |
| 19 | `Phase47Seeds.lean` (whole file, read-only check) | as in file | exit 0, one threshold warning | 32.5s under load |
| 20 | `TPrimePow1093sq_zmod` *(scratch-only example, not in repo)*: `(2:ZMod 1194649)^1093 = 2` | none | exit 0 | 8.5s |
| 21 | `TPrimePow1093sq_direct` *(scratch-only)*: 1194649 ∈ A 2 direct | thr 10^7, depth 10^5 | exit 0 | 9.6s |
| 22 | `TOrderOf_small`: `orderOf (2:ZMod 17) = 8 := by decide` | none | **FAIL**: "`decide` failed to reduce … stuck at `(orderOf 2).beq 8`" (`Classical.propDecidable`) | 9.6s |

**Headline answers to the task's test questions.**
10669 (k=6): direct `A`-decide fails bare, **passes with
`exponentiation.threshold 1000000` + `maxRecDepth 100000`** at Δ≈0.3s;
`ZMod` form passes bare; repo split form passes bare at Δ≈0.
1738 (k=36): same pattern — direct-with-settings Δ≈0.7s, ZMod bare pass,
self-log replica pass. 21338 (k=36): direct-with-settings pass (Δ≈0.5s)
even though the repo formalizes it via self-log — for hits at this scale
direct is strictly less code.

---

## 4. Verdict table: shape → route → max feasible n

"Max feasible" = largest `n` with a *proven-in-repo* (R) or *scratch-tested
by S2* (T) kernel verification under default `lake build` settings.
Unbounded rows are bounded in practice by the cost of the individual
`ZMod` decides (producer of the hit already has the residues).

| shape of n | cheapest route | max feasible n (evidence) |
|---|---|---|
| any shape, n ≤ 10^7 | §2.0 direct one-liner, threshold > n | **6,611,474** (T: #16; also 1,803,962 #15, 395,819 #14/R). Ceiling between 6.6×10^6 and 1.75×10^8 (T: #17 fails) — above ~10^7 switch to shape routes |
| n = 2·p·q, k even | `reciprocalTwo_mem_A`; self-log shortcut `selfLog_two_mul_mem_A` when applicable (§2.1) | **10,009,593,662** in repo (R, §1.4); method scales with primes individually (doubling chains), no product ceiling known |
| n = p·q, p≠q odd primes | `trackF_pair_mem_A`; self-log `selfLog_mem_A` (§2.2) | **174,934,013** in repo (R, §1.2); scratch class identical to row above |
| n = p (prime) | `prime_mem_A_iff`: `p ∣ 2−k` | unbounded (R as lemma; any prime) |
| n = p^e, e≥2 | `odd_prime_pow_mem_A_iff`/`prime_sq_mem_A_iff` + `ZMod (p^e)` decide or explicit-period split (§2.3); symbolic family `3^m ∈ A(-1)` | repo: all `3^m` symbolic (R). Concrete numeric: **1,194,649** scratch-only (T: #20-21, not a repo theorem); direct route covers ≤10^7 anyway |
| n = 2^c·(squarefree odd), ≥3 odd primes | `squarefree_anchored_network_mem_A_iff`, per-prime decide/order-split (§2.4.1) | repo examples ≤ 215,326 as network instances (R); method componentwise |
| n odd composite, ≥3 prime factors | manual CRT `mul_dvd` assembly, per-component `ZMod` decides (§2.4.2) | **4,700,063,497** in repo (R, §1.5) |
| n = 2·p·M, M composite | `composite_spectrum_mem_A` + Carmichael (`carmichael_divisor_mem_A`) or sharp (`mem_A_of_sharpCompHit`) discharge (§2.4.3) | repo concrete **215,326** (R); generic lemma unbounded in M's components |
| n = 2^a · ∏ p^e (general) | manual CRT (§2.4.2), or `two_pow_mul_prod_prime_pow_mem_A_iff_orderOf` (heavier) | direct covers ≤10^7 (T); CRT componentwise beyond |

### Pipeline recommendation for Phase-47 hits

1. If `n ≤ 10^7`: formalize by the §2.0 one-liner (threshold = next power of
   10 above `n`). One theorem, ~1s kernel cost, no factorization plumbing —
   regardless of shape. (This would have sufficed for 1738, 21338, 10669.)
2. Else factorize and dispatch: `2pq` → §2.1; `pq` → §2.2; `p^e` → §2.3;
   ≥3 prime factors → §2.4 (network iff if anchored squarefree even, manual
   CRT otherwise; composite `M` → sharp/Carmichael).
3. Residues: `ZMod` decides bare; for `Int` pow decides raise
   `exponentiation.threshold` above the exponent (never rely on
   maxRecDepth-only rescue where avoidable — it works, §1.8, but warns).
4. Never `decide` an `orderOf` equality/dvd directly (§2.3, test #22);
   always supply an explicit power-equality witness.
5. Before sign-off on any new file: add import to `ProofGen.lean`/`Main.lean`
   as needed, run full `lake build` (exit 0, no `sorry` warnings), and
   `#print axioms` each new theorem — only `propext`, `Classical.choice`,
   `Quot.sound` permitted (`AGENTS.md` §§3-4). S2's scratch `example`s are
   anonymous and were not axiom-audited; the §1.8 file likewise awaits the
   integrator's build+axioms pass.

---

*End of S2 deliverable. Scratch files retained at
`C:\Users\davea\AppData\Local\Temp\opencode\phase47_scratch\` (21 files,
listed in §3); no repository Lean files were modified by S2.*
