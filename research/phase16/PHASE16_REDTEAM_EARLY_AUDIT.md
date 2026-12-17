# Phase 16 — Early Red-Team Audit (S4)

**Deliverable.** This file only. No Lean file was edited and `lake build` was
**not** run, per assignment. Lean verdicts are source-inspection verdicts on the
exact statements/proofs named below, corroborated where stated by the repo's
existing `research/phase15/computational/axiom_audit_phase15.txt:567-589`
(standard axioms only; not re-run here). Targeted Python checks were run from
temporary scripts outside the repo and are quoted inline.

**Verdict key.** `CONFIRMED` = statement/prose match and checks pass ·
`SCOPE ERROR` = statement true, prose drops/overstates a hypothesis or regime ·
`UNSUPPORTED` = not established by the cited argument ·
`FALSE` = counterexample to the claim **as read in that row** ·
`CIRCULAR` = assumes its conclusion. Rows labelled "copied/reading" test a
hypothetical port or misreading that the audited file/design does *not* assert;
they are counted separately from actual-file defects below.

## Executive summary

- **51 verdict rows: 39 CONFIRMED, 2 SCOPE ERROR, 3 UNSUPPORTED, 7 FALSE, 0 CIRCULAR.**
- No Lean *theorem statement* in the three Phase 15 files was found false as
  formalized. Of the 7 FALSE rows, 6 are false copied/analogous readings
  (explicitly not asserted by the Lean statements) and 1 — HB-9 — is a stale
  docstring assertion inside `Phase15HDBridge.lean` itself.
- **TOP-1 (Phase 16 port risk) — PB-12/PB-13 [FALSE reading / UNSUPPORTED
  inference]:** in the Dirichlet infinitude proof the auxiliary prime
  (called `q` in Phase 9 and in `PHASE16_BASE2_INFINITUDE_DESIGN.md`) is
  **not** the supply partner `q` of `ReciprocalTwoPrimeSupply`, and the output
  admissible prime `p` has no uniform size relation to it. Concrete base-2
  instance (Python-verified): `k = 2`, auxiliary `Q = 17 ≡ -1 [MOD 18]`,
  `D = 6`, `Nq = (2^17 - 2)/6 = 21845 = 5·17·257`; all of `5, 17, 257` are in
  `admissibleTwoPrimes 2` and divide `2^17 - 2`, yet `5 < 17` with
  `17 ∤ 2^5 - 2 = 30`, `257 > 17`, and `17 = 17`. Renaming the auxiliary prime
  as the `q > p` partner, or deducing `ReciprocalTwoPrimeSupply` from
  admissible infinitude, is therefore unsound. The design's proof skeleton
  (§3, lines 183-188) correctly never asserts such a relation — the fix is an
  explicit warning + renaming the auxiliary prime (e.g. `Qaux`) in Lean.
- **Runner-up (design's own §6, confirmed):** F2, the `p = 2` case of Part 3
  (PB-7), is the tightest inequality: base 2 needs `a + 1 ≤ q` with equality
  allowed, bought only by the `a` component of `Q0`. Weakening `Q0` breaks it.
- **Most serious actual-file defect:** HB-9 — `Phase15HDBridge.lean`'s module
  docstring (lines 22-29) and the docstring of
  `hdPrimeHalf_reciprocalFourPrimeSupply_of_perPrimeBound` (lines 378-380)
  still say `HDPerPrimeBound` is not proved there, contradicted by lines
  194-197, 326-328 and 391-397 of the same file. Mathematics is stronger than
  the prose: only `HDPrimeHalf` remains assumed.

---

## 1. `Phase15OddSupply.lean` — statement by statement

Reference definitions: `admissibleFourPrimes` at
`Phase9PrimePairConstruction.lean:40-41`; `TrackFPairHypothesis` at
`TrackFAnalyticDynamics.lean:177-179`; `solutionSet_eq_A` at
`Statement.lean:61-73`.

| ID | Claim | Verdict | Evidence |
|---|---|---|---|
| OS-1 | Private cast/order helpers (:29-61) and `two_discreteLog_unique` (:64-79) | CONFIRMED | Helpers need no hidden hypotheses: the two `ZMod n` cast lemmas hold for all `n` (including `0,1`); `phase15_two_pow_mod` is unconditional (`orderOf = 0` gives `x % 0 = x`, `pow_orderOf_eq_one` is `a^0 = 1`). Uniqueness: `wlog a₁ ≤ a₂` guards the `ℕ` subtraction `a₂-a₁` (:72-78), cancellation uses `2 ≠ 0` in `ZMod r` from odd primality (:44-48,69). Docstring (:63) matches hypotheses (`r` prime, `≠2`, both logs `< orderOf`). |
| OS-2 | `two_pow_sub_dvd_iff_modEq_discreteLog` (:84-108): `p∣2^q-k ↔ q ≡ a [MOD ord_p(2)]` | CONFIRMED | Docstring (:81-83) and signature agree: `p` prime, `p≠2`, `a < ord_p(2)`, `2^a ≡ k`. Forward reduces `q % ord` + OS-1; reverse reduces both exponents via `phase15_two_pow_mod`. No hidden `¬p∣k` needed (implied by `ha_eq` + `2≠0`). Module summary (:16-17) omits `a<ord`/odd-prime in shorthand only; theorem docstring is complete. |
| OS-3 | `admissibleTwoPrimes` def (:112-114) | CONFIRMED | Exactly `{p prime, 2<p, ¬p∣k, ord_p(k)=ord_p(2)}`, the base-2 analogue of `admissibleFourPrimes`. `2<p`+prime = odd prime. Degenerate fibres (`k=0,1` empty, `k=-1` = `{3}`) are correctly *not* asserted in the docstring; see PB-14. |
| OS-4 | `gcd_two_discreteLog_orderOf` (:118-151) | CONFIRMED | `a=0` case handled separately via `ord_p(k)=1` (:124-130); `a>0` via `orderOf_pow'` (:131-134) — signature correctly does **not** require `a<ord` (gcd is invariant). Prime/`≠2` hypotheses are explicit in the signature though the one-line docstring (:116-117) states only the arithmetic premises; shorthand, not a scope change. |
| OS-5 | `mem_admissibleTwoPrimes_of_pair` (:159-185): **smaller** prime `p<q`, `p∣2^q-k` ⟹ `p ∈ admissibleTwoPrimes k` | CONFIRMED | The load-bearing orientation is correct: `ord_p(2) ∣ p-1 < q` (:172-173, `p-1` guarded by `2<p`) and `q` prime ⟹ `¬q∣ord_p(2)` ⟹ `gcd=1` (:174-182), then `ord_p(k)=ord_p(2)/gcd` (:183-184). `¬p∣k` derived from `2^q≠0` (:167-171). Docstring (:153-155) correctly notes the companion divisibility is not needed. |
| OS-6 | Larger-prime analogue: from a reciprocal pair `(p,q)`, `p<q`, conclude `q ∈ admissibleTwoPrimes k` | FALSE | Counterexample (Python): `k=-13`, pair `(3,7)`: `7∣2^3+13=21`, `3∣2^7+13=141`, yet `ord_7(-13)=ord_7(1)=1 ≠ 3=ord_7(2)`, so `7∉admissibleTwoPrimes(-13)` while `3∈` it. Census: 127 base-2 reciprocal pairs with primes `<200` (`-30≤k≤60`): smaller admissible 127/127, larger 98/127. The proof of OS-5 breaks for `q` because `ord_q(2)∣q-1` can share the factor `p`. Not asserted in the file; this is the canonical port trap. |
| OS-7 | `ReciprocalTwoPrimeSupply` def (:190-194) | CONFIRMED | Tuple is `B<p<q`, both prime, `2<p` (hence `2<q`), `a<ord_p(2)`, `2^a≡k (mod p)`, `q∣2^p-k`, `q≡a [MOD ord_p(2)]` — congruence at the **smaller** prime's order with the **larger** prime as exponent, matching OS-5/OS-2. Docstring (:187-189) matches. It does not assert `¬p∣k`/order-equality/gcd (all derivable, none needed). |
| OS-8 | `reciprocalTwoPrimeSupply_implies_trackF` (:197-205) | CONFIRMED | `p∣2^q-k` derived by OS-2 `.mpr` from the congruence (correct modulus: `ord` at smaller `p`); `q∣2^p-k` retained verbatim; `p≠q` from `p<q` (`hpq_lt.ne`, :205). Unconditional in `k`. |
| OS-9 | `reciprocalTwoPrimeSupply_iff_trackF` (:209-281) under `hk2 : ∀i, k≠2^i` | CONFIRMED | Reverse direction is the delicate one and is correct: applies TrackF at enlarged `B1 = max B (2^B+|k|+4)` (:215); `q>B` by contradiction via `p ≤ |2^q-k| ≤ 2^B+|k|` (:217-233, uses `2^q-k≠0` from `hk2`); `2<q` by the separate `q=2` case (:237-262, bound `4+|k|`, again `hk2`); both swap cases put the smaller prime first with `a := larger % ord_smaller(2)` (:263-281). No truncated-subtraction hazard: bounds are `ℤ`/`natAbs` triangle inequalities. |
| OS-10 | Same iff **without** `hk2` | UNSUPPORTED | The proof step `2^q-k≠0` is false without `hk2`: for `k=4`, `q=2`, every odd prime `p` satisfies `p∣2^2-4=0` and `2∣2^p-4`, so `TrackFPairHypothesis 4` holds via the degenerate zero pair while supplying no `B<p`/ordering bound. This does not disprove the unconditional equivalence as a proposition (other pairs may exist for powers of two); it shows *this argument* cannot prove it. Quote only the conditional form. |
| OS-11 | Docstring clause "in particular every `k ∈ K_remaining`" (:207-208) | SCOPE ERROR | `K_remaining` has no Lean definition in `ProofGen/` (grep: only comments); its informal characterisation (`k≠0,1,-1`, `k≠±2^i`, e.g. `Phase10StructuralAndObstructions.lean:256-257`) does imply `hk2`, but the clause is prose, not a formal predicate. Downstream citations should quote the explicit hypotheses `hk0,hk1,hkm1,hk2p,hk2n`, not `K_remaining`. |
| OS-12 | `reciprocalTwoPrimeSupply_implies_infinite` (:284-286); `_implies_solutionSet_infinite` (:289-292) with `hk1 : k≠1` | CONFIRMED | First is unconditional via OS-8 + `trackF_infinite_of_pairHypothesis`. Second correctly carries `hk1`: `solutionSet_eq_A` (`Statement.lean:61`) needs `k≠1` because at `k=1`, `0∈solutionSet 1` (mod-0 equality) and `solutionSet 1 = {0,1}` is finite (`mem_A_one_iff`). Hypothesis is explicit, matching the docstring. |

## 2. `Phase15NestedTower.lean`

| ID | Claim | Verdict | Evidence |
|---|---|---|---|
| NT-1 | `nested_order_adjoin_mem_A` (:34-67): `n∈A k`, `1≤n`, `r` prime, `¬r∣2n`, `ord_{oddPart n}(2)∣ord_r(2)`, `r∣2^n-k` ⟹ `nr∈A k` | CONFIRMED | Direction verified: nesting `ord_odd∣ord_r` composed with `ord_r∣r-1` (:57-61) gives `ord_odd∣r-1`, hence `2^{n(r-1)}≡1 (mod oddPart n)` and `(2^n)^r≡2^n≡k` (:62-67) — discharges exactly the third `preseed_adjoin_prime_iff` component (`Phase10StructuralAndObstructions.lean:65-70`). `hn1` is redundant given `A`'s `0<n` (`Statement.lean:34-35`) but harmless/explicit. `r≠2` derived from `¬r∣2n` (:39-42). Exponent split `nr = n + n(r-1)` (:64-66) is `ℕ`-subtraction-safe only because `r` prime (`r≥2`); Python: identity fails at truncated `r=0`, holds for all `r≥1`. `oddPart n = 1` (trivial `ZMod 1`) case works, not excluded. |
| NT-2 | `nested_two_pow_order_adjoin_mem_A` (:72-80) | CONFIRMED | Pure specialisation: `ord_odd∣2^t∣2^T=ord_r` via `pow_dvd_pow 2 htT` (:78-80); exponent direction `t≤T` correct as stated in docstring (:69-71). No Fermat hypothesis is smuggled in — `hrord` is an assumption. |
| NT-3 | `orderOf_two_eq_two_pow_succ_of_dvd_fermat` (:85-115): `r∣2^(2^s)+1` ⟹ `ord_r(2)=2^(s+1)` | CONFIRMED | `2^(2^s)≡-1` (:89-93); `-1≠1` uses `r≠2` correctly (:94-101); `ord∣2^(s+1)` and `¬ord∣2^s` force the exact power via `Nat.dvd_prime_pow` (:102-115). Docstring "odd prime" = prime+`≠2` as stated. Edge `s=0`: `r=3`, `ord=2` ✓. |
| NT-4 | Reading NT-2/NT-3 as "a Fermat prime divisor can be adjoined" (dropping `hrdvd`) | FALSE | Counterexample: `n=1∈A 0`, `r=3` (Fermat `s=0`, `ord_3(2)=2`), nesting `1∣2` and `3∤2·1` hold, but `3∤2^1-0=2` and `3∉A 0` since `2^3=8≢0 (mod 3)`. Fermat supplies only the order shape `2^T`; the divisibility `r∣2^n-k` is an independent hypothesis in both NT-1 and NT-2. Not asserted by the file; quoted here because the module title ("Fermat specialization", :18-20) invites the misreading. |

## 3. `Phase15HDBridge.lean`

| ID | Claim | Verdict | Evidence |
|---|---|---|---|
| HB-1 | Core definitions (:38-106): `admFourBool/admLeFour`, `ordFour`, `discLogFour`, `bigPrimeDivsFour`, `omegaFour/hitPrimeDivsFour/nuFour`, character/main/error sums, `HDPerPrimeBound`, `HDPrimeHalf` | CONFIRMED | All total with junk values flagged in docstrings (`discLogFour = 0` outside existence, :50-54; `totient 0 = 0` cases never enter `admLeFour` sums). `bigPrimeDivsFour` (:57-58) is exactly "prime divisors `>p` of `4^p-k` not dividing `ordFour p`" (reduced ω — see DH-5/DH-6). `HDPrimeHalf` (:104-106) is verbatim `Tendsto main atTop atTop ∧` eventual `err ≤ ½·main`; if `admissibleFourPrimes k` were finite, clause (i) is false (main eventually constant), so the conditional bridge is vacuous there — docstring (:102-103) says "assumed, not proved". |
| HB-2 | `mem_admLeFour_iff` (:108-110), `admLeFour_mono` (:112-116), `discLogFour_spec` (:118-128), `ordFour_pos_of_mem_admFour` (:130-141), `discLogFour_coprime` (:143-147) | CONFIRMED | Membership/unfolding exact. `discLogFour_spec` uses `exists_discreteLog_four_of_orderOf_dvd` with `ord_k∣ord_4` from equality, then `dif_pos`+`choose_spec` — no uniqueness needed. Order positivity: `ord∣p-1` + `0<p-1` (`Nat.sub_pos_of_lt hpPrime.one_lt`, :140-141; `p-1` guarded by primality). Coprimality — the unit input orthogonality needs — via equality of orders. |
| HB-3 | `mem_bigPrimeDivsFour_iff` (:149-159) **with** `hN : 4^p-k≠0` | CONFIRMED | `hN` is load-bearing and present: at `4^p-k=0`, LHS is `∅` (`primeFactors 0`) while RHS `q∣0` holds for every prime `q>p` — without `hN` the iff is false. Downstream `exists_prime_of_zero_lt_nuFour` (:183-189) destructures `mem_primeFactors` directly and obtains `N≠0` from membership, so no gap propagates. |
| HB-4 | `isUnit_cast_of_mem_bigPrimeDivsFour` (:162-167), `charSumFour_one` (:170-176) | CONFIRMED | Unit from `q` prime + `¬q∣ord` via `coprime_iff_not_dvd` + `ZMod.isUnit_iff_coprime`; principal sum then `∑1 = card`. Note the Lean `charSumFour_one` needs **no** admissibility hypothesis (stronger than the design's §2.5 version) precisely because the reduced filter guarantees units — see DH-6 for why this matters unconditionally. |
| HB-5 | `exists_prime_of_zero_lt_nuFour` (:179-189) | CONFIRMED | `card_pos` on the hit finset yields `q` prime, `p<q`, `q∣4^p-k`, `q≡discLogFour [MOD ordFour]` — correct supply orientation (divisor `q` of `4^p-k`, congruence at `p`). (`hp` is actually unused in the proof body — the statement is stronger than needed; harmless.) |
| HB-6 | `mainTermFour_sub_errFour_le` (:194-324) and `hdPerPrimeBound_all` (:327-328) | CONFIRMED | Orthogonality argument audited line-by-line: `a_p` unit from HB-2 coprimality (:200-203, essential — without the order-equality hypothesis the inverse `(a:ZMod d)⁻¹` is junk and the identity fails); `NeZero d` from positivity (:199); per-`q` `sum_char_inv_mul_char_eq` (:207-213); sum swap (:238-251); principal split via `add_sum_erase` + `MulChar.one_apply` (:252-259); triangle inequality with `‖χ‖≤1` (:276-295); cast back via `Complex.norm_real` + `abs_le` (:322-324). Hence `HDPerPrimeBound k` holds for **every** `k`, contradicting the stale prose HB-9. Existing axiom audit (:583-584) lists only standard axioms. |
| HB-7 | `mainFour_sub_errSumFour_le_nuSumFour` (:331-337), `nuSumFour_eq_of_forall_zero_gt` (:340-352), `hdPrimeHalf_unbounded` (:355-376) | CONFIRMED | Summation is `Finset.sum_le_sum` over `admLeFour` (admissibility recovered via HB-2 lemma 1). Constancy: terms above `B₀` vanish, `sum_subset` + monotonicity. Unboundedness uses **both** HD clauses exactly once each: `err≤½main` (ii) at :372 and `main>2·NuSum(B)` from `Tendsto` (i) at :365-371, closed by `linarith` — neither clause is removable in this proof shape (cf. DH-1). |
| HB-8 | `hdPrimeHalf_reciprocalFourPrimeSupply_of_perPrimeBound` (:381-389), `hdPrimeHalf_reciprocalFourPrimeSupply` (:395-397), `hdPrimeHalf_solutionSet_infinite` (:401-404) | CONFIRMED | Tuple assembly checked field-by-field against `ReciprocalFourPrimeSupply` (`Phase9PrimePairConstruction.lean:468-472`): `B<p∧p<q∧` primes `∧2<p∧a<ord∧4^a≡k∧q∣4^p-k∧q≡a`. Final form correctly discharges the per-prime bound via HB-6. `solutionSet` version correctly carries downstream `Even k`, `k≠0` (:401-403). |
| HB-9 | Module docstring (:22-29) "assuming `HDPerPrimeBound` (isolated as a hypothesis)… **does not prove `HDPrimeHalf` or `HDPerPrimeBound` for any `k`**"; theorem docstring (:378-380) "per-prime bound… hypotheses, not theorems proved here" | FALSE | Directly contradicted by the same file: `mainTermFour_sub_errFour_le` (:194) proves the bound under admissibility, `hdPerPrimeBound_all` (:327) proves it for all `k`, and the final-form docstring (:391-394) itself says "`HDPrimeHalf` itself remains an open analytic hypothesis". The module header is a leftover from the design stage (design §7 made it a hypothesis; implementation discharged it). Fix: header should read "does not prove `HDPrimeHalf` for any `k`; `HDPerPrimeBound` is proved (HB-6)". No theorem statement is affected. |
| HB-10 | Nonnegativity (:407-424); `eventually_errSumFour_le_half_of_isLittleO` (:428-436) | CONFIRMED | `positivity` handles junk `totient 0` (`0⁻¹=0`, `x/0=0` in `ℝ`). Little-o lemma proves **only clause (ii)** (`IsLittleO.bound` at `c=1/2`, norms via nonnegativity) — docstring (:426-427) correctly claims only the half bound, not divergence. Do not quote it as `HDPrimeHalf`. |

## 4. Phase 16 planned port (`PHASE16_BASE2_INFINITUDE_DESIGN.md` audited directly)

The design targets (`admissibleTwoPrimes_infinite{_iff}`), `k∉{0,1,-1}`,
porting `Phase9PrimePairConstruction.lean:45-461`. It correctly flags six
non-mechanical steps F1-F6. Audit of each:

| ID | Claim | Verdict | Evidence |
|---|---|---|---|
| PB-1 | Target statements (design :17-25): `(admissibleTwoPrimes k).Infinite ↔ k≠0∧k≠1∧k≠-1` | CONFIRMED | Mathematically correct (forward: PB-2..PB-11; converse: PB-14). Verdict is on the design; any concurrently drafted Lean implementation was outside this audit's assignment scope and was not built here. |
| PB-2 | Helpers `two_pow_sub_dvd_of_congr_neg_one` / `two_pow_sub_not_dvd_succ` (design §1.1-1.2, :44-91); choices `c=1-2k` and Dirichlet residue `-1` | CONFIRMED | Identity is exact: `2(2^q-k) = (2^{q+1}-1)+(1-2k)` (design :66-68; Python-verified). Euler step needs exponent `r^e(r-1)∣q+1`, which is exactly what `q≡-1 [MOD M]` buys via `M∣q+1` (design :155-158) — residue `+1` would give `q-1` and fails (Python: helper with `∣q-1` violated e.g. `(k,r,e,q)=(-27,5,1,41)`, residue `4≠0 mod 5`; with `∣q+1`, 9607 condition-satisfying cases, 0 violations). Cancellation is by the unit `2` (strictly easier than base-4's `4=2²` packaging, design :69-74). Dirichlet `-1` is coprime to any `M` (`IsCoprime (-1) M`), so the choice is legitimate and forced. |
| PB-3 | F5: new lemma `not_dvd_k_of_dvd_two_pow_sub` needed (design §1.3, :93-116); Phase 15's private helper not importable | CONFIRMED | Base-4 lemma (`Phase9ReciprocalOrders.lean:194`) has base `4` in its statement and cannot apply to `2^q-k`. `phase15_two_ne_zero_zmod` is `private` to `Phase15OddSupply.lean:44-48` — cross-module use correctly flagged as unavailable; inline reproof or same-file lemma required. |
| PB-4 | F1 fix (design :134-146): replace `hc_ge7` by `hc_ge3 : 3≤c.natAbs` for `c=1-2k` | CONFIRMED | True: `k≥2⇒|c|=2k-1≥3`; `k≤-2⇒|c|=1-2k≥5`. In Phase 9, `hc_ge7` (:119) is used only through `omega` context (notably `hB1_ge3` :124); `hc_ge3` preserves that inference (`B1=max B (max|c| 2)≥3`). Design §2 remark (:147-153) that only oddness of `c` is used downstream is correct (`hr2`, `Coprime (2^a) c.natAbs`). |
| PB-5 | Copied claim `7 ≤ (1-2k).natAbs` | FALSE | `k=2⇒c=-3`, `|c|=3<7`; `k=-2⇒|c|=5`. Python over all `k∉{0,±1}`: minimum `|1-2k|` is `3` (attained at `k=2`). The design itself flags this (F1); a copied `have` simply fails to compile. |
| PB-6 | Modified `Q0` (design :160-177): `max (D+|k|) (max |2-k-(2^a)|c|| (max a B1))` | CONFIRMED | Each component is load-bearing and correctly adapted: `D+|k|` for `Nq>1`; `|2-k-D|` (Fermat `2^q≡2`, not `4^q≡4`) for the Part 4 bound; `a` for `hq_gt_a` (PB-7); `B1` for `q>B1`. Cast shape `(2^a:ℤ)·(c.natAbs:ℤ)` warning (:170-172) is well-founded — `dsimp[Q0]`/`omega` matching in Part 4 is syntactic. `E=2-k-D` is a `ℤ` expression inside `natAbs`; no truncated subtraction. |
| PB-7 | F2 fix (design :190-203, :255-281): `a≤q` (Part 1) and `a+1≤q` (Part 3, `p=2`) from `a<q`, equality allowed | CONFIRMED | `Nat.pow_dvd_pow` is non-strict, so `a+1=q` is fine (`2^q∣2^q`). This is the tightest step (design §6): base 4 had `a+1≤2q` slack. `Q0`'s `a` component must not be weakened to `a≤q` in `Q0` terms — the strict `a<q` from `q>Q0≥a` is what is used. |
| PB-8 | Copied implication "`a≤2q` ⟹ `2^a∣2^q`" for base 2 | FALSE | Counterexample `a=5, q=3`: `5≤6` but `32∤8`. Any retained `2*q` exponent in `Nat.pow_dvd_pow 2 _` targeting `(2:ℤ)^q` is simply false. Design correctly deletes all `4^q=2^(2q)` rewrites (F2). |
| PB-9 | F3 size step (design :224-244): `D+|k| < q < 2^q` then cast, deleting `q<2^q≤4^q` | CONFIRMED | `Nat.lt_pow_self : q<2^q` (`1<2`) + `hq_gt_D : D+|k|<q` from `Q0` first component gives `Nq>1` directly; `exact_mod_cast` handles the `ℕ→ℤ` cast of `D+|k|<2^q`. Correct and simpler than base 4. |
| PB-10 | F4 Part 4 nonzero (design :283-321): `2-k-D≠0` via `k≥2: ≤3-3k≤-3`, `k≤-2: ≤1+k≤-1` | CONFIRMED | Bounds verified: `D≥|c|` and case values `|c|=2k-1` resp. `1-2k` give exactly the table at design :305-308. Sharpness is real: at excluded `k=-1`, `E=2+1-3=0`; at `k=1`, `E=0` (Python: `E=0` for `k∈[-100,100]` exactly at `±1`; proof above extends to all `k`). Both `hk1,hkm1` are therefore load-bearing for the `omega` calls — design :315-317 correct. |
| PB-11 | Part 5 orientation (design :326-361): output `p∣2^q-k` (`q`=auxiliary Dirichlet prime), `p≢1 [MOD q]` ⟹ `¬q∣p-1` ⟹ `¬q∣ord_p(2)` ⟹ `gcd(ord_p(2),q)=1` | CONFIRMED | This is the *opposite* mechanism from OS-5 and is correctly not confused with it: here `p` may exceed `q`, so `ord_p(2)∣p-1<q` is unavailable/false; instead `p≢1 (mod q)` (from `Nq≢1`, Part 4b) gives the coprimality via `ord_p(2)∣p-1`. `orderOf_pow'` with `hq_prime.ne_zero` (auxiliary prime `≠0`) then yields `ord_p(k)=ord_p(2)`. `p-1` Nat subtraction guarded by `1≤p` (design :333-334). No `p≠q`, `p<q`, or `p>q` is assumed anywhere — correctly, see PB-12. |
| PB-12 | Reading the auxiliary Dirichlet prime as the supply partner (`p<q`, `q∣2^p-k`) | FALSE | See TOP-1. `k=2`, `Qaux=17`: divisors of `Nq` include `p=5<17` with `17∤2^5-2`, `p=257>17`, `p=17`. The auxiliary prime satisfies `p∣2^{Qaux}-k` for the *output* `p`; the supply partner must satisfy the reversed `q∣2^p-k` with `q>p` (`Phase15OddSupply.lean:190-194`). The two `q`s are different objects sharing a letter across files. The design skeleton (:183-188) never asserts the relation — but it also never warns against it; add the warning/rename. (Snapshot note: the concurrently drafted `Phase16OddInfinitude.lean:132` still uses bare `q` for this auxiliary prime.) |
| PB-13 | Inference `admissibleTwoPrimes_infinite ⟹ ReciprocalTwoPrimeSupply/TrackF` | UNSUPPORTED | Infinitude gives, for each `B`, some admissible `p>B` and some auxiliary `Q` with `p∣2^Q-k` (PB-11) — a one-sided divisibility with the *wrong* exponent ownership for supply. Concrete obstruction: `p=5∈admissibleTwoPrimes 2` has `2^5-2=30` with no prime divisor `>5`, hence no supply partner at all for this `p`. (Supply for `k=2` via other `p` is a separate question; the *inference* is what is unsupported.) Same warning as Phase 9: admissible infinitude ≠ reciprocal supply. |
| PB-14 | Converse (design §4, :365-484): `admissibleTwoPrimes 0=∅`, `admissibleTwoPrimes 1=∅`, `admissibleTwoPrimes (-1)={3}` | CONFIRMED | Proofs sketched are correct: `k=1`: `ord_p(2)=1⇒2≡1⇒p∣1`, contradiction (not `p∣3`); `k=-1`: `ord_p(-1)=2` (all steps base-independent) `⇒ord_p(2)=2⇒p∣3⇒p=3`, and `3` is admissible (`ord_3(-1)=ord_3(2)=2`). Python primes `<5000`: counts `0, 0, [3]` respectively. Cast-normal-form risks (`(2:ZMod p)-1=1`, `2^2-1=3`) are honestly flagged in the design (:398, :447) with `simpa` fallbacks. |
| PB-15 | Copied base-4 converse sets (`k=1:{3}`, `k=-1:{5}`, `Phase9PrimePairConstruction.lean:383-461`) | FALSE | Base 2: `ord_3(2)=2≠1=ord_3(1)`, so `3∉admissibleTwoPrimes 1` (the set is empty); `ord_5(2)=4≠2=ord_5(-1)`, so `5∉admissibleTwoPrimes(-1)` (and `3` is missed). Intuition in design :453-456 is right: base-4 exceptional prime `5` because `4≡-1 (mod 5)`; base-2's is `3` because `2≡-1 (mod 3)`. Design F6 flags this correctly. |
| PB-16 | Literal cast snippets in design Part 1 (:194-196) and Part 3 (:268-269): `Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 _)` targeted at `((2^a:ℕ):ℤ)∣(2:ℤ)^q` | UNSUPPORTED | As written in the design this step is not established: `.mpr` produces divisibility into `↑(2^q)`, while the stated goal has `(2:ℤ)^q`, and Phase 9 used an explicit cast rewrite (`(4:ℤ)^q = ((2^(2q):ℕ):ℤ)`, :153-157, :246-249) at the analogous steps. The design's "delete the cast block" (:203, :276) should be replaced by an explicit `exact_mod_cast`/`push_cast` normalisation (or a note that elaboration was checked) — routine either way, but the design text alone does not establish the snippet. (Similarly §4.3 membership outline :465-472 should spell out `ord∣2 ∧ ord≠1 ∧ 0<ord ⟹ ord=2` rather than gesturing at `dvd_antisymm`.) Mathematical content unaffected. |
| PB-17 | Nat-subtraction guards across the port | CONFIRMED | `r-1` occurs only for odd primes `r≥3` (Euler totient `φ(r^{e+1})=r^e(r-1)`); `p-1` only for the output prime `p>B1≥3`; `a+1≤q` involves no subtraction; the `Q0` margin is `ℤ`-inside-`natAbs`. The one genuine truncation trap is conceptual: at `k=0`, `a=k.natAbs.factorization 2 = 0` by convention, so Part 3's `2^(a+1)∤k` contradiction evaporates — correctly excluded by `hk0` in the forward theorem (and `admissibleTwoPrimes 0=∅` in the converse). |

## 5. S3's HD′ corrections (`PHASE15_HD_BRIDGE_DESIGN.md` §3.4, §8) vs Phase 12

Phase 12 reference: HD′ at `PHASE12_ANALYTIC_CONDITIONAL.md:110-125`
(`Err=o(Main) ∧ Σ1/φ(d_p)=∞`), Estimate E sign at :180-189.

| ID | Claim | Verdict | Evidence |
|---|---|---|---|
| DH-1 | §3.4 (:398-407): Phase 12's HD′ as literally stated is **insufficient** without a `Main→∞`/`ω` input; abstract countermodel `ω≡0, T≡0, Err≡0, ν≡0, Main≡0` with `Σ1/φ=∞` | CONFIRMED | Countermodel is valid at the level claimed: take an infinite index set of primes with `d_p=1` (`φ=1`, so `Σ1/φ` diverges termwise), empty divisor sets (`ω=0`), hence all character sums `0`, `Err≡0`, `ν≡0` by orthogonality. In Lean terms `IsLittleO atTop 0 0` holds (`‖0‖≤c·‖0‖`), so both Phase 12 clauses hold while unbounded hits fail. Design explicitly scopes this as a *sequence-level* countermodel, "not claimed realizable by an actual `k`" (:403-404) — that qualifier is correct and necessary: it proves the *clauses* do not logically yield the conclusion; it does not exhibit an arithmetic `k` with `ω(p)=0` for all large `p` (which remains open, DH-2). Phase 12's own proof (:122) bridges the gap only by asserting `ω(p)≥1`. |
| DH-2 | §8.1 (:676-680) + §3.4 (:392-396): "`ω(p)≥1` (trivial)" in Phase 12 is false-as-stated/open; `ω(p)=0` (all prime divisors of `4^p-k` are `≤p`) is excluded by no known theorem in these artifacts | CONFIRMED | Phase 12:122 indeed writes "Since `ω(p)≥1`" with no proof; the reduced `ω` is a count of *large* (`>p`) prime divisors, and `|4^p-k|` having only small prime factors is a smoothness assertion no audited lemma excludes. Phase 11 §2.3 flagged the caveat (design :396). The Lean bridge (HB-7) correctly assumes neither `ω≥1` nor `Σ1/φ=∞` separately. |
| DH-3 | §3.4 (:409-415): `ω(p)≥1` eventually + `Σ1/φ(d_p)=∞` ⟹ `Main→∞`; and `Σ_{P_k}1/p=∞` ⟹ `Σ1/φ=∞` | CONFIRMED | If `ω(p)≥1` for all large admissible `p`, then `mainTermFour ≥ 1/φ(d_p)` eventually, so divergence of the `1/φ` partial sums (finite head irrelevant) gives `Main→∞`. Comparison: `0<φ(d_p)≤d_p≤(p-1)/2<p` for admissible `p` (base 4; `d_p∣(p-1)/2`), so `1/φ(d_p)≥1/p`. Both inputs remain open (design status table :546) — correctly labelled sufficient-but-unproved routes, not assumed. |
| DH-4 | §8.2 (:681-686): Phase 12 Estimate E sign is wrong as written (`signed ≤ -δ·Main` gives an *upper* bound on `Σν`) | CONFIRMED | With `ν = main + signed` (orthogonality, HB-6), `signed ≤ -δ·Main` yields `Σν ≤ (1-δ)Main`, the opposite of the claimed `Σν≥δ·Main`. Python demo: `Main=10, signed=-9, δ=0.5`: signed condition holds, `ν=1 < 5=δ·Main`. Correct sufficient forms are absolute `Err≤(1-δ)Main` (used in HD′½) or signed `Re(signed err)≥-(1-δ)Main`. |
| DH-5 | Reduced `ω` (excluding `q∣d_p`) is the right main-term count (§2.3 :218-224, §8.3) | CONFIRMED | The principal character sum is exactly the reduced count: for `(q,d_p)>1`, every Dirichlet character mod `d_p` vanishes at `q`, including the principal one (`MulChar.one_apply` needs a unit; non-units map to `0`). Hence `T_p(1)=ω_reduced` (Lean HB-4), and the orthogonality identity `ν = ω_reduced/φ(d_p) + error` (HB-6) is exact only with the reduced count as the *definition* of the summand support. |
| DH-6 | §8.3 rationale (:687-690): raw count "is off by the `q∣d_p` prime divisors… they break the exact identity" | SCOPE ERROR | Overstated **on the admissible domain where the sums run**: for admissible `p>2`, `d_p∣p-1` gives `0<d_p≤p-1<p<q` for any `q` in the raw count, so prime `q∤d_p` automatically — raw and reduced counts are *extensionally equal* on `admLeFour` (Python: all 449 base-4 admissible samples with `p<200` have `d_p<p`, as the proof shows). The reduced definition is still the right formal choice (DH-5) and is *needed* for the unconditional junk-`p` lemma `charSumFour_one` (HB-4: at `d=0` every `q∣d`, reduced set is empty, raw need not be). Fix the rationale to cite the formal/unconditional scope, not an admissible-domain discrepancy. Similarly §3.4's "`p`-smooth up to the `q∤d_p` restriction" (:394-395) — the restriction is automatic for `q>p` admissible, harmless but redundant. |
| DH-7 | §8.4 (:691-692): base-2 admissibility needs exact order equality, not merely `k∈⟨2⟩ (mod p)` | CONFIRMED | Orthogonality needs `gcd(a_p,d_p)=1`, which follows from `ord_p(k)=ord_p(2)` (OS-4) and fails under mere subgroup membership: e.g. `p=5, k=4`: `4∈⟨2⟩ (mod 5)`, log `a=2`, but `gcd(2, ord_5(2)=4)=2≠1` and `ord_5(4)=2≠4`. The `admissibleTwoPrimes` definition (OS-3) has the equality; design §1.3 warning is correct. |
| DH-8 | §8.5 (:693-695): Phase 11/12's `χ₀` is `(1 : DirichletCharacter ℂ d)` in Mathlib, not `DirichletCharacter.χ₀` | CONFIRMED | Lean implementation splits at `(1 : DirichletCharacter ℂ (ordFour p))` (`Phase15HDBridge.lean:82,173,256`), which is the principal character of the `MulChar` group; `DirichletCharacter.χ₀` is the primitive-inducer notion. Design warning matches the code. |

## 6. Required fixes (priority order)

1. **PB-12/PB-13 (TOP-1):** In the Phase 16 Lean module, name the Dirichlet
   prime `Qaux` (never bare `q`), and add a docstring warning: the auxiliary
   prime is not the `ReciprocalTwoPrimeSupply` partner; no relation between
   output `p` and `Qaux` holds (counterexhibited at `k=2, Qaux=17`). Do not
   state or imply `admissibleTwoPrimes_infinite ⟹ ReciprocalTwoPrimeSupply`.
2. **PB-7 (F2):** Keep the `a` component of `Q0` exactly; do not "simplify"
   `a<q` to `a≤q` at the `Q0` level, and retain non-strict `Nat.pow_dvd_pow`
   for the equality case `a+1=q` in Part 3.
3. **HB-9:** Correct the `Phase15HDBridge.lean` module docstring (lines 22-29)
   and theorem docstring (378-380): `HDPerPrimeBound` *is* proved there
   (`hdPerPrimeBound_all`); only `HDPrimeHalf` (both clauses) is assumed.
4. **DH-6:** Qualify §8.3 of the design: reduced = raw on admissible primes
   (`d_p<p<q`); reduced is required for the exact identity as a *formal,
   all-`p`* definition and for `charSumFour_one` without hypotheses.
5. **PB-16:** In the design's Part 1/Part 3 snippets, restore explicit cast
   normalisation (`exact_mod_cast` or `(2:ℤ)^q = ((2^q:ℕ):ℤ)` rewrite)
   instead of deleting Phase 9's cast block.
6. **OS-11:** Wherever K_remaining is invoked for `hk2`, list the explicit
   integer hypotheses; there is no Lean `K_remaining` predicate to cite.

**Circularity sweep.** No `CIRCULAR` row was found in any formal statement:
the OddSupply equivalence is a proved dictionary (OS-9), the nested tower is
a conditional criterion with explicit arithmetic inputs (NT-1), and
`HDPrimeHalf` is defined from `Main/Err` sums that do not mention `ν`
(HB-1) — strong and open, but not the conclusion restated. (The design's
`HD'_perB` §3.3 is near-tautological by its own admission and is not
recommended as a hypothesis; it is not used in Lean.)

*Referee note: per assignment, `lake build` was not run and no Lean was
edited. Phase 15 kernel status rests on source inspection plus the repo's
existing axiom-audit artifact; Phase 16 verdicts audit the design document
against the Phase 9 source. Any concurrently drafted base-2 Lean code was
outside this assignment's scope and was neither audited theorem-by-theorem
nor built by this referee.*
