# Phase 30 — Boundary Map of Refuted / Insufficient Routes (Phases 11–29)

**Survey draft (S1, Boundary-Map Surveyor).** This document is the durable
consolidation recommended by Phases 26–29: every shortcut around the three
analytic inputs of Erdős Problem 479 that was formalized, refuted, shown
insufficient, or shown blocked in Phases 11–29, collected in one place with
its exact obstruction and its exact Lean citation (where one exists).

Erdős Problem 479 remains **OPEN**. Nothing in this map proves
`(solutionSet k).Infinite` for any `k ∈ K_remaining`. Every route below that
looks like a "complete conditional chain" in Lean is exactly that:
conditional on named open hypotheses (§17 lists the survivors positively).

No Lean file was edited for this deliverable. Every theorem name below was
verified by grepping `ProofGen/Erdos479/*.lean` (all names live in namespace
`ProofGen.Erdos479`; file names are given so the lead can re-grep). Research
evidence is cited to `research/phaseXX/*.md` reports. This survey makes no
`lake build` claim of its own: kernel-checked status of each cited theorem
is the status recorded in that phase's verification report.

## 0. How to read this map, notation, and status labels

### 0.1 Notation (base 4 unless stated; base-2 twins are parallel)

- `P_k` (`admissibleFourPrimes k`, `Phase9PrimePairConstruction.lean`):
  odd primes `p ∤ k` with `ord_p(k) = ord_p(4)`.
- `d_p = ordFour p`, `φ_p = φ(d_p)`, `a_p = discLogFour k p` (so
  `4^{a_p} ≡ k (mod p)`, `gcd(a_p, d_p) = 1`).
- `ℬ_p = bigPrimeDivsFour k p`: prime divisors `q > p`, `q ∤ d_p`, of
  `4^p − k`; `ω_p = #ℬ_p` (`omegaFour`), `ν_p = #ℬ_p`-hits with
  `q ≡ a_p (mod d_p)` (`nuFour`), `main_p = ω_p/φ_p` (`mainTermFour`),
  `D_p = ν_p − main_p`, `Main(X) = Σ_{p≤X} main_p` (`mainFour`).
- `err_p = φ_p^{−1} Σ_{χ≠1} ‖T_χ‖`, `T_χ = Σ_q χ(q)` (`errFour`),
  `Err(X) = Σ err_p` (`errSumFour`).
- Base 2: `ordTwo`, `omegaTwo`, `nuTwo`, `mainTermTwo`, `errTwo`,
  `admissibleTwoPrimes` (`Phase16HDBridgeTwo.lean`, `Phase15OddSupply.lean`).

### 0.2 Status labels used in every route table

| Label | Meaning |
|---|---|
| `REFUTED (Lean)` | The claimed bound/route is disproved by a kernel-checked theorem. |
| `REFUTED (paper)` | Disproved by a complete paper proof/counterexample in a phase report; not (yet) a Lean theorem. |
| `HEURISTIC-FALSE` | False at the natural Poisson/Parseval scale; *not* a proof of falsity for actual data. |
| `INSUFFICIENT (Lean barrier)` | A Lean theorem proves the proposed implication cannot be completed by the stated mechanism (e.g. Cauchy–Schwarz loss); the hypothesis may still be true. |
| `BLOCKED (paper)` | A direct proof attempt is shown to reduce to the original open statement at an identified step; the identity behind it may be Lean-proved. |
| `COMPUTATIONALLY NEGATIVE` | Finite exhaustive search in the stated range found no growth/instances; **not** a nonexistence proof beyond the range. |
| `INCONCLUSIVE (computational)` | Truncated computation provably cannot decide the statement (bias ≈ signal). |
| `SCOPE ERROR` | The wholesale claim is false, but a narrower implication is Lean-proved; the missing inputs must be added explicitly. |
| `OPEN (statement)` | The named hypothesis itself remains open; only the *route* to it is dead. |

### 0.3 Master table (one line per route; details in §§1–16)

| Route | Claim refuted | Proof / counterexample (short) | Lean citation | Status |
|---|---|---|---|---|
| 1. Per-prime `err ≤ main/2` | `err_p ≤ main_p/2` for each admissible `p` | `ω=1` concentrated: ratio `= φ−1`, unbounded; certified `k=14,p=11` ratio 3 | `errFour_le_totient_mul_mainTermFour`, `Phase21ErrorBridge.lean` | REFUTED (Lean) |
| 2. `err = o(main)` premise | Averaged `Err = o(Main)` is available/true | Parseval `err_p ≥ √(main−main²)`; typically `≫ main/2` | `sqrt_mainTermFour_sub_sq_le_errFour`, `Phase21ErrorBridge.lean` (implication Lean; premise paper) | HEURISTIC-FALSE premise; implication proved |
| 3. Primorial + abc at base 2 | abc+primorial ⇒ eventual `ω₂ ≥ 1` | Needs `(11/10)c < log 2`, i.e. `c<1`, contradicting PNT | `no_primorial_constant_for_base_two`, `ten_log_two_lt`, `Phase20AbcBridge.lean` | REFUTED (Lean) |
| 4. LSQ second moment ⇒ HT-AD | OffDiag `=o(Main)` + Parseval/CS ⇒ HT-AD | `W` vs `W̄` conflation (`φ=3,N=(3,0,0)`); `ν≡0`, `OffDiag=0`, `ΣD=−Main`; √N loss | `norm_AvgCharSumFour_sq_le`, `Phase26LSQ.lean` | INSUFFICIENT (Lean barrier) + paper countermodel |
| 5. MV-L2 route | `Σ|D_p|² = o(Main²/N)` is a usable sufficient hypothesis | Poisson `Σ|D|² ~ Main ≫ Main²/N` (877× at `X=10⁵`) | *Not formalized — paper-level (Phase 25 S3)* | HEURISTIC-FALSE (paper) |
| 6. Uniform BMHyp | `∀β, ‖β‖≤1 ⇒ S_β = o(Main)` is true | Private-singleton alignment: envelope `A(X) ≍ Θ(Main)`, ratio `→~2` | `HTADFour_of_BMHypFour`, `Phase27BM.lean`; `BMRespHypFour_zero_iff`, `Phase28BMResp.lean` | HEURISTIC-FALSE premise; implication Lean |
| 7. Fixed-AP divergence | Some fixed AP lies inside `P_k` | Best tested class `≤0.83` (`M=24`), `≈0.45` (`M=60`); fresh Kummer level always kills a positive proportion | *None (computational/paper)* | COMPUTATIONALLY REFUTED (tested moduli) |
| 8. Small-order subsequence | `d_p` small/prime/fixed gives divergence | Fixed `d`: finite; `d≤p^{3/4}` slopes `≤0.11`; divergence lives at bounded index (Artin-type) | `prime_le_two_pow_orderOf_four_add_one`, `Phase9ReciprocalOrders.lean` (ingredient) | REFUTED (paper, fixed `d`) + COMPUTATIONALLY SATURATING |
| 9. Coherent pools grow | Pool size grows with `E`, giving supply | Even `E` parity-impossible; odd `E`: max size 3, 4 distinct `n`, flat | `coherent_pool_mem_A`, `Phase14CoherentPool.lean` | EVEN-E REFUTED (paper); growth COMPUTATIONALLY NEGATIVE |
| 10. Nested towers depth ≥ 2 | Fermat/2-power towers iterate | Max strict depth 1 in all searches; `gcd=1` at all higher levels at maximal states | `nested_order_adjoin_mem_A`, `Phase15NestedTower.lean` | COMPUTATIONALLY NEGATIVE |
| 11. Self-log supply via `a_p` prime | Prime `a_p` supply iterates to infinitude | `a_p` prime common (2112–4784 cases), verified `a_p∣4^p−k` in 0–2 cases; >99.9% fail | `selfLog_two_mul_mem_A`, `SelfLogSupply`, `Phase11DivisorSpectrum.lean` | COMPUTATIONALLY NEGATIVE / HEURISTIC; statement OPEN |
| 12. Zsigmondy for general `k` | Primitive divisors force `ω(p)≥1` / `P⁺>p` | Fixed `t`: `q∣Φ_t(k)` bounds `p`; variable `t`: needs discrete log `j=1`, Bang controls only order | `exists_prime_orderOf_two_eq`, `NegTwoPow.lean`; `omegaTwo_pos_eventually_neg_two_pow`, `Phase21Base2Bang.lean` | FIXED-T REFUTED (paper); VARIABLE-T BLOCKED; Bang classes Lean |
| 13. Q-side regrouping proof | Grouping by `q` first proves HT-AD | `e_q>X`: singleton fibres `p=α_q`, dual modulus `>X`; regrouping is a bijection | `AvgCharDoubleSumFour_eq_QSide`, `QSHypFour_iff_HTADFour`, `Phase29QSide.lean` | Identity Lean; direct proof BLOCKED (paper) |
| 14. Truncated `ν` decides signed | Computing `ν^Q` decides signed equidistribution | Bias ≈ signal: 7 hits total (`p≤137`), `|z|≤1.41`, missing mass uncontrolled | *None for the decision; signed chains Lean* (`Phase22SignedEquid.lean`) | INCONCLUSIVE (computational) |
| 15. abc ⇒ `HDPrimeHalf` wholesale | abc alone gives divergence + error-half | abc gives only `ω≥1`; divergence needs `Σ1/p`, error clause untouched | `omegaFour_pos_eventually_of_abcConjecture`, `Phase20AbcBridge.lean` | SCOPE ERROR; narrow implication Lean |
| 16. Sign-flip / transfer shortcuts | Multiplicative/sign transfers reach `K_remaining` | Rigidity: preimage finite unless `k=c^m`; sign-flip lands in solved `±2^m`; only `3·A(5)⊆A(125)` positive, both open | `three_mul_mem_A_125_of_mem_A_five`, `Phase13FactorizedTarget.lean`; `multiplicative_target_rigidity`, `Phase9TransferExtensions.lean` | REFUTED (Lean rigidity); one conditional transfer Lean |

---

## 1. Per-prime `err ≤ main/2` (Phase 21)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Per-prime error half-bound | For every admissible `p`, `err_p ≤ main_p/2`, provable prime-by-prime | Trivial bound gives only `err ≤ (φ−1)·main`, sharp at `ω=1` | `errFour_le_totient_mul_mainTermFour` (`Phase21ErrorBridge.lean:36`) | REFUTED (Lean) |

**Obstruction.** Summing `‖T_χ‖ ≤ ω` over the `φ(d_p)−1` nontrivial
characters gives `err_p ≤ ((φ−1)/φ)·ω = (φ−1)·main_p`
(`errFour_le_totient_mul_mainTermFour`, proved in Lean by exactly this
triangle-inequality argument). The ratio `φ−1` is *attained*: if
`ℬ_p = {q₀}` is a singleton, every `χ≠1` has `‖T_χ‖ = ‖χ(q₀)‖ = 1`, so
`err_p = (φ−1)/φ` and `main_p = 1/φ`, ratio `φ−1 → ∞` as `φ(d_p)→∞`.
This is not vacuous: Phase 21 S1 certified actual admissible examples by
exhaustive factorisation — `k=14, p=11` (`d=5, φ=4, ω=1`, ratio `3`),
`k=20, p=11` (ratio `3`, and `ν=0`), `k=18, p=7` (ratio `1`, `ν=0`) —
so even a per-prime *hit* does not rescue the ratio. Consequently the
`err ≤ main/2` clause of `HDPrimeHalf` (`Phase15HDBridge.lean:104`) is
genuinely an *averaged* statement over `p ≤ X`: no per-prime argument,
and no argument using only `|T_χ| ≤ ω`, can supply it. Any weakening to
`err ≤ (1−δ)·main` for fixed `δ>0` still suffices downstream
(Phase 21 S1 §4.1), but §2 shows every fixed constant `<1` is
heuristically false for the same reason; `δ=0` provably does not suffice
(abstract countermodel `main=err=1, ν=0`).

## 2. The premise `err = o(main)` (Phases 21/24)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Error little-o premise | `Err(X) = o(Main(X))` is a true/useable hypothesis (and GRH would give it) | Parseval lower bound `err_p ≥ √(main_p−main_p²)`; typical `main_p≪1` | `sqrt_mainTermFour_sub_sq_le_errFour` (`Phase21ErrorBridge.lean:167`); chains `..._of_isLittleO_errFour` (same file:89) | HEURISTIC-FALSE premise (paper); implication Lean-proved |

**Obstruction.** Parseval over `χ mod d_p` gives
`Σ_χ‖T_χ‖² = φ·#{q≡q' (mod d_p)} ≥ φ·ω` (diagonal pairs `q=q'`), and
subtracting the trivial character `ω²` plus `ℓ¹ ≥ ℓ²` yields, whenever
`ω ≤ φ`, `err_p ≥ √(main_p·(1−main_p))`
(`sqrt_mainTermFour_sub_sq_le_errFour`, formalized Phase 21 from the
Parseval identity). Typically `ω_p ≍ log p` while `φ(d_p)` is a positive
power of `p` — worst on the bounded-index subsequence `(p−1)/d_p ≤ 10`
that actually drives `Main→∞` (94–98% of `S(10⁶)`, Phase 20 S3) — so
`err_p ≥ √main_p ≫ main_p/2` and even `err_p/main_p ≥ √(φ/ω−1) → ∞`
there. The Phase 21 chains
(`solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_isLittleO_errFour`,
base-2 twin at line 103) are correct *logic*: they show `err=o(main)`
*would* suffice. But the premise is heuristically false (random-model
`err/main ≍ φ/√ω → ∞`), rigorous averaged falsity is *not* proved
(exceptional small-`φ`/large-`ω` main weight is uncontrolled), and
pointwise GRH would not imply it either (wrong shape: `T_χ` sums over a
thin divisor set of one integer, not over primes in an interval;
Phase 21 S1 §2.4, Phase 24 S2). Phase 23/24 formalize the correct
comparison: `err=o` ⇒ HT-AD (`HTADFour_of_isLittleO_err`,
`Phase23HTAD.lean:384`; `AvgCharHypFour_of_isLittleO_err`,
`Phase24AvgChar.lean:381`) — strictly stronger than needed, with the
false premise flagged in docstrings. The repair adopted from Phase 21
onward is the *signed* clause (`νSum→∞`, §14/§17), which Parseval does
not contradict.

## 3. Primorial + abc at base 2 (Phase 20)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Base-2 primorial/abc port | abc + primorial bound ⇒ eventual `ω₂ ≥ 1` for `2^p−k` | Margin `δ₂ = 10·log 2 − 66/5 < 0`; needed `c<0.64<1` contradicts PNT | `no_primorial_constant_for_base_two` (`Phase20AbcBridge.lean:132`), `ten_log_two_lt` (line 97), `not_exists_primorial_le_exp_of_lt_one` (line 103) | REFUTED (Lean) |

**Obstruction.** The Phase 19 base-4 argument compares
`log 4` against `(11/10)·(6/5) = 33/25 = 1.32 < log 4 ≈ 1.386`
(margin `δ≈0.663>0`), with `primorial p ≤ exp((6/5)p)` from PNT
(`exists_primorial_le_exp`, `Phase19ABC.lean:66`). Ported to base 2 the
same computation needs `(11/10)·c < log 2 ≈ 0.693`, i.e. `c < 0.63`,
with an eventual bound `primorial p ≤ exp(c·p)`; but
`log(primorial p)/p → 1` (PNT, `Nat.tendsto_log_primorial_div_atTop`)
rules out every `c<1`. Lean formalizes both ingredients:
`ten_log_two_lt : 10·log 2 < 66/5` (from `Real.log_two_lt_d9`) and
`no_primorial_constant_for_base_two`, whose proof is exactly the PNT
contradiction. Hence abc is *consistent* with `p`-smooth values
`2^p−k` at the inequality level, base 4 is minimal for this argument,
and base-2 non-smoothness needs a non-primorial input (§12, §17.4).

## 4. LSQ second-moment ⟹ HT-AD (Phase 26)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Large-sieve-strength off-diagonal route | `LSQHyp` (`OffDiag=o(Main)`) + Parseval + CS ⟹ HT-AD | Identity conflates specific-class `W` with class-averaged `W̄`; `ν≡0` countermodel; CS loses `√N_X` | `norm_AvgCharSumFour_sq_le` / `...Two_sq_le` (`Phase26LSQ.lean:565,579`); `parseval_sum_norm_sq_four` (line 39); `defectSqFour_le` (line 550) | INSUFFICIENT (Lean barrier); hypothesis itself OPEN but plausibly true |

**Obstruction.** Phase 26 formalized the natural second-moment layer:
Parseval `Σ_χ‖T_χ‖² = φ·pairs_p` (`parseval_sum_norm_sq_four/two`),
erased form `φ·pairs − ω²` (`sum_norm_sq_erase_four/two`), off-diagonal
`OffDiagFour/Two = Σ (pairs_p−ω_p)/φ_p`, and `LSQHypFour/Two :
OffDiag = o(Main)`. Two independent fatal gaps kill the planned
derivation (Phase 26 S3, paper countermodels at per-prime class-count
level). (i) *Wrong identity:* `Σ|D_p|² = Main + OffDiag − Σmain²` is
**false** — the RHS is the class-*averaged* moment
`W̄_p = φ⁻²Σ_{χ≠1}|T_χ|²`, not the specific-class
`W_p = (N_{a_p}−m_p)²`. Counterexample with identical `(φ,ω,pairs)`:
`φ=3, N=(3,0,0)` gives `|D|² = 4` (hit class 0) or `1` (hit class 1)
against RHS `2`; neither `W ≤ W̄` nor `≥` holds universally. The
honest Lean bound proved instead is the weaker
`defectSqFour_term_le : ‖ν−main‖² ≤ pairs_p` and summed
`defectSqFour_le : Σ‖ν−main‖² ≤ Σ pairs_p` (unnormalized `PairsSum`).
(ii) *Cauchy–Schwarz loss:* even granting the false identity,
`‖AvgCharSum‖² ≤ N_X·PairsSum`
(`norm_AvgCharSumFour_sq_le`, Lean-proved via
`norm_sum_sq_le_card_mul_sum_norm_sq`) loses `√(N_X/Main) → ∞`; and
abstract countermodels satisfy LSQ with room to spare while HT-AD
fails maximally: `ν≡0` gives `OffDiag=0`, `ΣD = −Main`,
`W = Σm²`; `ν∈{0,1}` with `≈2Main` hits gives `ΣD = +Main`. So no
natural-scale second moment implies HT-AD; LSQHyp is plausible
(`𝔼OffDiag/Main → 0`) but insufficient regardless, and unproved.

## 5. MV-L2 (Phase 25 S3) — paper-level, not formalized

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| MV-L2 strengthening | `Σ_p|D_p|² = o(Main²/N(X))`, `N=|adm≤X|`, as a sufficient route to AvgChar | Poisson `𝔼|D_p|² ≈ main_p`, so `Σ|D|² ~ Main ≫ Main²/N` by factor `N/Main→∞` (877× in truncated `k=36` data) | *Not formalized in Lean (no MV-L2 definition in `Phase25MV.lean`); paper-level, Phase 25 S3 §3.4* | HEURISTIC-FALSE (paper) |

**Obstruction.** The implication MV-L2 ⇒ AvgCharHyp via Cauchy–Schwarz
is correct (squared form `(ΣD)² ≤ N·Σ|D|²`), and was scratch-verified
in Phase 25 S3; the *hypothesis* is false at scale. Under the
Poisson/Binomial model `𝔼|D_p|² = main_p(1−1/φ_p) ≈ main_p`, hence
`W(X) := Σ|D_p|² ~ Main(X)`, while the required threshold is
`o(Main²/N) = o(Main · avg_p main_p)` with `avg main_p = Main/N → 0`
heuristically (`N ≍ c_kX/log X`, `Main` polyloglog). The natural/
threshold ratio is `N/Main → ∞`; already at truncated
`k=36, X=10⁵, Q=10⁶`: `N=3819`, `Main_Q≈4.3541`, threshold
`Main²/N≈0.00496` vs natural `W≈4.35` — factor `≈877`, growing.
Deterministically, identical-`main` `ν≡0` blocks have
`W = Main²/N` *exactly* with `ΣD = −Main`, so any threshold `≥Main²/N`
is compatible with total signed failure; only the sub-natural
`o(Main²/N)` forces HT-AD, and Parseval's diagonal
(`W̄ ≥ Main − Σmain²`) puts even the averaged moment at `Θ(Main)`.
Phase 25 S3's recommendation, adopted: **do not formalize MV-L2 as a
route** (it is the `err=o` trap, worse). The formalized MV object is
only the signed double sum: `MVHypFour_iff_AvgCharHypFour`
(`Phase25MV.lean:153`) — a repackaging of HT-AD, §17.3.

## 6. Uniform BMHyp (Phase 27); calibration `M=0` (Phase 28)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Uniform-over-`β` bilinear hypothesis | `BMHypFour k` (all `‖βq‖≤1`) is true, hence a route to HT-AD | Adversarial per-`q` alignment on private singletons: envelope `A(X)≍Θ(Main)`, ratio `→~2` | `HTADFour_of_BMHypFour` (`Phase27BM.lean:170`); calibration `BMRespHypFour_zero_iff` (`Phase28BMResp.lean:188`) | HEURISTIC-FALSE premise (paper); implication Lean |

**Obstruction.** `BMHypFour k` (`Phase27BM.lean:52`) asserts
`S_β(X) = o(Main)` for *every* bounded coefficient system `β`, and
`HTADFour_of_BMHypFour` (line 170, base-2 twin line 180) derives HT-AD
by specialization `β≡1` — correct, cheap, and content-free as analysis.
Truth fails heuristically at the fixed-`β` level, not only for
`X`-dependent envelopes (Phase 27 S3 §2): most pairs `(p,q)` are
globally private singletons (`t_q=1`; truncated exact counts:
84–90% of distinct `q`, carrying 78–80% of pairs at `X=2·10⁴`,
`Q=2·10⁵`), each contributing `𝔼|c_{p,q}| = 2(1/φ)(1−1/φ)` after sign
alignment. The fixed function `β_priv(q)=sign(c*_{p(q),q})` on private
`q` therefore gives `S_{β_priv}(X) ≈ 2θ·Main(X)` with `θ>0` heuristic
main-mass fraction, and truncated ratios `A_Q/Main_Q ≈ 1.4–1.9` confirm
`Θ(Main)`, not `o(Main)`. (Quantifier caveat, closed by that fixed
`β`: BMHyp is pointwise in `β`, so the envelope `A(X)=Σ_q|C_q|` alone
would refute only a uniform-rate variant.) Phase 28 adds the exact
calibration: `BMRespHypFour k 0 ↔ BMHypFour k`
(`BMRespHypFour_zero_iff`, `Phase28BMResp.lean:188`; Two at line 203),
i.e. the `M=0` rung *is* this heuristic-false hypothesis, while
`BMRespHypFour_one_iff` (line 136) identifies `M=1` with HT-AD itself.
BMHyp is therefore recorded as a true implication from a doubtful
premise — the ladder is `BMHyp ⊃ BMRespHyp(M) ⊃ HT-AD` (§17.5).

## 7. Fixed-AP divergence route (Phase 20 S3)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| AP contained in `P_k` | Some fixed modulus/class `p≡a (mod M)` ⇒ `p∈P_k` eventually, feeding PNT-AP | No tested class is contained: best fraction `≈0.45` at `M=60`, `≤0.83` at `M=24`, `k=36` best `0.902` | *None (computational + structural argument, `PHASE20_RECIPROCAL_ATTACK.md §4.1`)* | COMPUTATIONALLY REFUTED (tested moduli); universal statement OPEN/heuristic |

**Obstruction.** If a fixed AP lay inside `P_k`, Mathlib's
PNT-in-AP (`Nat.isEquivalent_card_prime_modEq`) plus the elementary
`1/p ≤ 1/φ(d_p)` reduction would finish divergence of `Σ_{P_k}1/p`.
Phase 20 S3 tested every coprime class for
`M ∈ {3,5,8,12,16,20,24,30,60}` to `X=10⁶` (all ten tracks): the
maximum admissible fraction is `≈0.45` at `M=60` (nine tracks;
`0.902` for `k=36`, still 483 non-admissible primes out of 4917 in its
best class) and `≤0.83` at `M=24` — the `0.83` classes are exactly
those forcing the relevant Legendre symbols. Structurally, a congruence
mod `M` controls only finitely many Kummer levels `ℓ` of the
condition `ord_p(k)=ord_p(a)`, which is a conjunction over *all* `ℓ`;
at each fresh level a positive proportion (`≍2/ℓ²` heuristically)
fails, and observed best-class fractions `→1` as more levels are fixed
is exactly that phenomenon. Honest label (S3 §4.1): no theorem "no AP
works for any `M`" is claimed — proving that is itself
Chebotarev-level — but there is no candidate AP, and the only route
Mathlib's AP API can service is dead. The Phase 9 quantitative variant
(fixed modulus `M₀`, one admissible divisor per large `q`) likewise
gives only `O(log X)` assignments and no counting lower bound.

## 8. Small-order subsequence divergence (Phase 20 S3)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Divergence from small `d_p` | `{d_p = d}`, `{d_p ≤ D}`, `{d_p ≤ p^α}`, prime order, etc., carry `Σ1/φ(d_p)` | Fixed `d`: finite (`p ≤ 2^{d_p}+1`); growing thresholds saturate: slopes `≤0.15` | Ingredient `prime_le_two_pow_orderOf_four_add_one` (`Phase9ReciprocalOrders.lean:449`); finiteness/slopes paper+computational (`PHASE20_RECIPROCAL_ATTACK.md §§3,6`) | Fixed-order REFUTED (paper-proved); growing-threshold COMPUTATIONALLY SATURATING |

**Obstruction.** For fixed `d`, `{p : ord_p(a)=d} ⊆ {p : p∣a^d−1}` is
finite; quantitatively `p ≤ 2^{d_p}+1`, so `{d_p ≤ D}` lies below
`2^D+1` and `#\{d_p≤D\} = O(D²)` with bounded total contribution —
fixed-order, bounded-order, and `d_p∣D` subsequences can never diverge
(paper proof, S3 §3; at `X=10⁶`, counts with `d_p∣720` are 1–5 per
track). Letting the threshold grow does not help: last-segment
log-log slopes of the `S`-contribution at `X=10⁶` are `0.02–0.15`
(prime order), `≤0.11` (`d_p ≤ p^{3/4}`), and exactly `0`
(`d_p ≤ √p`, only `p≤5` occur), against `≈1` for all of `P_k`. The
divergence is carried by the *opposite* end — bounded index
`(p−1)/d_p ≤ 10` contributes 94–98% of `S(10⁶)` with slopes
`0.79–1.63` — which is Artin-type territory (maximal-order conditions
for the pair `(a,k)`), and the prime-order index-2 subcase is
safe-prime territory (infinitude open; Hardy–Littlewood predicts
`Σ_{safe}1/p < ∞`). Small order is the wrong end of the distribution:
admissibility probabilistically favors small index, i.e. `d_p ≍ p`.

## 9. Coherent pools grow (Phases 14/15/29)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Coherent-pool growth | Coherent sets `S` with `2^E≡k (p∈S)`, `∏S≡E (mod L)` grow unboundedly in `E` | Even `E` parity-impossible (all `k,E`); odd `E`: max size 3 flat, 4 distinct `n` at `k=18` | Criterion `coherent_pool_mem_A` + `finite_pool_of_ne_two_pow` (`Phase14CoherentPool.lean:60,100`) | EVEN-E REFUTED (paper, general); odd growth COMPUTATIONALLY NEGATIVE |

**Obstruction.** The criterion is Lean-proved
(`coherent_pool_mem_A`: `p−1∣L`, `2^E≡k (mod p)`, `∏S≡E (mod L)`
⇒ `∏S∈A k`), and for fixed `E` the candidate pool is finite unless
`k=2^E` (`finite_pool_of_ne_two_pow`), so any infinite family needs
`E→∞` with growing sets. Three independent caps emerged. (i) *Parity
(Phase 29 S3, general paper proof):* `∏S` is odd and every admissible
`L` is even, so `∏S≡E (mod L)` forces `E` odd — even-`E` pools are
impossible for every `k`; the `E≤200`, `k=18` even enumeration
(369 subsets) correctly finds 0. (ii) *No growth (Phases 14/15/29,
computational):* `E≤120` (Phase 14), `E≤500` (Phase 15), and odd
`E≤199` at `k=18` (Phase 29: 25 records, max size 3 first at `E=17`,
block maxima `3,2,2,2`, only `n∈{35,77,5957,86555}`) — size never
exceeds 3 and the largest record `86555={5,7,2473}` at `E=35` is the
Phase 10 pre-seed chain in subgroup form. (iii) *Signed-pair collapse
(Lean):* `dvd_c_mul_c_sub_one_of_mem_sq` /
`dvd_c_mul_c_add_one_of_mem_sq` (`Phase14CoherentPool.lean:112,135`)
force compatible primes for `A(c²)` into the fixed divisors of
`c(c∓1)`. Absence of size `≥4` beyond searched ranges is *not* proved
(unsplit cofactors recorded); the route is demoted, not logically
nonexistent — but no growth signal exists at any searched scale.

## 10. Nested towers of depth ≥ 2 (Phases 15/16/23)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Iterated nested-order towers | Fermat/2-power nested steps iterate to unbounded supply at fixed `k` | Max strict depth 1 for every tested target; at maximal states all higher Fermat levels have `gcd=1` | Step `nested_order_adjoin_mem_A` (`Phase15NestedTower.lean:34`), `nested_two_pow_order_adjoin_mem_A` (line 72), `orderOf_two_eq_two_pow_succ_of_dvd_fermat` (line 85) | Criterion Lean; iteration COMPUTATIONALLY NEGATIVE |

**Obstruction.** The nested step is Lean-proved: adjoining prime `r`
with `ord(2 mod oddPart n) ∣ ord_r(2)` and `r∣2^n−k` preserves `A k`
(`nested_order_adjoin_mem_A`), specialized to Fermat primes whose
orders are exact 2-powers (`orderOf_two_eq_two_pow_succ_of_dvd_fermat`).
Finite towers exist by CRT (e.g. `255∈A(−127)`, Phase 15 S4), so depth
`≥2` is not impossible in principle — but no search has ever iterated
one at a fixed remaining `k`: Phase 16 S1 (Fermat levels `s≤8`,
complete through `s=6`; seeds `n≤10⁵` plus root-1 BFS; 477 gcd records)
finds **maximum strict depth 1 for all seven targets**, no chain of
length `≥3` in either strict or non-strict mode, and at every
maximal-depth state `gcd(F_s, 2^n−k)=1` for all levels above the
previous maximum (mechanically: the adjoining prime at the next level
either already divides `2n` or fails the nesting/`L_n` condition).
Phase 23 S2 records the same cap at the best target: `k=−3` has
coherent-pool size 1 and tower depth 1 taxonomy. The persistence
heuristic (Phase 15 S4) predicts finitely many steps per fixed
remaining `k`; an infinite fixed-`k` tower supply would need a new
arithmetical reason for `gcd(F_s,2^n−k)>1` to persist, and none was
found in any searched range. Depth-1 steps themselves are just the
known seed mechanisms, not a supply.

## 11. Self-log supply via `a_p` prime (Phases 11/29 S3)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Self-log iteration | Infinitely many `p` with `a_p` prime and `a_p∣4^p−k` supply `A k` | `a_p` prime is common but divisibility fails in >99.9% of cases; verified counts 0–2, density collapsing | Criterion `selfLog_two_mul_mem_A` (`Phase11DivisorSpectrum.lean:66`), `SelfLogSupply` (line 152), `selfLogSupply_implies_infinite` (line 157) | COMPUTATIONALLY NEGATIVE / HEURISTIC; `SelfLogSupply` statement OPEN |

**Obstruction.** The mechanism is Lean-proved step-by-step: if `p∈P_k`
and `a_p` is an odd prime with `a_p∣4^p−k`, then `2·p·a_p∈A k`
(even track; `selfLog_two_mul_mem_A`, odd twin `selfLog_mem_A:86`),
and unbounded such pairs give infinitude
(`selfLogSupply_implies_infinite`). Phase 29 S3 shows the bottleneck is
not primality of `a_p` but the divisibility: to `p≤10⁶` there are
2112–4784 admissible cases per `k∈{18,36,6,10}` with `a_p` prime, yet
verified self-log elements number **0–2 per `k`** (`k=36`: 2,
`(79,11),(227,47)` — both already Phase 11 witnesses; `k=18`: **0**,
all 2112 prime-`a_p` cases fail `a_p∣4^p−18`). Over 99.9% of prime-`a_p`
cases fail the divisibility, the prime-`a_p` density falls by a factor
`0.58–0.65` from `10⁴` to `10⁶` (consistent with `~1/log X`), and
`verified/adm` collapses (e.g. `k=36`: `2.9·10⁻²→6.4·10⁻⁵`). Heuristically
`4^p≡k (mod q)` for prime `q=a_p` hits the prescribed residue with
probability `~1/ord_q(4)`, typically tiny — matching the near-emptiness.
(For square targets there is additionally the Lean parity obstruction
`not_selfLog_of_mod_eight`, `Phase13FactorizedTarget.lean:209`.)
`SelfLogSupply` as a statement is not disproved; there is simply no
evidence of unbounded verified supply, and descent (`a_p<p`) makes
chains finite forests, not cycles (Phase 11).

## 12. Zsigmondy / primitive divisors for general `k` (Phases 17/21)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Primitive-divisor supply of `ω(p)≥1` | Bang–Zsigmondy gives a large prime divisor of `4^p−k` (resp. `2^p−k`) for general fixed `k` | Fixed `t`: `q∣Φ_t(k)` bounds `p`; variable `t`: needs discrete log `j=1`, Bang gives only order | Positive classes: `exists_prime_orderOf_two_eq` (`NegTwoPow.lean:76`), `omegaTwo_pos_eventually_neg_two_pow` (`Phase21Base2Bang.lean:134`) | FIXED-T REFUTED (paper); VARIABLE-T BLOCKED/OPEN; `±2^m` classes PROVED (Lean) |

**Obstruction.** Split the divisor `q∣4^p−k` by type (Phase 17 §1,
paper-proved): type A (`p∤ord_q(4)`, `q∈P_k`) or type B
(`p∣ord_q(4)`, `q≡1 (mod p)`, `q≥2p+1`). The natural Zsigmondy attempt
forces type B via a primitive divisor of `Φ_{pt}(4)`. *Fixed `t` is
refuted with explicit bounds (Phase 17 Lemma 2.1, paper):* from
`Φ_t(X^p)=Φ_t(X)Φ_{pt}(X)` at `X=4` and `4^p≡k (mod q)` one gets
`q∣Φ_t(k)` in `ℤ`, while `pt∣q−1` gives `q≥pt+1`; hence
`p ≤ (|Φ_t(k)|−1)/t` — finitely many `p` per fixed `t` for every
target (e.g. `t=1`: `q∣k−1`; `t=3,k=36`: `p≤444`). Computationally
type B is essentially nonexistent as a witness: 5682 type-A vs
exactly 1 type-B trial incidence to `p≤2·10⁵` (Phase 17 S5).
*Variable `t` is blocked (paper):* primitivity gives
`ord_q(k)=t` and `k≡(4^p)^j`, `gcd(j,t)=1`, but divisibility needs the
exact discrete logarithm `j=1`; Zsigmondy controls orders, never `j`,
and forcing `j=1` is a varying-field Kummer/Chebotarev condition with
heuristic success probability `1/φ(t)→0`. Applying Bang to
`A^t−B^t` (`A=4^p,B=k`) is the negation: it produces primes with
`A/B` of order `t>1`, precisely not dividing `A−B`. What *is* proved
(Lean, homogeneous cases only): Bang for base 2
(`exists_prime_orderOf_two_eq`, `exists_prime_dvd_two_pow_add_one`,
`NegTwoPow.lean:76,265`) yields eventual `ω₂≥1` for `k=−2^m`
(`omegaTwo_pos_eventually_neg_two_pow`, `Phase21Base2Bang.lean:134`)
and `k=2^m`, `m` even (line 154) — already-solved families. For
`k=2^m`, `m` odd, Bang congruence alone is *refuted* as sufficient
(`k=2,p=13`: `2¹²−1=4095=3²·5·7·13` smooth; needs Stewart-strength
input F8, open). For general `k` with odd part `>1`, `4^p−k`/`2^p−k`
is non-homogeneous in the exponent: no Bang/Lucas primitive-part
mechanism applies, LTE/order counting is refuted as a contradiction
(cancellation allows arbitrarily large valuations; summed bounds
overshoot `log|N_p|`), and S-unit finiteness is fixed-bound only with
growing `S_p` exactly blocking the diagonal `B=p` (Phase 21 S2).

## 13. Q-side regrouping proof (Phase 29 S1)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Group by `q` first to prove HT-AD directly | The `q`-side rearrangement creates cancellation proving `ΣD_p=o(Main)` | `e_q>X`: fibres are singletons (`p=α_q` forced), dual modulus `>X`; (a2): projections lose `φ(d_p)/φ(g)` | Identity `AvgCharDoubleSumFour_eq_QSide` (`Phase29QSide.lean:136`), `QSHypFour_iff_HTADFour` (line 216) | Identity PROVED (Lean); direct proof BLOCKED (paper) |

**Obstruction.** Phase 29 formalized the rearrangement completely:
per-pair orthogonality `avgCharPairFour_eq` (line 36,
`φ⁻¹Σ_{χ≠1}χ(a_p⁻¹)χ(q) = 1[q≡a_p]−1/φ_p`), the fiberwise identity
`AvgCharDoubleSumFour_eq_QSide`, and `QSHypFour_iff_HTADFour` — i.e.
the q-side hypothesis is *exactly* HT-AD, gaining and losing nothing.
Phase 29 S1 (paper) shows why no direct estimate can pass through it.
Regime (b) `e_q>X` (heuristically almost all pairs): the fibre
`A_q(X)={p≤X : p≡α_q (mod e_q)}` has `|A_q|≤1`, survivor `p=α_q`
forced, so `I_q` is a single term `τ∈{−1/φ_p, 1−1/φ_p}`; there is
nothing to average over for fixed `q`, the dual modulus exceeds the
dual length (`e_q>X`, empty Bombieri–Vinogradov range, `<1` Poisson
period), and cancellation must occur across distinct private divisors
of a fixed `p` — the original per-`p` problem verbatim, now as the
joint condition `4^{α_q}≡k (mod q)`, `α_q=p∈P_k`,
`q≡a_p (mod d_{α_q})`. Regime (a2) `E₀<e_q≤X^θ` fails independently:
hits need the full-modulus `a_p≡q (mod d_p)` with `d_p` unbounded,
while fixed-modulus data see only `a_p mod g` (`g∣d_p`), overcounting
by `φ(d_p)/φ(g)` (and, at prime level, determining `a_p` only mod
`ℓ/gcd(ℓ,s_p)`); counting even the fibres needs `P_k` in APs at
Chebotarev strength. Absolute-per-`q` variants are heuristically
false (`Σ_b|I_q| ≈ Main⁽ᵇ⁾+ν⁽ᵇ⁾ ≈ 2Main⁽ᵇ⁾`). The exact obstruction is
boxed in `PHASE29_QSIDE_ATTACK.md §11`: regrouping is a bijection that
creates no new averaging variable.

## 14. Truncated `ν` computation decides signed (Phases 22/29)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Truncated hit counts decide signed equidistribution | `νSum_Q ≥ Main_Q/2` at reachable `Q` confirms/refutes `SignedEquidHyp` | Bias ≈ signal: flat `νSum_Q` (7 hits, `p≤137`), `|z|≤1.41` within `√Main_Q` noise, missing mass `≈S(X)` | Signed chains Lean (`SignedEquidHypFour`, `Phase22SignedEquid.lean:36`; `solutionSet_infinite_of_tendsto_nuSumFour`, `Phase21ErrorBridge.lean:152`); decision *not* formalized | INCONCLUSIVE (computational) |

**Obstruction.** Exact `ν_p` requires factoring `4^p−k`; every
reachable computation truncates at `q≤Q`, giving lower bounds
`ν_p^Q ≤ ν_p` with bias identity
`ΣD^Q = ΣD_true − Σ_{missing q>Q}(1[hit]−1/φ_p)`. Phase 22 S2
(`Q≤10⁶, X≤10⁶`, five even `k`): only **7 truncated hits in total**,
all at `p≤137`; `νSum_Q` is constant from `X=10³` (log-log slope
exactly 0) while `main_lb` grows, so truncated ratios fall to
`0.30–0.59` at `10⁶` (`≥1/2` only for `k=−30`) — but the expected
omitted contribution is `≈S(X)`, the same order as the `Main/2`
threshold itself, and 7 observed vs `≈11.2` expected under
equidistribution is Poisson noise. Phase 29 S2 pushed to `Q≤10⁷`
(186 s, cross-validated exactly vs Phases 20/22): signed ratios at the
corner `−0.62/−0.33/−0.47` with `νSum_Q` frozen (each new `Q`-decade
adds `ΔMain>0, Δν=0`), yet `|z|=|ΣD^Q|/√Main_Q ≤ 1.41` everywhere and
the missing-mass scale `√(missing_lb)≈1.1–1.5` lower-bounds the true
tail noise; predeclared rule: 1/3 support, 0/3 contradict, all `k`
low-power (`Main_Q<6`). Verdict in both phases: **INCONCLUSIVE** —
truncation bias is at least the signal size, fixed-`Q` sums freeze,
and a decisive test needs untruncated hit counts (infeasible beyond
tiny `p`) or theory. The signed *implications* are Lean-proved
(`νSum→∞` alone ⇒ infinite, `Phase21ErrorBridge.lean:152`); the
hypothesis itself is §17.3.

## 15. abc ⟹ `HDPrimeHalf` wholesale (Phase 19 S5 scope error)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| `AbcConjecture ⇒ HDPrimeHalf k` | abc supplies both divergence and error-half clauses | abc supplies only `ω≥1` eventually; divergence needs separate `Σ1/p`; nothing controls `errFour` | Narrow: `omegaFour_pos_eventually_of_abcConjecture` (`Phase20AbcBridge.lean:89`); combined: `tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour` (line 233) | SCOPE ERROR (Phase 19 R17); narrow implications PROVED conditional |

**Obstruction.** `HDPrimeHalf` is a conjunction: (i) `Main→∞`, which
itself decomposes as eventual `ω≥1` **plus** reciprocal divergence
`Σ_{P_k}1/φ(d_p)=∞` (`tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient`,
`Phase15HDBridge.lean:600`), and (ii) the error-half clause. Phase 19
S5 (R16–R17) shows abc touches only the first sub-input: with
`AbcPow10` one gets `ω≥1` eventually
(`omegaFour_pos_eventually_of_abcPow10`, `Phase19ABC.lean:102`, via the
gcd-divided coprime triple — the naive triple is never coprime for even
`k`), composed in `omegaFour_pos_eventually_of_abcConjecture`. But
`ω≥1` gives `S ≤ Main+const` (wrong direction): e.g. `k=1` has finite
admissibles, `S` and `Main` eventually constant, `ω≥1` vacuous, yet
`Main→∞` false. And the error clause is wholly separate: abc controls
radicals/smoothness, not the character sums `T_χ`; orthogonality
`main−err≤ν` does not imply `err≤main/2` (§1). The correctly scoped
Lean chain therefore has *three* explicit inputs
(`tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour`:
abc + `Σ1/p` divergence for clause (i) only), and claiming
`abc⇒HDPrimeHalf` by feeding clause (i) back in as `hS` would be
circular (R18). Wholesale abc is thus a scope error; the narrow
implications are proved and retained (§17.1).

## 16. Sign-flip / transfer shortcuts (Phase 13; rigidity Phase 9)

| Route | Claim refuted | Proof / counterexample | Lean citation | Status |
|---|---|---|---|---|
| Transfers move solved `A(c)` into `K_remaining` | Multiplicative maps, sign flips, norm-form restrictions yield remaining infinitude | Rigidity: preimage finite unless `k=c^m`; sign-flip lands only in `−2^{c+1}`; norm forms constrain `q mod` small primes only | Rigidity `multiplicative_target_rigidity` (`Phase9TransferExtensions.lean:46`); sole positive transfer `three_mul_mem_A_125_of_mem_A_five` (`Phase13FactorizedTarget.lean:87`) | SHORTCUTS REFUTED (Lean); norm restrictions necessary-only (Lean) |

**Obstruction.** Phase 13's audit closes the transfer family from both
sides. *Positive side — exactly one new transfer, conditional and
target-to-target:* `three_mul_mem_A_125_of_mem_A_five`
(`3·A(5)⊆A(125)`, via LTE when `3∣t` and Fermat-on-base when `3∤t`)
with infinitude form `A_125_infinite_of_A_five_infinite` (line 109).
Both `(A 5).Infinite` and `(A 125).Infinite` are open, so this solves
no remaining `k`; it is the only known transfer *between* remaining
targets found in Phases 9–13. *Negative side — rigidity (Lean,
Phase 9, audited/used in Phase 13):* if `k≠c^m` then
`{t∈A c : m·t∈A k}` is finite, bounded by `|c^m−k|`
(`multiplicative_target_rigidity`); hence no multiplicative map from
any solved class `{0,−1,1,±2^i}` enters `K_remaining`
(`no_multiplicative_transfer_from_known_to_remaining`, line 65), and
the sign-flip domain itself is finite
(`finite_neg_target_multiplicative_domain`, line 90:
`{t∈A c ∧ m·t∈A(−c)}` finite for `m≥1`). The one sign-flipping
construction, `alekseyev_add_sign_flip_mem_A` (line 375:
`t∈A c ⇒ 2^t+1∈A(−2^{c+1})` for odd `c≥−1`), lands exclusively in the
already-solved `−2^m` classes; its `−1` twin is rigid
(`alekseyev_sub_target_rigidity`, line 123). *Norm forms (Lean,
necessary only):* `mod_three_eq_one_of_prime_dvd_four_pow_add_three`
(line 229: every odd `q≠3` dividing `4^p+3` is `≡1 (mod 3)`) and
`mod_five_eq_one_or_four_of_prime_dvd_four_pow_sub_five` (line 296)
constrain prime divisors modulo 3 resp. 5 — fixed-modulus necessary
conditions, not supply (Phase 13 S3: "fixed-modulus dead ends");
companion collapses: square-target host factorization
`prime_dvd_two_pow_sub_or_add_of_dvd_four_pow_sub_sq` (line 359) and
`not_selfLog_of_mod_eight` (line 209). No sign-flip or transfer
shortcut reaches a remaining `k` unconditionally.

---

## 17. Remaining open inputs — the positive frontier

What survives the sixteen obstructions above is exactly five named
inputs (four per track, with the base-2 track replacing abc by eventual
`ω₂≥1`). Each is stated here positively: its precise Lean form, what it
buys (all implications below are kernel-checked), and what it does
*not* buy — the boundary this map exists to record.

### 17.1 `AbcConjecture` (base 4 only) — buys eventual `ω₄ ≥ 1`, nothing else

- **Lean form:** `AbcConjecture` (`Phase20AbcBridge.lean:41`, full rpow
  form `∀ε>0`); the consumed weaker integer-power form is `AbcPow10`
  (`Phase19ABC.lean:40`, `ε=1/10`), with the proved bridge
  `abcConjecture_imp_abcPow10` (`Phase20AbcBridge.lean:48`).
- **Buys (proved):** `omegaFour_pos_eventually_of_abcConjecture`
  (line 89): for fixed `k≠0`, `∃P₀, ∀p≥P₀` admissible,
  `0<omegaFour k p` — eventual non-smoothness of `4^p−k`, via
  `radical_le_primorial_of_smooth` + `exists_primorial_le_exp`
  (`Phase19ABC.lean:55,66`) and margin `δ=10·log4−66/5≈0.663>0`.
- **Does not buy:** base-2 `ω₂≥1` (§3, refuted), reciprocal divergence
  or the error clause (§15), or `HDPrimeHalf` wholesale. abc itself is
  a named open conjecture, not a theorem; `AbcPow10` is strictly the
  `ε=1/10` instance actually consumed.

### 17.2 Reciprocal-prime divergence `Σ_{p∈P_k} 1/p = ∞` (both tracks)

- **Lean forms:** `sumInvPrimeFour` / `sumInvPrimeTwo`
  (`Phase20AbcBridge.lean:166,212`); the divergence hypotheses appear
  as `Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop`
  (and Two twin) in every complete chain.
- **Buys (proved):** the termwise bounds `1/p ≤ 1/φ(d_p)`
  (`inv_le_invTotientFour`, line 144; `inv_le_invTotientTwo`, line 185)
  give `tendsto_sumInvTotientFour_of_tendsto_sumInvPrimeFour` (line 178)
  and twin, hence with eventual `ω≥1` (§§17.1/17.4):
  `tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour`
  (line 233) `Main→∞` (base 4); base-2 twin via
  `tendsto_mainTwo_of_eventually_omegaTwo_pos_of_tendsto_sumInvTotient`
  (`Phase16HDBridgeTwo.lean:724`).
- **Status of the input itself:** OPEN, Chebotarev-strength (Phase 20
  S3 verdict `[NEEDS-CHEBOREV]`): finite data to `10⁶` show stable
  positive densities `0.195–0.398` and log-log slopes `0.19–0.40`
  (`R²≥0.9996`), but a proof needs positive lower density of `P_k`
  from Kummer–Chebotarev at *all* levels `ℓ^e` plus a large-`ℓ` tail
  bound — absent from Mathlib (0 hits). §§7–8 record why no AP or
  small-order subfamily can substitute. Note: admissible infinitude
  *is* proved (`admissibleFourPrimes_infinite`,
  `Phase9PrimePairConstruction.lean`; `admissibleTwoPrimes_infinite`,
  `Phase16OddInfinitude.lean`), but infinitude alone never implies
  reciprocal divergence.

### 17.3 HT-AD — the weakest rung (≡ AvgCharHyp ≡ MVHyp ≡ QSHyp)

- **Lean forms:** `HTADFour` / `HTADTwo` (`Phase23HTAD.lean:306,310`):
  `νSum − Main = o(Main)`. Proved equivalences, both tracks:
  `HTADFour_iff_AvgCharHypFour` (`Phase24AvgChar.lean:330`),
  `MVHypFour_iff_AvgCharHypFour` (`Phase25MV.lean:153`),
  `QSHypFour_iff_HTADFour` (`Phase29QSide.lean:216`).
- **Buys (proved):** with `Main→∞` supplied by §§17.1–17.2 (base 4) or
  §§17.4+17.2 (base 2), the complete chains
  `solutionSet_infinite_of_abcConjecture_of_tendsto_sumInvPrimeFour_of_HTADFour`
  (`Phase23HTAD.lean:405`) and base-2 twin (line 415); directly,
  `signedEquidHypFour_of_HTAD` (line 314) gives the one-sided signed
  form at any `δ<1` (`eventually_le_nuSumFour_of_HTAD`, line 442).
  Even `νSum→∞` alone suffices with no error hypothesis
  (`solutionSet_infinite_of_tendsto_nuSumFour`,
  `Phase21ErrorBridge.lean:152`).
- **Why it is the weakest rung:** every stronger variant is refuted
  or heuristic-false above (`err=o` §2, MV-L2 §5, uniform BMHyp §6,
  absolute-per-`q` §13), every second-moment variant is insufficient
  (§4), and every rearrangement is an exact equivalence (§§5,13,14).
  Heuristically true conditional on `Main→∞` (Poisson variance
  `≈Main`, so `ΣD = O_p(√Main) = o_p(Main)`, Phase 22 S1/Phase 29 S1
  §7.1); unconditionally OPEN. Its content is irreducibly signed
  first-moment cancellation across `p` in varying moduli `d_p` —
  pointwise GRH/Chebotarev of standard shape does not supply it
  (Phases 21/22/24 audits: wrong set, wrong scale, wrong support).

### 17.4 Eventual `ω₂ ≥ 1` for general `k` (base-2 analogue of §17.1)

- **Lean form (hypothesis shape in chains):**
  `∀p>B₀, p∈admissibleTwoPrimes k → 0<omegaTwo k p`, used e.g. in
  `solutionSet_infinite_of_eventually_omegaTwo_pos_of_tendsto_sumInvPrimeTwo_of_HTADTwo`
  (`Phase23HTAD.lean:415`). Equivalently `P⁺(2^p−k)>p` eventually on
  admissibles, via `omegaTwo_eq_zero_iff_smooth`
  (`Phase16HDBridgeTwo.lean:580`).
- **Proved only in Bang classes (unconditional, Lean):**
  `omegaTwo_pos_eventually_neg_two_pow` (`k=−2^m`,
  `Phase21Base2Bang.lean:134`) and
  `omegaTwo_pos_eventually_two_pow_even` (`k=2^m`, `m` even, line 154),
  from `exists_prime_gt_dvd_two_pow_sub_neg_two_pow` (line 36) /
  `..._two_pow_of_even` (line 55) via the Bang lemmas of `NegTwoPow.lean`.
  These `k` are already-solved families; the value is template+barrier.
- **Open:** every other fixed `k` (odd part `u>1` in `k=±2^m·u`),
  including `k=2^m` with `m` odd (Bang congruence refuted, §12:
  Stewart-strength F8 needed). abc cannot supply it (§3).
  Computationally `ω₂≥1` holds at every admissible `p≤10⁶` in tested
  tracks except the degenerate smooth cases `(5,3),(27,5),(11,3)`
  (Phases 18/21) — evidence, not a proof route (§12).

### 17.5 `BMRespHyp(M≥3)` — conditional plausibility, `(k,M)`-dependent

- **Lean forms:** `BMRespHypFour k M` / `BMRespHypTwo k M`
  (`Phase28BMResp.lean:42,48`): `∀f:ZMod M→ℂ` bounded by 1, the
  `f(q mod M)`-weighted double sum is `o(Main)`. Hierarchy (proved):
  `BMRespHypFour_of_BMHypFour` (line 54),
  `HTADFour_of_BMRespHypFour` (line 66, specialization `f≡1`), complete
  chains (lines 92,102). Calibrations (proved): `M=0` ≡ BMHyp
  (`BMRespHypFour_zero_iff`, line 188 — the heuristic-false rung, §6),
  `M=1` ≡ HT-AD (`BMRespHypFour_one_iff`, line 136); `M=2` collapses to
  HT-AD on paper (Phase 28 S1 §1.4; units `={1}`, `S₀≡0` on pairs).
- **Plausibility, honestly split (Phase 28 S1, paper):**
  `BMRespHyp(M)` for fixed `M≥3` is *strictly stronger* than HT-AD
  (per-residue sums `S_r=o(Main)` for all `r`, vs HT-AD's single sum).
  It is **plausibly true conditional** on `Main→∞` + Poisson
  fluctuation `O(√Main)` + vanishing CRT bias
  `B_r = Σ_p (m_p/φ(M))(φ(g_p)1[a_p≡r (g_p)]−1)`, `g_p=gcd(d_p,M)` —
  equivalently main-weighted equidistribution of `a_p mod h` for the
  finitely many `h∣M` — for *generic* `(k,M)` (tested `k=36,18,6,10`,
  `M=3,4,5`: mass fractions `c⁽³⁾≈0.4–0.6` yet proportions uniform,
  `|B_r|` saturating `O(1)`). It is **heuristic-false for
  Kummer-dependent `(k,M)`**: if `[k]=λ[4]`, `λ≠0`, in
  `ℚˣ/(ℚˣ)^ℓ` for odd `ℓ∣M` (e.g. `k=108,432,54` at `ℓ=3`, counting
  concentration `≈96–99%` on `λ`), or globally for `k=±2ⁿ` (forced
  class `a_p≡n·2⁻¹ (mod g)`, `B≍0.15–0.26·Main`), then `B_r≍κ_r·Main`,
  `κ_r≠0`. So "`BMRespHyp(M)` plausibly true for all even `k`, all
  `M≥3`" is false as stated; instantiations must check `(k,M)`
  (canonical generic instance: `M=3`). Even when plausible, BMResp is
  a *stronger* sufficient input than HT-AD, not a weakening of it:
  adopting it adds finite character conditions (6) on top of HT-AD's
  fluctuation half. `LSQHyp` (§4) is also open/plausible but, being
  insufficient, is **not** a remaining useful input.

## 18. Synthesis: the exact frontier

After Phases 11–29 the conditional architecture is complete and every
shortcut is accounted for:

- **Proved implications (Lean):** orthogonality and dichotomy
  (`mainTermFour_sub_errFour_le`, `omegaFour_eq_zero_iff_smooth` and
  twins); divergence transfer (§17.2); abc⇒`ω₄≥1` (§17.1);
  signed/HT-AD/AvgChar/MV/QS/BMResp⇒infinite (§§17.3,17.5);
  `νSum→∞` alone⇒infinite (§14).
- **Refuted (Lean):** per-prime error half (§1), base-2 primorial (§3),
  transfer/sign-flip entry into `K_remaining` (§16).
- **Heuristic-false premises (paper, implications proved):** `err=o`
  (§2), MV-L2 (§5), uniform BMHyp (§6).
- **Insufficient (Lean barrier + abstract countermodels):** LSQ/second
  moments (§4).
- **Blocked (paper; identities Lean):** variable-`t` Zsigmondy (§12),
  q-side direct proof (§13).
- **Computationally dead / saturating:** fixed AP (§7), small order
  (§8), coherent-pool growth (§9), tower iteration (§10), self-log
  iteration (§11); **inconclusive:** truncated `ν` (§14).
- **Scope-corrected:** abc wholesale (§15) — abc remains a legitimate
  named input for exactly one clause.

The remaining frontier is therefore *exactly* the positive list of
§17: `AbcConjecture` (base 4, for `ω₄≥1`), reciprocal-prime divergence
`Σ_{P_k}1/p` (both tracks, Chebotarev-strength), HT-AD at the weakest
rung (both tracks), eventual `ω₂≥1` for general `k` (base 2), and —
optionally, only where `(k,M)`-genericity is checked — `BMRespHyp(M≥3)`
as a stronger sufficient variant. Progress requires new mathematics at
one of those inputs (first-moment cancellation in varying moduli, or
positive-density/Chebotarev-with-tail for `P_k`, or a smooth-values
theorem for `2^p−k`), not further rearrangements: Phases 21–29 proved
that rearrangements (MV double sum, q-side, periodic coefficients) are
equivalences or strengthenings, and that every weaker analytic input
except HT-AD itself is false, insufficient, or blocked.

## Appendix A. Phase-by-phase provenance of this map

| Phases | Routes closed / inputs isolated here |
|---|---|
| 11–12 | Self-log criterion + descent forest (§11); recursion fixpoint to master supply; square-target parity (§16) |
| 13 | `3·A(5)⊆A(125)` sole positive transfer; norm-form restrictions; homogeneity rigidity (§16) |
| 14 | Coherent pools capped at size 3; signed-pair `c(c∓1)` confinement (§9) |
| 15 | Nested-step criterion (§10); `HDPrimeHalf` bridge, divergence+error split (§15) |
| 16 | Tower search max depth 1 (§10); base-2 bridge twins (§§1,17.4) |
| 17–18 | Zsigmondy fixed-`t` refutation, type A/B census (§12); divergence packaging (§17.2) |
| 19–20 | abc bridge + scope correction (§15); base-2 primorial refutation (§3); fixed-AP/small-order (§§7–8); reciprocal reduction (§17.2) |
| 21 | Per-prime barrier + Parseval `√main` (§§1–2); signed repair (§14); Bang classes (§12) |
| 22 | Signed hypothesis named; `ν≡0` countermodel; truncated-`ν` inconclusiveness (§14) |
| 23–24 | HT-AD formalized; AvgChar equivalence; `err=o` strictly stronger (§§2,17.3) |
| 25 | MV repackaging; MV-L2 heuristic-false, not formalized (§5) |
| 26 | LSQ formalized; `W/W̄` conflation + CS barrier (§4) |
| 27–28 | BMHyp heuristic-false; BMResp hierarchy + `M=0/M=1` calibrations; `(k,M)`-bias (§§6,17.5) |
| 29 | Q-side identity proved, direct proof blocked (§13); pools/self-log censuses (§§9,11); direct HT-AD computation inconclusive (§14) |

## Appendix B. What is NOT proved in this document

- Erdős 479 for any `k`; `AbcConjecture`/`AbcPow10`; divergence of
  `Σ_{P_k}1/p`; HT-AD/AvgCharHyp/MVHyp/QSHyp in any form;
  `BMRespHyp(M)` at any `M`; eventual `ω₂≥1` for general `k`;
  `LSQHyp`; `SelfLogSupply`.
- Falsity of `BMHyp`, averaged `err≤main/2`, or MV-L2 *for actual
  data* (all are heuristic-false labels, §0.2; rigorous falsity would
  need lower bounds — private mass, exceptional main weight — of the
  same difficulty as the original inputs).
- Nonexistence of coherent sets of size `≥4`, towers of depth `≥2` for
  *some* `k`, self-log supply, or a fixed AP inside `P_k` for *all*
  moduli (finite searches + structural heuristics only, §§7–11).
- Any claim that abstract countermodels (LSQ `ν≡0`, BM strictness,
  split-QSHyp) are realizable by actual `4^p−k` data; their force is
  logical: no derivation from the stated inputs alone exists.

---

# Phase 41 — Boundary Update: Phases 31–40 (Routes 17–26)

**Survey update (S2).** Appendix to `research/phase30/PHASE30_BOUNDARY_MAP.md`
(routes 1–16, Phases ≤30): ten routes from Phases 31–40 with Lean module,
exact status, obstruction, hypothesis. Erdős 479 remains **OPEN**; every
"complete chain" is conditional on §11. No Lean edited. Names verified by
grep in `ProofGen/Erdos479/*.lean`; evidence in
`research/phaseXX/PHASEXX_FINAL_REPORT.md` + `*_RECURSION_LEDGER.md`
(per-phase `lake build` exit 0, standard axioms, is that phase's record).

Notation: Phase 30 §0.1 stands. Add: dyadic blocks `B_j`; moving split at
`X/4`; index `j_p=(p−1)/d_p`; `ω'_p`, `ν^{all}_p`, `m_p=2^{ω'_p}/φ_p`
(Phase 38). Labels: PROVED-LEAN conditional chain / equivalence,
HEURISTIC-FALSE, COMPUTED-EMPTY in box, BLOCKED, OPEN hypothesis.

| Route | Phase/module | Hypothesis | Status |
|---|---|---|---|
| 17 Dyadic uniformity | 31 `Phase31Dyadic.lean` | `UniDyadicHypFour/Two` | Chain proved; rate HEURISTIC-FALSE |
| 18 Moving-threshold top | 32 `Phase32TopBlock.lean` | `TopBlockHyp*`, `SmallMovingBoundHyp*` | Chain proved; CS HEURISTIC-FALSE |
| 19 Adjoin iteration | 33 `Phase33Adjoin.lean` | `AdjoinableHyp/AboveHyp` | Chain proved; step 1 COMPUTED-EMPTY |
| 20 Top-character Chebotarev | 34 `Phase34TopChar.lean` | `UTCHypFour/Two` | ≡TopBlock PROVED; BLOCKED every θ |
| 21 `t_p=1` regime | 35 `Phase35TopT1.lean` | `UTCHyp1Four/Two` | ≡UTCHyp PROVED; CS dead |
| 22 Carmichael composite | 36 `Phase36Comp.lean` | `CompSupplyHypFour` | Chain proved; COMPUTED-EMPTY 0/6716 |
| 23 Sharp composite | 37 `Phase37Sharp.lean` | `SharpCompSupplyHypFour` | Chain proved; COMPUTED-EMPTY 0/6716 |
| 24 Divisor equidistribution | 38 `Phase38DivEquid.lean` | `DivEquidHypFour` | Hits-only proved; HT-AD-strength OPEN |
| 25 Density ⟹ divergence | 39 `Phase39Density.lean` | `DensityHypFour` | Chain proved; GRH-plausible OPEN |
| 26 `j=2` sector | 40 `Phase40Sector.lean` | `SectorDensityHypFour` | Chain proved; GRH mid-ℓ only OPEN |

## 1. Route 17 — Dyadic uniformity (Phase 31)

| Claim | Lean | Status |
|---|---|---|
| Per-block `o(Main)` free; uniform rate ⟹ HT-AD | `nuSumFour_sub_mainFour_eq_sum_dyadic:80`; `exactOrdHypFour_of_tendsto_mainFour:129`; `UniDyadicHypFour:218`; `HTADFour_of_UniDyadicHyp:231` (`Phase31Dyadic.lean`) | Chain PROVED-LEAN; rate HEURISTIC-FALSE |

**Obstruction.** Split over `≤log₂X+2` blocks and fixed-`d` finiteness
(`p∣4^d−1⇒p≤4^d`, eventually constant) are proved, but `UniDyadicHyp`
(uniform `‖B_j‖·(log₂X+2)≤ε·Main ∀j`) fails in every regime: fixed-`j`
blocks `→C_j≠0` (computed `−1/2,−3/4`) vs `ε·M*`; intermediate/top
blocks fluctuate `Θ(1)` vs `ε·Θ(1)` at `Main≍log X`. Truncated
`max|B_j|/Main_Q=0.145/0.468/0.154` (`k=36/18/10`), `Σ|B_j|/Main_Q≤1.88`
not `→0` (ν frozen artefact). Per-block `o(Main)` plausible.
**Hypothesis `UniDyadicHypFour/Two`: OPEN, strictly stronger than HT-AD.**

## 2. Route 18 — Moving-threshold top block (Phase 32)

| Claim | Lean | Status |
|---|---|---|
| CS handles small part; top+small ⟹ HT-AD | `smallMovingSum*_sq_le`; `SmallMovingBoundHypFour:123`; `TopBlockHypFour:201`; `HTAD*_of_top_small:210` (`Phase32TopBlock.lean`) | Chain PROVED-LEAN; CS HEURISTIC-FALSE |

**Obstruction.** (i) CS misses by `~10⁶`: diagonal `pairs≥ω` gives
`card_small∈[11614,19399]` (`k=36,X=10⁶`), `C_lb=8.48×10⁷` vs
`Main_Q²≈27` (ratio `3.1×10⁶`); rescue needs `Main≥9208` (`1769×`).
Even ideal CS overshoots `84–91×` at `10⁷`. `small=o` plausible via
cancellation, unprovable by CS. (ii) Top forces `t_p=1`
(`d_p=(p−1)/2`): `35–41%` of count, only `2.2–3.7%` μ-mass; heuristically
true (`√MainMu_top/MainMu≈0.04`) but singleton fibres (`e_q>X`), BLOCKED.
Logic: `(small∧top)⟺(HT-AD∧small)⟺(HT-AD∧top)`.
**Hypotheses: `TopBlockHyp*` OPEN/BLOCKED; `SmallMovingBoundHyp*` OPEN,
HEURISTIC-FALSE as CS form.**

## 3. Route 19 — Adjoin iteration (Phase 33)

| Claim | Lean | Status |
|---|---|---|
| Seed + adjoinability ⟹ infinite, no analysis | `AdjoinableHyp:39`; `AdjoinableAboveHyp:44`; `solutionSet_infinite_of_adjoinableHyp:76` (`Phase33Adjoin.lean`) | Chain PROVED-LEAN; step 1 COMPUTED-EMPTY |

**Obstruction.** **Every chain length 0**: `12/12` seeds in `A(k)`,
step 1 at `p≤10⁷` finds 49 prime divisors of `2^n−k`, 25 divide `n`,
47 fail `k^p≡k (mod n)`, only 2 pass (both `p=5=n`, excluded). Exact
criterion `k^p≡k⟺ord_{oddPart n}(k)∣p−1` (50k triples verified);
`D_n=7,287,800` at `(27,174934013)`. Global `AdjoinableHyp` **false**
for `36,6,−3,27`; `AboveHyp` provable only in solved `±2^m` Bang
classes, heuristic-false conditional on infinitude
(`E≈ω(2^n−k)/φ(D_n)→0`). (`k=27` seed-5 premise repaired to
`174934013`.) Interval rescue BLOCKED (error/main `→∞ ∀θ`).
**Hypotheses: global REFUTED (tested k); `AboveHyp` OPEN/heuristic-false.**

## 4. Route 20 — Top-character `UTCHyp` (Phase 34)

| Claim | Lean | Status |
|---|---|---|
| Uniform Chebotarev supplies top block | `TopCharSumFour:84`; `UTCHypFour:116`; `TopBlockHypFour_of_UTCHypFour:126` (`Phase34TopChar.lean`) | Equivalence PROVED-LEAN; route BLOCKED every θ |

**Obstruction.** `t_p=1` + cast identity proved; `UTCHyp⟺TopBlockHyp`
proved, zero weakening. Chebotarev in `L_ℓ=ℚ(ζ_{2ℓ},4^{1/ℓ})`
(degree `ℓ(ℓ−1)`): error/main `≍X^{2θ−1/2}(logX)²` optimistic
(`X^{3θ−1/2}` realistic) at `ℓ=X^θ` — needs `θ<1/4` (`<1/6` realistic),
tail needs `θ>1/2`: **no window**. Top needs `ℓ` to `X/2`: ratio
`≍X^{3/2}`, summed error `≍X^{5/2}≫X/logX` (`≈1.9×10⁹` at `10⁶`).
**Hypothesis `UTCHypFour/Two`: OPEN, proved-equivalent to `TopBlockHyp`.**

## 5. Route 21 — `t_p=1` form `UTCHyp1` (Phase 35)

| Claim | Lean | Status |
|---|---|---|
| `t_p=1`-filtered sum is weaker input | `filter_top_eq_t1Four:35`; `UTCHyp1Four:83`; `UTCHypFour_of_UTCHyp1Four:93`; `UTCHyp1Four_iff_UTCHypFour:174` (`Phase35TopT1.lean`) | Equivalence PROVED-LEAN; CS dead |

**Obstruction.** Filter `{2·ord=p−1∧X<4·ord}` exact (0 mismatches
brute-force) but `UTCHyp1⟺UTCHyp⟺TopBlockHyp` proved — no weakening.
Top CS: `√(N_top·Σpairs_top)/Main_Q=1443/1514/1518` (`k=36/18/10`
corner), growing, `≥6` at `X=10³`; rescue needs
`Main_true≥7513/2250/2871` (`~10³×`). Kills strategy, not hypothesis.
Chebotarev still BLOCKED at `θ=1` (`θ<1/6` vs `θ>1/2`).
**Hypothesis `UTCHyp1Four/Two`: OPEN, proved-equivalent.**

## 6. Route 22 — Carmichael composite supply (Phase 36)

| Claim | Lean | Status |
|---|---|---|
| Composite Korselt hits supply `A k` | `mem_A_of_compHit`; `CompSupplyHypFour:62`; `solutionSet_infinite_of_CompSupplyHypFour:67` (`Phase36Comp.lean`) | Chain PROVED-LEAN; COMPUTED-EMPTY |

**Obstruction.** `ν^comp_Q≡0` (`X≤10⁶,Q≤10⁷`, `k=36/18/10/6`): **0/6716**
squarefree subsets Carmichael (1113 size `≥3`; 6 mod-only vs `≈7.5`
heuristic) — Korselt `r−1∣M−1` binding (size-2 impossible; novelty is
`|supp M|≥3`). `0` new `p` beyond 5 prime hits. Heuristic
`Σν^comp~C_kS(X)~loglogX≪Main~logX`; probe `p≤500`: `0/389`
sharp-compound. Paley–Zygmund = HT-AD-strength moments.
**Hypothesis `CompSupplyHypFour`: OPEN (divisor-equidistribution strength).**

## 7. Route 23 — Sharp composite supply (Phase 37)

| Claim | Lean | Status |
|---|---|---|
| Exact ord-Korselt filter allows hits Carmichael missed | `SharpCompSupplyHypFour:68`; `sharpCompSupplyHypFour_of_compSupplyHypFour:73`; `solutionSet_infinite_of_SharpCompSupplyHypFour:82` (`Phase37Sharp.lean`) | Chain PROVED-LEAN; COMPUTED-EMPTY |

**Obstruction.** Relaxation exact (`CompositeSharp⟺ord_{r^e}(k)∣M−1`;
`Carmichael⊆sharp` proved) yet **0/6716** satisfy even sharpness in
same box (6 mod-only, 0 new `p`) — bottleneck upstream of mod filter.
Dual pools `f≤600`: `C_k^{(600)}=0 ∀k` (all sharp subsets
CRT-incompatible); random-compat `C₃₆~10⁻²`, `C₁₈,C₆~10⁻³`,
`C₁₀≪10⁻³` possibly 0; expected `≲0.03` by `10⁶`. (Small-box hits
exist outside box, e.g. `k=34,p=5,M=33` — box-relative only.)
**Hypothesis `SharpCompSupplyHypFour`: OPEN, HT-AD-strength (M1),
strictly weaker than `CompSupplyHypFour`.**

## 8. Route 24 — Divisor equidistribution (Phase 38)

| Claim | Lean | Status |
|---|---|---|
| Divisor hits i.o. via signed equidistribution | `DivEquidHypFour:59`; `tendsto_divMainFour_of_eventually_omega:98`; `…_of_tendsto_sumInvPrime:216`; `exists_gt_of_DivEquid:184` (`Phase38DivEquid.lean`) | Derivation PROVED-LEAN (hits only) |

**Obstruction.** `divMain→∞` from `Σ1/p` **alone** proved
(`2^{ω'}≥1`); `DivEquidHyp⇒ν^{all}_p>0` i.o. proved — but yields **no
`A(k)` element** (hits `M=1`/even/non-sharp; sharp fraction
`≈C_k/2^{ω'}→0`; census `p≤500`: `Σν^{all}=39`, 8 values `>0` sharp 0).
Theory (`PHASE38_DIVEQUID_THEORY.md`): exact
`ν^{all}=2^{ω'}/φ+φ⁻¹Σ_{χ≠1}χ(a⁻¹)∏(1+χ(q))`; **RMS²≈m_p not
m_p+m_p²**; `ω'~log p⇒Σm_p` polynomial (`≫(logX)³`). No applicable
theorem (sieve/BV/GRH/Chebotarev/Erdős–Kac structurally inapplicable —
modulus tied to `p`). Census `Σν/ΣE=0.833` pooled.
**Hypothesis `DivEquidHypFour`: OPEN, HT-AD-strength, independent.**

## 9. Route 25 — Density ⟹ divergence (Phase 39)

| Claim | Lean | Status |
|---|---|---|
| Positive lower density ⟹ `Σ1/p=∞`, no AP uniformity | `DensityHypFour:33`; `tendsto_sumInvPrimeFour_of_DensityHyp:113` (`Phase39Density.lean`) | Chain PROVED-LEAN; hypothesis OPEN |

**Obstruction.** Blocks `R>16/c` + PNT bounds proved. Hypothesis is
GRH-strength: **fixed-`d` sectors finite** (`p∣Φ_d(4)`, `δ_{k,d}=0∀d`)
— mass lives at bounded **index** `j=(p−1)/d` (`j=2`:75–89%). Hooley
fixed-index + GRH-Chebotarev plausible; unconditional tail OPEN.
`δ̂_k=0.455/0.216/0.228/0.228/0.228` vs empirical
`0.398/0.195/0.218/0.222/0.216` (`10⁶`, stable `±0.0027`); witness
`c=1/10`. **Hypothesis `DensityHypFour`: OPEN (GRH-conditional plausible).**

## 10. Route 26 — `j=2` sector density (Phase 40)

| Claim | Lean | Status |
|---|---|---|
| Sector density ⟹ Density ⟹ divergence | `sectorTwoFour:36`; `SectorDensityHypFour:48`; `DensityHypFour_of_SectorDensityHypFour:70`; `tendsto_sumInvPrimeFour_of_SectorDensityHypFour:78` (`Phase40Sector.lean`) | Chain PROVED-LEAN; GRH mid-ℓ only |

**Obstruction.** Model `δ̂_{k,2}=0.340/0.147/0.188/0.198/0.184` matches
empirical `≤0.3%`; exact census to `10⁷` ratio `≥0.147`. **GRH needed
at one step**: `ℓ≤y₀` + `ℓ>√X logX` unconditional; intermediate
`y₀<ℓ≲√X logX` needs averaged `≪π(X)/ℓ²` Chebotarev for `K_ℓ`
(deg `≍ℓ³`) to `ℓ≍√X` (BT only `≪π/ℓ`; LO only `ℓ≤(logX)^c`).
Double Möbius required (single sum overcounts; `k=36,p=5`).
Mathlib Chebotarev **absent** (0 hits v4.36.0).
**Hypothesis `SectorDensityHypFour`: OPEN, strictly stronger a priori.**

## 11. Updated frontier + closing summary table

Phases 31–40 proved no open input; newly dead strategies: uniform
dyadic rate, CS (small/top), uniform Chebotarev every θ, global
adjoinability. §17.2 divergence now encapsulated by `DensityHyp`/
`SectorDensityHyp` (proved derivations, GRH-open hypotheses). HT-AD
gained proved-equivalent refinements only. Composite/sharp/divisor
channels landed at HT-AD-strength (routes 22–24).

| Hypothesis | Buys (proved) | Status / relation |
|---|---|---|
| `AbcConjecture`/`AbcPow10` (`Phase20AbcBridge:41`; `Phase19ABC:40`) | Eventual `ω₄≥1` only | Independent OPEN; `AbcPow10` is consumed form |
| `Σ_{P_k}1/p→∞` (shape, both tracks) | `+ω≥1⇒Main→∞` | OPEN Chebotarev-strength; independent |
| `DensityHypFour` (`Phase39Density:33`) | `⇒Σ1/p→∞`; `⇒divMain→∞` | OPEN GRH-plausible; encapsulates row above |
| `SectorDensityHypFour` (`Phase40Sector:48`) | `⇒Density` (same c) `⇒Σ1/p` | OPEN; GRH mid-ℓ only; strictly stronger a priori |
| Eventual `ω₂≥1` (shape) | `+`divergence`⇒Main₂→∞` | OPEN general k; proved only Bang `±2^m` (solved) |
| `HTAD*≡AvgChar≡MVHyp≡QSHyp` | `+Main→∞⇒Infinite` (weakest rung) | OPEN; **proved-equivalent** (Lean ↔) |
| `TopBlockHyp*`+`SmallMovingBoundHyp*` (`Phase32:201,123`) | Jointly `⇒HT-AD` | OPEN; jointly ≡ (paper logic); CS form false |
| `UTCHyp*≡UTCHyp1*` (`Phase34:116`; `Phase35:83`) | `⇒TopBlockHyp` | OPEN; **proved-equivalent** to TopBlock/each other |
| `UniDyadicHyp*` (`Phase31:218`) | `⇒HT-AD` | OPEN heuristic-false; strictly stronger |
| `BMRespHyp(M≥3)` (`Phase28:42`) | `⇒HT-AD` | OPEN generic-(k,M) only; strictly stronger; M=1≡HT-AD |
| `DivEquidHypFour` (`Phase38:59`) | `⇒`divisor hits i.o., **not** Infinite | OPEN HT-AD-strength; **independent** |
| `SharpCompSupplyHypFour` (`Phase37:68`) | `⇒Infinite` directly | OPEN; 0/6716, `C_k=0`; implied by Comp row |
| `CompSupplyHypFour` (`Phase36:62`) | `⇒Sharp⇒Infinite` | OPEN; 0/6716 Korselt; strictly stronger than Sharp |

**Equivalent vs independent:** proved `↔`: HT-AD class, `BMResp(1)`,
`UTCHyp1↔UTCHyp↔TopBlock` (mod small-part conjunct). Proved `⇒` only:
`UniDyadic⇒HT-AD`, `BMResp(≥2)⇒HT-AD`, `Sector⇒Density⇒Σ1/p`,
`Comp⇒Sharp`, `abc⇒AbcPow10⇒ω₄≥1`. Independent: abc, divergence/
density/sector, eventual `ω₂`, HT-AD class, `DivEquidHyp`,
`SharpCompSupplyHyp`. Each chain still needs divergence +
cancellation/supply + non-smoothness; no row discharges another.

## Appendix. Provenance

| Phase | Durable content |
|---|---|
| 31 | Partition+per-d proved; uniform rate false (§1) |
| 32 | Moving split proved; CS dead 3.1×10⁶, top blocked (§2) |
| 33 | Adjoin proved; chains 0, `k^p` obstruction (§3) |
| 34 | `UTCHyp≡TopBlock`; Chebotarev no-window (§4) |
| 35 | `UTCHyp1≡UTCHyp`; top CS 1443/1514/1518 (§5) |
| 36 | Composite proved; 0/6716 Korselt (§6) |
| 37 | Sharp proved; 0/6716, `C_k^{(600)}=0` (§7) |
| 38 | `divMain` from `Σ1/p`; `RMS²≈m_p`, no theorem (§8) |
| 39 | `Density⇒Σ1/p` (`R>16/c`); fixed-d finite (§9) |
| 40 | `Sector⇒Density`; GRH mid-ℓ, no Mathlib Chebotarev (§10) |

**Not proved here:** Erdős 479 any k; any §11 hypothesis; falsity
for actual data of `UniDyadicHyp`/`TopBlockHyp`/`DivEquidHyp`/
`AboveHyp`/composite supply beyond boxes; any `↔` among independent
rows; `A(k)` infinitude from unsharp divisor hits.
