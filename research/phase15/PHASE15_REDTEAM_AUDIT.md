# Phase 15 — Red-Team Referee Audit (S5)

**Scope.** Adversarial audit of (1) `ProofGen/Erdos479/Phase13FactorizedTarget.lean`
and `Phase14CoherentPool.lean`, (2) `research/phase13/PHASE13_K_NEG_THREE_CENSUS.md`
and `research/phase14/PHASE14_COHERENT_POOL.md`, and (3) the proposed Phase 15
odd-supply equivalence in `ProofGen/Erdos479/Phase15OddSupply.lean`
(`admissibleTwoPrimes`, `ReciprocalTwoPrimeSupply` vs `TrackFPairHypothesis`,
`TrackFAnalyticDynamics.lean:177-179`).

**Method.** Every public statement was read against its docstring, with special
attention to hidden hypotheses, vacuity, and `ℕ`-truncated subtraction
(`4^p-5`, `4^p-c^2`, `2^p-c`, `M-1`, `p-1`). Targeted Python edge-case checks
were re-run independently (temporary scripts, not committed; this file is the
only deliverable). No Lean file was edited and `lake build` was **not** run, per
assignment; Lean verdicts below are statement/proof-text inspections, not a
re-compilation claim.

**Verdict key.** `CONFIRMED` = statement and prose match, checks pass ·
`SCOPE ERROR` = Lean statement true, but prose/interpretation drops a
hypothesis or regime · `UNSUPPORTED` = not established by the cited artifact ·
`FALSE` = counterexample exists for the claim as read · `CIRCULAR` = assumes
its conclusion.

## Executive summary

- **44 verdict rows: 34 CONFIRMED, 5 SCOPE ERROR, 4 UNSUPPORTED, 1 FALSE, 0 CIRCULAR.**
- No Lean *statement* in Phase 13/14 was found false as formalized. The single
  FALSE verdict is a prose reading (the ℤ-factor identity for the host-factor
  criterion in the truncated regime), not the `ℕ` statement.
- **Most serious finding (TOP-1):** `prime_dvd_two_pow_sub_or_add_of_dvd_four_pow_sub_sq`
  (Phase13:353-367) is true only as a truncated-`ℕ` statement. In the regime
  `c > 2^p` its first disjunct `q ∣ 2^p - c` is `q ∣ 0`, hence vacuous, while
  the integer reading "`q` divides a factor `2^p∓c` of `4^p-c^2`" is **false**
  (counterexample `p=1, c=5, q=11`). Any downstream square-target argument that
  cites it as integer factor divisibility without the guard `c ≤ 2^p` can
  silently collapse. Fix: add hypothesis `c ≤ 2^p` (or restate over `ℤ`), and
  warn in the docstring that the `ℕ` version is vacuous for `c > 2^p`.
- Closest second: the Phase 15 equivalence is correct **only with**
  `hk2 : ∀ i, k ≠ 2^i` (present in the theorem, Phase15:209-211). Dropping it
  breaks the smaller/larger-prime bound at `2^q-k=0` (e.g. `k=4, q=2` and
  `k=8, q=3`, where `TrackFPairHypothesis` holds trivially). The current proof
  handles this (`+4` in `B1`, Phase15:215, and the explicit `q=2` exclusion,
  Phase15:237-262); a naive copy of the Phase 9 pattern would not.

## 1. Phase 13 Lean (`Phase13FactorizedTarget.lean`) — theorem by theorem

| # | Claim | Verdict | Evidence |
|---|---|---|---|
| P13-1 | `compositeSharp_of_squarefree_carmichael` (:32): odd squarefree `M`, `r-1∣M-1` ∀ prime `r∣M` ⟹ `CompositeSharp p M`, ∀`p` | CONFIRMED | Proof forces `e=1` from squarefree, `r≠2` from oddness, then `ord_r(4)∣r-1∣M-1∣p(M-1)`. Python brute: all odd squarefree Carmichael `M≤300`, `p≤20`, 0 mismatches. Scope note: `M=1` satisfies hypotheses vacuously and the conclusion is vacuous (`r^e∣1`, `e≥1`, impossible) — true, but users must not read existence into it. `M-1` truncated is harmless here because `M` odd `>0` in every non-vacuous case. |
| P13-2 | `carmichael_divisor_mem_A` (:69): even `k`, prime `p>2`, `1<M` odd, `Coprime p M`, squarefree Carmichael `M∣4^p-k`, `M≡a (mod ord_p 4)`, `4^a≡k` ⟹ `2pM∈A k` | CONFIRMED | Delegates to `composite_spectrum_mem_A` (Phase11:180) with argument order verified; sharpness discharged by P13-1. The `Coprime p M` hypothesis is load-bearing (see §3, `p=M=5` counterexample in the base-2 analogue). `a=0` (`k≡1 mod p`) is allowed and handled by the spectrum criterion. |
| P13-3 | `three_mul_mem_A_125_of_mem_A_five` (:87): `t∈A 5 ⟹ 3t∈A 125` | CONFIRMED | Branch `3∣t` uses LTE transfer (`odd_prime_pow_transfer_mem_A`, SubclassClassification:1196, `r=1`); branch `3∤t` uses Fermat-on-base transfer, with `3∣2^t-5` from `t` odd (`odd_of_mem_A_of_odd`). Python: `t∈A(5), t<5000` are `[1,3]`, both map into `A(125)`; `t=1` edge works. Prose (:80-86) matches exactly. |
| P13-4 | `A_125_infinite_of_A_five_infinite` (:109) | CONFIRMED | Injectivity of `t↦3t` + P13-3. Strictly conditional; prose says so. Does not prove `(A 5).Infinite`. |
| P13-5 | `eq_zero_of_infinite_prime_dvd` (:123): infinitely many primes divide `x∈ℤ` ⟹ `x=0` | CONFIRMED | Prime divisors of nonzero `x` lie in finite `natAbs.primeFactors`. No subtraction edge. |
| P13-6 | `eq_two_pow_of_infinite_prime_dvd_sub` (:140): infinitely many `p∣k-2^A` ⟹ `k=2^A` | CONFIRMED | Direct from P13-5. Scope: `A` is a fixed `ℕ`; prose (:137-139) correctly limits the moral to mechanisms with constant target exponent. |
| P13-7 | `not_isSquare_two_of_mod_eight` (:149): `p%8=3∨5 ⟹ ¬IsSquare (2:ZMod p)` | CONFIRMED | Via `ZMod.exists_sq_eq_two_iff`. Python: no prime `<200` with `p≡3,5 (8)` has `2` a QR. |
| P13-8 | `even_of_two_pow_eq_sq_of_not_isSquare` (:162): `¬IsSquare 2`, `c≢0`, `2^a≡c^2` ⟹ `Even a` | CONFIRMED | `2^{p/2}=-1` (Euler criterion excludes `1`); raising to `p/2` gives `(-1)^a=1`. `hc0` is needed for `c^{p-1}=1`; `p` odd used via `2*(p/2)=p-1`. No hidden `a>0` needed (`a=0` is even). |
| P13-9 | `not_selfLog_of_mod_eight` (:209): `p≡3,5(8)`, `a` prime `>2`, `2^a≡c^2` ⟹ `False` | CONFIRMED | P13-8 vs oddness of prime `a>2`. Stronger than prose: no `a<ord_p(2)` needed. Correctly scoped to residue classes `3,5 mod 8` only. |
| P13-10 | `mod_three_eq_one_of_prime_dvd_four_pow_add_three` (:229): prime `q≠2,3`, `q∣4^p+3` ⟹ `q%3=1` | CONFIRMED | Eisenstein `y=(2^p-1)/2`, `y^2+y+1=0`, `ord(y)=3`. No subtraction. (Both `q≠2` and `q≠3` are in fact redundant — `4^p+3` is odd and `≡1 mod 3` — but harmless.) Python brute `p<15`: no exceptions. |
| P13-11 | `mod_five_eq_one_or_four_of_prime_dvd_four_pow_sub_five` (:296): `2≤p`, prime `q≠2,5`, `q∣4^p-5` ⟹ `q%5∈{1,4}` | CONFIRMED | The `2≤p` hypothesis is **essential and correctly documented** (:294-295): for `p=0,1`, `4^p-5` is `0` in `ℕ` (truncated), every `q` divides it, and e.g. `q=3` (`3%5=3`) is a counterexample without it — reproduced in Python. With `2≤p`, `5≤4^p` justifies `Nat.cast_sub` (:301-307); Legendre reciprocity at `5` (`5≡1 mod 4`) is applied in the correct direction. Python: no violations for `2≤p<25`. Warning for downstream users: this is `ℕ`-divisibility into the truncated difference; do not quote it for `p<2` over `ℤ`. |
| P13-12 | `prime_dvd_two_pow_sub_or_add_of_dvd_four_pow_sub_sq` (:356), Lean `ℕ` statement: prime `q∣4^p-c^2` ⟹ `q∣2^p-c ∨ q∣2^p+c` | CONFIRMED | As formalized (all operations in `ℕ`) it is true: `Nat.sq_sub_sq` gives the truncated identity, verified in Python for `p≤6, c≤30` (identity and implication, 0 failures). In the regime `c>2^p` both sides are `0` and the first disjunct is vacuous — see next row. |
| P13-12b | Same theorem read over `ℤ`: "`q` divides one of the integer factors `2^p-c`, `2^p+c` of `4^p-c^2`" (docstring :353-355) | FALSE | Counterexample `p=1, c=5, q=11`: `4^1-5^2=-21`, neither `-3` nor `7` is divisible by `11` (Python-verified), yet the `ℕ` hypothesis `11∣0` and conclusion `11∣(2-5 truncated =0)` hold trivially. The docstring's equation `(2^p-c)(2^p+c)=4^p-c^2` is an integer identity, but the divisibility concluded is truncated-`ℕ` divisibility. **This is TOP-1.** Fix: guard `c ≤ 2^p` or restate over `ℤ`. Intended applications with fixed `c` and large `p` are safe once `2^p≥c`, but the guard must be explicit. |
| P13-13 | `NetworkSupply` def (:374) | CONFIRMED | Matches prose: `1≤c`, `S` odd primes, `B<2^c·∏S`, `(2^c:ℤ)∣k`, per-prime condition with exponent `2^{c-1}·∏(S∖p)`. `c-1` is genuine (`c≥1`). `S=∅` is allowed by the def but then `2^c∣k` for arbitrarily large `c` forces `k=0` — no false infinitude (next row). |
| P13-14 | `networkSupply_implies_infinite` (:383) | CONFIRMED | Evenness of `k` derived from `2∣2^c∣k` (`c≥1`); witness membership via the anchored-network iff. `k=0` edge is fine (`Even 0`). |
| P13-15 | `networkSupply_implies_solutionSet_infinite` (:397), `k≠1` | CONFIRMED | `solutionSet_eq_A hk1` rewrite only. |
| P13-16 | `trackF_composite_mem_A` (:410): prime `p`, `0<M`, `Coprime p M`, `p∣2^M-k`, `M∣2^p-k`, `ord_M(2)∣p(M-1)` ⟹ `pM∈A k` | CONFIRMED | CRT via coprimality, Fermat at `p`, exponent split `pM=p+p(M-1)` (valid since `M≥1`; `M=1` works and gives `p∈A k`). `0<M` is essential (at `M=0`, `ZMod 0`/`orderOf` degenerates and `pM=0∉A k`). Coprimality is essential: Python found 31 hypothesis-satisfying non-coprime triples with `pM∉A k` in a small box, vs 0 violations in the coprime branch (116 hypothesis-satisfying triples tested in total); canonical case `p=M=5,k=-3` in §3. Hidden strength worth noting: if `gcd(2,M)≠1` with `M>1`, `orderOf (2:ZMod M)=0` in Lean, and `0∣p(M-1)` is impossible, so sharpness itself excludes even `M>1` when `p` is odd. Prose (:404-409) matches, including the coprimality warning. |

## 2. Phase 14 Lean (`Phase14CoherentPool.lean`) — theorem by theorem

| # | Claim | Verdict | Evidence |
|---|---|---|---|
| P14-1 | `coherent_pool_mem_A` (:60): `S` odd primes, `p-1∣L` ∀`p∈S`, `2^E≡k (mod p)` on `S`, `∏S≡E (mod L)` ⟹ `∏S∈A k` | CONFIRMED | `ord_p(2)∣p-1∣L` transports the congruence; distinct primes combine by coprime induction (`phase14_prod_dvd_of_forall_prime_dvd`). Edges: `S=∅` gives `1∈A k` (true); `L=0` forces `∏S=E` as naturals (`Nat.ModEq 0` is equality) and the proof's `Nat.mod_mod_of_dvd` step remains valid. Python brute over subsets of primes `≤13`, `-5≤k≤20`, `E≤12`, `L=lcm(p-1)`: 431 coherent hits, 0 failures. Header prose (:11-13) matches. |
| P14-2 | `finite_pool_of_ne_two_pow` (:100): `k≠2^E` ⟹ `{p prime : p∣2^E-k}` finite | CONFIRMED | Contrapositive of P13-6 with correct sign flip `2^E-k ↦ k-2^E` (:103-108). The converse (pool `=∀p` when `k=2^E`, since `p∣0`) is true but not formalized; the docstring's "equivalently" (:98-99) is the contrapositive, which is legitimate. |
| P14-3 | `dvd_c_mul_c_sub_one_of_mem_sq` (:112): `2^p≡c (mod q)`, `pq∈A(c^2)` ⟹ `q∣c(c-1)` | CONFIRMED | `(2^p)^q=c^q=c` in `ZMod q` (Fermat), so `c^2=c`. Hypotheses `_hp`, `_hpq : p≠q` are unused (underscore-named) — the theorem is *stronger* than its header prose (:17-19), not weaker. Python brute `c≤20`, `p,q<30`: no violations. |
| P14-4 | `dvd_c_mul_c_add_one_of_mem_sq` (:135): `q≠2`, `2^p≡-c (mod q)`, `pq∈A(c^2)` ⟹ `q∣c(c+1)` | CONFIRMED | `(-c)^q=-c` needs `q` odd, hence `hq2`. Note `q≠2` is proof-essential but not truth-essential: at `q=2` the conclusion `2∣c(c+1)` holds for every `c` (consecutive product even; Python-verified). `_hp`, `_hpq` again unused. Sign orientation `± ↦ c(c∓1)` is correct in both rows. |

## 3. Phase 13 census markdown (`PHASE13_K_NEG_THREE_CENSUS.md`)

| # | Claim | Verdict | Evidence |
|---|---|---|---|
| C13-1 | Table and summary (:19-34): 29 primes, 11 admissible, 10 reps, 6 sharp, 6 validated, 0 inconsistencies, max validated `n` 19 bits | CONFIRMED | Independent parse of the JSON: contingency `(sharp,exact)` = `(T,T):6, (F,F):2, (None,F):2`; factor products re-verified `=2^p+3` for all 29 stats; divisor/rep counts and `pow(2,pM,pM)=-3 mod pM` re-verified; 0 sharp-but-not-exact. True max `bit_length(pM)=19`, attained at both `(p,M)=(59,5531)` and `(101,3919)` — the md cites only the former (incomplete, not false). The script's summary formula `M_bits+p_bits` (script:230-231) happens to give the correct 19 here but can overstate `bit_length(pM)` by 1 in general. |
| C13-2 | Coprimality correction: first run's `p=M=5` "inconsistency" is explained by missing `gcd(p,M)=1`; such cases now `unknown`, not sharp (:41-45) | CONFIRMED | Reproduced exactly: `p=M=5`, `k=-3`: `5∣2^5+3=35`, `ord_5(2)=4∣20`, `5≡1 (mod 4)`, yet `25∉A(-3)` (`2^25 mod 25 = 7 ≠ 22`). This is precisely the `Nat.Coprime p M` hypothesis of `trackF_composite_mem_A` (P13-16) and Phase 10 Thm C. Refinement of the md's diagnosis: `ord_25(2)=20∣20`, so the mod-25 *exponent* step would work — the failure is that `p∣·` and `M∣·` are the same modulus `5`, so CRT cannot produce mod `25`, and already `2^5≡7≠-3 (mod 25)`. The md's one-line diagnosis (:42-44) is directionally right but imprecise here. |
| C13-3 | "The sharpness criterion is exact where computable" (:38-40) | SCOPE ERROR | The data support exactness only on the 8 computable records, after excluding 2 `unknown`s (one coprime-ineligible, one `r>10^6` cap — `p=53, M=137967362407`, exact = False). Two scope problems: (i) the tested sharpness is the **base-2** condition `ord_{r^e}(2)∣p(M-1)` for the odd `TrackF` criterion, **not** Lean's `CompositeSharp` (base 4, for `2pM∈A k`); the md's hedge "CompositeSharp-style" (:38) is easy to misread as the Phase 10 predicate. (ii) One of the 6 sharp/validated reps is the trivial `M=1` at `p=5` (script: `sharp_odd` on empty factorisation returns `True`), i.e. a prime solution `n=p`, not composite growth. The md does hedge ("finite consistency check, not a proof", :40), which keeps this at SCOPE ERROR rather than FALSE. |
| C13-4 | "Fully factor … deterministic Miller-Rabin" (:10-11), "No partial factorization was needed: 0 unsplit cases" (:15) | UNSUPPORTED | The JSON does record `unsplit=[]` for all 29 primes (verified), so *factorisation-completeness within the rho budget* is documented. But `is_prime` (script:45-65) uses trial division to 1000 plus Miller-Rabin to the first 12 prime bases, with no cited deterministic bound covering inputs up to `2^130≈1.4×10^39`. "Deterministic" as a correctness guarantee for 130-bit inputs is therefore unproved in the artifact. Practical risk is very low and every reported rep is independently `pow`-validated, but "exact census" is stronger than what is certified. Same issue recurs in Phase 14 (§4, C14-4). |
| C13-5 | "No growth signal … sparse in the exact window" (:46-48) | CONFIRMED | Appropriately hedged finite-window claim; if anything understated, since one validated rep is trivial `M=1` (C13-3) and the two `sharp-` records are exact failures. |
| C13-6 | Decision: data do not justify attempting to prove the sharp semigroup unbounded (:52-56) | CONFIRMED | A decision, correctly framed as following from finite data plus the separate openness of self-log supply. No overclaim. |

## 4. Phase 14 coherent-pool markdown (`PHASE14_COHERENT_POOL.md`)

| # | Claim | Verdict | Evidence |
|---|---|---|---|
| C14-1 | Criterion and finiteness summaries (:5-10) | CONFIRMED | Match P14-1/P14-2 statements. |
| C14-2 | "`finite_pool_of_ne_two_pow` … Hence any infinite coherent family needs `E→∞`" (:9-10) | SCOPE ERROR | The theorem gives finiteness of the *prime pool* at fixed `E`. The conclusion needs the extra step "fixed `E` ⟹ finitely many subsets `S` of the pool ⟹ finitely many products", which is true for *distinct* witnesses but is not the formal theorem and is not spelled out. As written, a pedantic reader could repeat the same `S` at fixed `E` forever. Intended moral is correct; the stated implication is one lemma short. |
| C14-3 | Search table values (:20-25) and max-record interpretation data | CONFIRMED | JSON-archive values match the table exactly. Independently revalidated each max record: `∏S≡E (mod L)`, `pow(2,∏S,∏S)=k mod ∏S`, and `p∣2^E-k` ∀`p∈S` all pass, including `k=18, E=35, S={5,7,2473}, n=86555` (`86555 mod 2472 = 35`). |
| C14-4 | "No coherent set of size ≥ 4 exists in the range" (:28-29); search described as enumerating subsets of "the odd prime factors" (:16-18), "deterministic" (:15) | SCOPE ERROR | Three undisclosed completeness gaps in the script: (i) `unsplit_cofactors` total 17 across the four `k` (table :22-25) — pools are incomplete for those `E`, which the md acknowledges only at :35 ("lower bounds"); the bold bullet at :28 is unqualified. (ii) `pool = …[:16]` (script:115) silently truncates the pool to the 16 smallest odd prime factors; whether this cap ever binds is not recorded. (iii) Miller-Rabin determinism beyond proven range, as in C13-4 (inputs `≤2^120`). The hits themselves are sound (exact `pow` validation, script:129-130, re-verified in C14-3); *completeness* ("no size ≥4 exists") is not established. Correct statement: "no size ≥4 found among completely factored pools in range". |
| C14-5 | "maximum size did not grow from `E≤60` to `E≤120`" (:28-29) | UNSUPPORTED | No `E≤60` artifact (script output/JSON) is cited in the md or present in the referenced JSON (which records only `E_max=120`). The comparison cannot be audited from the deliverable. |
| C14-6 | Records suggest coherent-pool and Phase 10 pre-seed mechanisms coincide (:30-34) | CONFIRMED | Explicitly hedged: "appear to be the same in the observed records (not proved in general)" (:33-34). The `E=35=5·7` numerology is verified (C14-3). No general identity is claimed. |
| C14-7 | `HD′` denominator table (:41-46) and log-log interpretation (:48-51) | UNSUPPORTED | No script, command, or data file for `D(X)` is cited anywhere in the md; the eight `D` values and four `|P_k|` counts cannot be traced to an artifact. (The increment arithmetic itself checks out: `lnln(5·10^4)-lnln(10^4)=0.1610`, vs tabulated `D`-increments `0.15,0.30,0.16,0.17` — but consistency of two-point differences is not evidence of log-log divergence, as the md itself concedes at :50-51.) Verdict is on provenance, not on plausibility. |
| C14-8 | Conclusion: mechanism "produces no size growth and only tiny n", demoted below `HD′` (:55-56) | SCOPE ERROR | Inherits C14-4/C14-5: "no size growth" is established only for completely factored pools with `E≤120`, subject to the `[:16]` cap. "Only tiny n" is relative (`86555` at `E=35`). The demotion is a legitimate programme decision, but the evidential basis is weaker than the conclusion's tone. |

## 5. Phase 15 odd-supply equivalence (`Phase15OddSupply.lean`)

Definitions as formalized: `admissibleTwoPrimes k = {p prime, 2<p, p∤k,
ord_p(k)=ord_p(2)}` (:109-111), the exact base-2 analogue of
`admissibleFourPrimes` (Phase9:40-41); `ReciprocalTwoPrimeSupply k`: ∀`B` ∃
`p<q` odd primes, `B<p`, `a<ord_p(2)`, `2^a≡k (mod p)`, `q∣2^p-k`,
`q≡a (mod ord_p 2)` (:190-194). `TrackFPairHypothesis k` (TrackF:177-179)
differs in three load-bearing ways: bound only on the *first* prime, no
`2<p`/`2<q`, no ordering. The audit hunted for orientation/bound errors at
exactly those three seams.

| # | Claim | Verdict | Evidence |
|---|---|---|---|
| P15-1 | `two_discreteLog_unique` (:64) | CONFIRMED | Standard cancellation: `2^{a2-a1}=1` after cancelling the unit `2^{a1}`, then `ord∣p-1`-free bound `a2-a1<ord` forces equality. (Proof-text inspection only; not re-compiled per assignment.) |
| P15-2 | `two_pow_sub_dvd_iff_modEq_discreteLog` (:84): `a<ord_p(2)`, `2^a≡k` ⟹ `(p∣2^q-k ↔ q≡a [MOD ord_p 2])` | CONFIRMED | Forward reduces `q mod ord` and applies P15-1; reverse reduces both exponents. `p≠2` is stated and used for positivity of the order. This is the correct base-2 supply dictionary. |
| P15-3 | `admissibleTwoPrimes` (:109) and `gcd_two_discreteLog_orderOf` (:115) | CONFIRMED | Definition matches the intended analogue (including `¬p∣k`, which for odd `p` with `2^a≡k` is automatic but correctly explicit). Gcd proof: `ord(2^a)=ord(2)/gcd` (`orderOf_pow'`, needs `a>0`; `a=0` case handled separately via `ord(k)=1`). |
| P15-4 | `mem_admissibleTwoPrimes_of_pair` (:159): odd primes `p<q`, `p∣2^q-k` ⟹ `p∈admissibleTwoPrimes k` | SCOPE ERROR | The *Lean statement* is correct and in fact stronger than its docstring (:153-155), which lists both `q∣2^p-k` and `p∣2^q-k` as hypotheses; the proof uses only `p∣2^q-k` (plus `q` prime). The mathematics is the key orientation fact: `ord_p(2)∣p-1<q` and `q` prime ⟹ `gcd(ord_p(2),q)=1` ⟹ `ord_p(k)=ord_p(2)` (:172-184). Python: in 127 odd reciprocal pairs (`-30≤k≤60`, primes `<200`) the **smaller** prime was admissible in every case, while the **larger** prime often was not — e.g. `k=-13`, pair `(3,7)`: `3∣2^7+13`, `7∣2^3+13=21`, `3` admissible, but `ord_7(-13)=ord_7(1)=1≠3=ord_7(2)`. Any argument assigning admissibility/log to the larger prime is false; the docstring should drop the unused divisibility to avoid suggesting symmetry. |
| P15-5 | `ReciprocalTwoPrimeSupply` def (:190) | CONFIRMED | Only `2<p` (smaller) is explicit; `q>p` gives `2<q` for free. The congruence is at the **smaller** prime's order with the **larger** prime as exponent — the only orientation compatible with P15-4. Bound `B<p` is on the smaller prime, which is what makes the reverse direction nontrivial (next rows). |
| P15-6 | `reciprocalTwoPrimeSupply_implies_trackF` (:197) | CONFIRMED | `p∣2^q-k` derived from `q≡a (mod ord_p 2)` via P15-2 (correct modulus: `ord` at smaller `p`); `q∣2^p-k` retained verbatim; `p≠q` from `p<q`; bound `B<p` matches TrackF's first-coordinate bound. Tuple order checked against TrackF:177-179. |
| P15-7 | `reciprocalTwoPrimeSupply_iff_trackF` (:209), reverse direction with `hk2 : ∀i, k≠2^i` | CONFIRMED | The smaller/larger argument is now correct in all three seams: **(bound)** applies TrackF at `B1=max B (2^B+|k|+4)` (:215), *not* at `B`, and proves the other prime `>B` by contradiction — if `q≤B` then the *first* prime `p>B1` divides `2^q-k` (divisor = larger, exponent = smaller: the only useful orientation), so `p≤|2^q-k|≤2^B+|k|≤B1`, contradiction (:217-233). **(2-prime)** `p>2` from `B1≥4`; `q>2` by the separate `q=2` case: `p≤|4-k|≤4+|k|≤B1` unless `k=4`, excluded by `hk2` at `i=2` (:237-262). **(swap)** both cases take `a := larger % ord_smaller(2)`, with `2^a≡k (mod smaller)` from the divisibility `smaller∣2^larger-k`, and retain `larger∣2^smaller-k` as the supply's divisibility (:263-281) — orientation verified line by line. `hk2` is used in exactly the two places where `2^x-k=0` would destroy the bound. |
| P15-8 | Unconditional equivalence (same statement **without** `hk2`) | UNSUPPORTED | The proof step `2^q-k≠0` is false without `hk2`, and the failure is not hypothetical: for `k=2^i` with `i` prime (and `k=4`, `i=q=2`), `TrackFPairHypothesis k` holds trivially via the zero pair — Python-verified: `k=4,q=2`: every odd prime `p` satisfies `2∣2^p-4` and `p∣2^2-4=0`; `k=8,q=3`: same with `p∣2^3-8=0`; `k=32,q=5`: `p∈{13,17,29,37,41}` in range. At such pairs the smaller prime is `2` or `3≤B`, violating the supply's `B<p` and `2<p` clauses, and no bound `p≤|2^q-k|` exists. This does **not** disprove the unconditional equivalence as a statement (finite Python search found supply-shaped witnesses for `k=4`: `(p,q)=(89,233),(127,1801)` with `p<300`; for `k=8`: five witnesses with `p<300`) — it shows the *strategy* cannot prove it, and the ∀`B` supply claim for `k=2^i` remains open. The conditional theorem (P15-7) is the correct form; any prose dropping `hk2` overclaims. Note `hk2` holds for all `k∈K_remaining` as defined in the project (negative powers `-2^i` also satisfy `k≠2^i`), so the conditional form loses nothing intended. |
| P15-9 | Circularity / analytic content of the equivalence | CONFIRMED | No circularity found (0 CIRCULAR rows overall): `ReciprocalTwoPrimeSupply` mentions only prime divisibility and a congruence; the reverse direction *constructs* `a` as a remainder and never assumes `A k` infinitude. Precisely because of that, the equivalence is a **dictionary, not progress on supply**: `TrackF ⇒ supply` is mechanical once smaller/larger are ordered, and supply's existence for any remaining `k` is exactly as open as TrackF's. It should be cited as a reformulation (like Phase 9's `ReciprocalFourPrimeSupply`), never as evidence that pairs exist. |

## 6. Cross-cutting findings

1. **`ℕ` subtraction is the recurring hazard.** Phase 13 handles it correctly in
   `mod_five` (`2≤p` guard, documented) and in `CompositeSharp`/`p*(M-1)`
   (guarded by `M≥1` hypotheses), but the host-factor criterion (P13-12b) is
   the one place where the truncated statement is silently weaker than the
   integer prose. Rule for downstream citations: any `ℕ`-divisibility into
   `4^p-c^2`, `4^p-5`, or `2^p-c` must be quoted with its guard (`2≤p`,
   `c≤2^p`).
2. **Bound enlargement is the recurring proof obligation.** Phase 9's
   `ReciprocalFourPrimeSupply` equivalence could assume `2<p,2<q` from
   `ReciprocalTwoPair`; TrackF cannot. The Phase 15 proof's `+4` in `B1` and
   explicit `q=2` exclusion are not cosmetic — they are exactly the `2`-prime
   and small-`B` cases (`B=0,k=0` gives `B1=1` under the Phase 9 formula
   `max B (2^B+|k|)`, where neither `2<p` nor `2<q` follows). Current text
   handles both; keep the `+4`.
3. **Finite-search completeness is systematically overstated by one notch.**
   Both computational md files validate every hit exactly (sound), but claim
   completeness ("exact", "deterministic", "no size ≥4 exists") beyond what
   the artifacts certify (MR base bounds, rho budgets, `[:16]` pool cap,
   unsplit cofactors). The hits are trustworthy; the *absences* are not fully.
4. **Vacuity inventory (all harmless as formalized, dangerous if quoted
   loosely):** `M=1` in `compositeSharp_of_squarefree_carmichael` and in the
   census sharp counts; `S=∅` in `NetworkSupply`/`coherent_pool_mem_A`;
   `q∣0` disjuncts in the host-factor criterion; `0∣p(M-1)` sharpness
   impossibility for even `M>1` in `trackF_composite_mem_A`. Each is guarded
   in Lean; none is guarded in prose.

## 7. Required fixes (in priority order)

1. **P13-12b (FALSE reading):** add `c ≤ 2^p` to
   `prime_dvd_two_pow_sub_or_add_of_dvd_four_pow_sub_sq`, or restate over `ℤ`;
   add a docstring warning that the `ℕ` form is vacuous for `c>2^p`.
2. **C14-4/C14-5:** qualify "no coherent set of size ≥4" with the unsplit-cofactor
   and `[:16]` caveats, or record pool sizes/unsplit status per `E` in the JSON;
   either supply the `E≤60` comparison artifact or delete the claim.
3. **C14-7:** attach the `HD′` computation (script + command) or mark the table
   as unaudited values.
4. **C13-3/C13-4:** rename census sharpness explicitly "base-2 TrackF sharpness
   (not Phase 10 `CompositeSharp`)"; exclude or footnote trivial `M=1` reps;
   replace "deterministic Miller-Rabin" with the actual base set and a cited
   correctness bound for the input range, or downgrade to "exact `pow`
   validation of all reported reps".
5. **P15-4 docstring:** remove the unused `q∣2^p-k` hypothesis from the prose
   (the Lean statement is stronger and asymmetric by design).
6. **P15-8:** wherever the Phase 15 equivalence is summarized, keep the
   `hk2 : ∀i, k≠2^i` hypothesis visible; do not quote it as unconditional.

*Referee note: verdicts on Lean rows are from source inspection plus the
quoted upstream signatures; `lake build` was not run per assignment, so
kernel-compilation status of Phase 13/14/15 files rests on the repo's existing
audit artifacts, not on this review.*
