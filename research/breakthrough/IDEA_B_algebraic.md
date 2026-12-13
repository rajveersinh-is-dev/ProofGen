# IDEA_B — Algebraic / combinatorial / p-adic idea hunt for Erdős 479

**Lens:** algebraic / combinatorial / p-adic structure. **Goal:** new shapes
`n ∈ A(k) = {n ≥ 1 : n ∣ 2^n − k}` (`solutionSet k`, `mem_solutionSet_iff_dvd`)
that make infinitude materially easier than the current conditional analytic
package (`A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172`, Phases 141–172:
`SignedEquidHypFour + AbcPow10 +` Chebotarev remainder, all open).

**Sources read (exact names below are from source, not guessed):**
`erdos-479-research/STATUS.md`; `ProofGen/Erdos479/AGENTS.md`;
`research/ROADMAP_Erdos479.md`; `ProofGen/Erdos479/Phase187SquarefreeCriterion.lean`;
`Phase7MonomialAndAlignment.lean`; `WeakenedReductions.lean`;
`Phase137HrAllClass.lean`; `Phase139AbcBypass.lean`, `Phase142OddBang.lean`,
`Phase144Base2Bang.lean`; `research/wall1_leads/LEADS_STRUCTURAL.md`;
construction-phase reports sampled in the 11–127 range
(`PHASE11_FINAL_REPORT.md`, `PHASE12_…`, `PHASE13_…`, `PHASE15_…`,
`PHASE16_…`, `PHASE126_…`), plus `research/phase187/computational/CENSUS_NOTES.md`
and the Phase 204 report. Supporting files consulted for exact signatures:
`Phase11DivisorSpectrum.lean`, `Phase12SupplyEquivalence.lean`,
`Phase13FactorizedTarget.lean`, `Phase15NestedTower.lean`,
`Phase10ReciprocalNetworks.lean`, `Phase10StructuralAndObstructions.lean`,
`MultiPrimeExtensions.lean`, `Phase6MonomialAndAlignment.lean`,
`BoundedSupport.lean`, `TwoPrimeStructure.lean`.

**Honest scope.** Nothing here is a proof of Erdős 479, and no supply
statement below is proved. Each idea is labelled with what is formalizable
now (criterion lemmas, usually corollaries of
`squarefree_dvd_two_pow_sub_iff`), what is computational evidence only, and
what the hard remaining theorem would be. Heuristic counts are labelled
heuristic.

## Notation and proved barriers every idea must respect

Write `d_p = orderOf (4 : ZMod p)` (even track) or `orderOf (2 : ZMod p)`
(odd track), `a_p` for the discrete log (`4^a_p ≡ k`, resp. `2^a_p ≡ k`),
`P_k = admissibleFourPrimes k` (`Phase9PrimePairConstruction.lean:40`).
For squarefree `n`, `squarefree_dvd_two_pow_sub_iff` (Phase 187) says
`n ∣ 2^n − k ↔ ∀ p ∈ n.primeFactors, 2^(n/p) ≡ k (mod p)`.

Proved barriers (an idea that violates one is dead):

| Barrier | Exact name | Consequence |
|---|---|---|
| Fixed cofactor | `finite_fixed_cofactor_prime_ne_two_pow_exp` (`TwoPrimeStructure.lean`) | With `M` fixed, `M·p ∈ A(k)` for only finitely many primes `p` unless `2^M = k`. The varying prime must not be the *only* varying factor. |
| ≤1 odd prime | `A_le_one_infinite_iff` (`BoundedSupport.lean`) | `(A k ∩ {omegaO ≤ 1}).Infinite` only for `k ∈ {0,−1} ∪ {2^(2^a)}`. Prime powers `p^e` alone, and `2^a·p^e`, are dead for general `k`. |
| Outside-support ≤1 | `finite_mem_A_of_primeFactors_sdiff_card_le_one` (`BoundedSupport.lean`) | Outside any finite `S`, an infinite family needs ≥2 prime factors. A fixed-support cofactor times one big prime is finite. |
| Equal orders | `finite_two_pow_equal_order_odd_primes` (`TwoPrimeStructure.lean`) | All odd primes of `n` sharing one order `orderOf (2 : ZMod p)` is finite outside the `2^(2^s)` Aurifeuillean case (`A_two_pow_two_pow_omegaO_eq_two`). Same-order pairs do **not** generalize. |
| Constant exponent | `eq_two_pow_of_infinite_prime_dvd_sub` (`Phase13FactorizedTarget.lean`) | If infinitely many `p ∣ k − 2^A` with `A` constant, then `k = 2^A`. The exponent at a varying prime cannot be eventually constant. |
| Monomial orders | `padicVal_two_pow_sub_k_dvd_of_mem_A` (`Phase6…`), `excessChain_length_bound_of_mem_A` (`Phase7…`) | For `p^v ∥ n ∈ A(k)`: `v ≤ v_p(k^e − 1)`, `e = orderOf (k : ZMod p)`. Exponents at a **fixed** `p` are bounded; orders `∣ C·n^d` with bounded excess chains are finite. |
| Single adjoin stalls | `preseed_adjoin_prime_iff` (`Phase10…`) + Phase 33/48–52 censuses | One-prime adjoin `n·p` needs `p ∣ 2^n − k` **and** `k^p ≡ k (mod n)`; computationally dead at step 1 at all searched seeds (Phase 33), chains ≤3 steps (Phase 48). |
| Naive 3-cycles | `k_neg_six_three_cycle_not_mem_A` (`Phase10ReciprocalNetworks.lean`) | The directed cycle `5→103→79→5` satisfies `p ∣ 4^{next} − k` cyclically, yet `2·5·103·79 ∉ A(−6)`: membership needs exponent = **product of the other primes**, not the next prime. |
| Signed pairs for squares | Phase 13 S2 (report) + `not_selfLog_of_mod_eight` (`Phase13…`) | Signed reciprocal pairs for `k = c²` collapse to `A(c)`; for `p ≡ 3,5 (mod 8)` the base-2 log of `c²` cannot be an odd prime. Do not re-propose signed pairs. |
| `T_k` iteration | Phase 126 scout | `n ↦ |2^n − k|` iteration works for all seeds only for `k ∈ {0,−1}`. |

The common escape pattern in what follows: **(i)** at least two prime
factors must vary, **(ii)** the exponent at the large prime must be a
*growing* cofactor `A → ∞` (not fixed, not constant), **(iii)** the
congruence conditions at the small/cofactor primes should be modulo
*small* orders `ord_p`, `p ∣ A`, while the large prime is chosen from the
divisor pool of a value `2^A − k` / `4^A − k` whose size grows with `A`.

---

## I1. Composite-log big prime (odd track): `n = A·P` with `P ∣ 2^A − k`, `A` composite

**Description.** Drop the primality of the discrete log in the self-log
construction and reverse the divisibility. Self-log (`selfLog_mem_A`,
`SelfLogSupplyOdd` in `Phase12SupplyEquivalence.lean`) requires a prime
`a` with `2^a ≡ k (mod p)` and `a ∣ 2^p − k`. Composite-log instead fixes
a squarefree composite `A > 1` (odd), chooses a prime
`P ∤ A` with `P ∣ 2^A − k` and `A < orderOf (2 : ZMod P)` (so the exact
discrete log of `k` modulo `P` is `A`), and sets `n = A·P`. By
`squarefree_dvd_two_pow_sub_iff` the condition at `P` is automatic
(`2^{n/P} = 2^A ≡ k`), and the remaining conditions are only at the
*small* primes `p ∣ A`:
`2^{P·(A/p)} ≡ k (mod p)`, i.e. `P·(A/p) ≡ a_p (mod ord_p(2))`.
Those moduli `ord_p(2) ≤ p − 1 ≤ A` are small compared with `P`.

Heuristic (labelled heuristic): summing over squarefree `A ≤ X` and prime
divisors `P` of `2^A − k`, the expected number of composite-log hits is
about `Σ_A ω(2^A − k)/L_A` with `L_A = lcm_{p∣A} ord_p(2) ≲ A`, which
diverges much faster than the pair/self-log expectation
`Σ_p ω(2^p − k)/d_p`. The point is *averaging over the cofactor `A`*:
`A` is not fixed (escaping `finite_fixed_cofactor_prime_ne_two_pow_exp`)
and its support is not fixed (escaping the outside-support barrier, since
`A` must acquire prime factors outside any finite set — with `ω(A) ≥ 2`
already sufficing to have two varying prime factors outside `S`).

**Why NEW.** Not `SelfLogSupply`/`SelfLogSupplyOdd` (log required prime,
and the divisibility is `a ∣ 2^p − k`, the reverse of `P ∣ 2^A − k`).
Not `composite_spectrum_mem_A` / `ReciprocalCompositeSupply`
(`Phase11…§5`, `Phase10…§5`: there `M ∣ 4^p − k`, `M ≡ a_p (mod d_p)`,
`CompositeSharp p M` — the composite partner divides the large-prime
value; here the large prime divides the small-exponent value and no
`CompositeSharp` is needed because the squarefree criterion is exact).
`NetworkSupply` (`Phase13…§8`) is the abstract network criterion; it
contains this shape as a special case but defines no supply mechanism,
no census, and no Lean witness for it. Concrete evidence it is not
vacuous: the Phase 187 census notes (§3) record
`4700063497 = 19·47·5263229 ∈ A(3)` — a triple with **no** pair hit at
`QMAX = 10^5` for `k = 3`, where the big prime `5263229` has
`ord = 5263228` and `a_P = 893 = 19·47` exactly. That is composite-log
with `A = 893`, and it is *not* a composite-spectrum hit
(`893 ∤ 2^P − 3`: at `19` one would need `P ≡ 13 (mod 18)`, whereas the
network condition uses exponent `P·47`).

**Expected impact.** High for odd `k`, where the pair census is sparsest
(`H_A = 0` for `k = 3` in the Phase 187 pair census). It replaces the
self-log supply (prime log = a prime divisor condition on `2^p − k`)
by a strictly weaker-looking supply averaged over all squarefree `A`.
Even a proof of the averaged form (see Best 3) would bypass
`SignedEquidHypFour`-style pair equidistribution for odd `k`.

**Effort.** M (criterion S; census M; supply theorem L).

**Exact next Lean step.** New file
`ProofGen/Erdos479/Phase205CompositeLog.lean` importing
`Phase187SquarefreeCriterion`:

```lean
theorem compositeLog_mem_A {k : ℤ} {A P : ℕ}
    (hA : Squarefree A) (hAodd : Odd A) (hA1 : 1 < A)
    (hP : P.Prime) (hPndvd : ¬ P ∣ A)
    (hPdvd : (P : ℤ) ∣ (2 : ℤ) ^ A - k)
    (hsmall : ∀ p ∈ A.primeFactors, (2 : ZMod p) ^ (P * (A / p)) = (k : ZMod p)) :
    A * P ∈ A k

def CompositeLogSupply (k : ℤ) : Prop :=
  ∀ B : ℕ, ∃ A P : ℕ, B < A ∧ Squarefree A ∧ Odd A ∧ 1 < A ∧ P.Prime ∧ ¬ P ∣ A ∧
    (P : ℤ) ∣ (2 : ℤ) ^ A - k ∧ A < orderOf (2 : ZMod P) ∧
    (∀ p ∈ A.primeFactors, (2 : ZMod p) ^ (P * (A / p)) = (k : ZMod p))

theorem compositeLogSupply_implies_infinite {k : ℤ} (hk : k ≠ 1)
    (H : CompositeLogSupply k) : (solutionSet k).Infinite
```
Proof route: `squarefree_dvd_two_pow_sub_iff` for `A·P` plus
`Nat.primeFactors_mul`. Companion census: extend
`research/phase187/computational/census_pairs.py` q-major BSGS to
record, for each prime `P ≤ QMAX`, whether `a_P` is squarefree composite
with all small conditions holding; report hit counts vs. pair counts
per odd `k`. **Kill criterion:** if composite-log hits are not denser
than pair hits for `k ∈ {3,5,7,9,11}` at `QMAX ≥ 10^6`, demote.

## I2. Shape census of existing hits + Lean verification of the `k = 3` triple

**Description.** Before committing to a supply shape, classify what
actually occurs. The repo already has 746 census hits to
`NMAX ≥ 2·10^7` (Phase 47, `Phase47Seeds`), Phase 49–52 adjoin
continuations, and the Phase 187 pair census. Classify every hit
`n ∈ A(k)` by shape: pair (`n = pq`, `n = 2pq`), self-log
(`a_p` prime, via `selfLog_mem_A`/`selfLog_two_mul_mem_A` hypotheses),
composite-log (`n = A·P`, `P ∣ 2^A − k`, `A < ord_P(2)`), general triple
network (conditions of `squarefree_anchored_network_mem_A_iff`), and
other. Report per-`k` dominance, especially for odd `k` where pair
shape may be empty.

**Why NEW.** Phases 47–52 recorded witnesses and chains but never
classified hits by the Phase 187 squarefree-criterion shape; Phase 187
censused pairs only and explicitly notes the `k = 3` triple is
invisible to it. No Lean file currently verifies
`4700063497 ∈ A(3)`.

**Expected impact.** Medium as evidence, high as de-risking: it tells
the project which supply statement (I1, I3, or pair supply) actually
occurs in nature for odd `k`, at S cost.

**Effort.** S.

**Exact next Lean step.** In `Phase205CompositeLog.lean` (I1 file) add
the witness, proving the `ZMod` conditions by reducing exponents modulo
`orderOf` first (do **not** `decide` raw `2^(10^8)`: see the
`Nat.pow` kernel-cap pitfall in `ProofGen/Erdos479/AGENTS.md`):

```lean
theorem three_mem_A_4700063497 : 4700063497 ∈ A (3 : ℤ) := by
  -- via compositeLog_mem_A with A = 893, P = 5263229:
  --   (5263229 : ℤ) ∣ 2^893 - 3,  893 = 19 * 47,
  --   conditions at 19 (mod ord = 18) and 47 (mod ord = 23) by orderOf reduction
```
Computational companion: classification script over the Phase 47 hit
list (factorisations already recorded), output table by shape per `k`.

## I3. Even-track unbalanced triples: explicit three-prime criteria and even composite-log

**Description.** Phase 187 proved the `|S| = 2` criteria
(`two_prime_dvd_iff`, `two_mul_odd_two_prime_dvd_iff`). The even-track
analogue of I1 needs `n = 2·A·P` with `A` squarefree composite odd and
`P ∣ 4^A − k` (base-4 composite-log: condition at `P` is
`4^{n/(2P)} = 4^A ≡ k`), small conditions
`4^{P·(A/p)} ≡ k (mod p)` for `p ∣ A`. The smallest case is the
three-odd-prime shape `n = 2·p·q·r` with
`4^{qr} ≡ k (mod p)`, `4^{pr} ≡ k (mod q)`, `4^{pq} ≡ k (mod r)`
— a genuine *product* cycle, not the directed cycle refuted by
`k_neg_six_three_cycle_not_mem_A`.

**Why NEW.** The abstract network criterion
(`squarefree_anchored_network_mem_A_iff`, `NetworkSupply`) covers
`|S| = 3` in principle, but there is no explicit three-prime iff in
tree, no even composite-log supply definition, and no census of
`2pqr` shapes. Pairs (`2pq`) are the shape of
`SignedEquidHypFour`; triples are a different, unbalanced supply
(small `p, q`, huge `P ∣ 4^{pq} − k`).

**Expected impact.** High for even `k` (the project's main track):
an even composite-log supply would give infinitude directly,
bypassing the pair equidistribution hypothesis `SignedEquidHypFour`
for those `k` where triples are provably supplied.

**Effort.** S for criteria, M with census.

**Exact next Lean step.** In
`ProofGen/Erdos479/Phase206ThreePrime.lean` (importing Phase 187):

```lean
theorem three_prime_dvd_iff {k : ℤ} {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (((p * q * r : ℕ) : ℤ) ∣ (2 : ℤ) ^ (p * q * r) - k) ↔
      (2 : ZMod p) ^ (q * r) = (k : ZMod p) ∧
      (2 : ZMod q) ^ (p * r) = (k : ZMod q) ∧
      (2 : ZMod r) ^ (p * q) = (k : ZMod r)

theorem two_mul_three_prime_dvd_iff {k : ℤ} {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (((2 * p * q * r : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * p * q * r) - k) ↔
      Even k ∧ (4 : ZMod p) ^ (q * r) = (k : ZMod p) ∧
      (4 : ZMod q) ^ (p * r) = (k : ZMod q) ∧
      (4 : ZMod r) ^ (p * q) = (k : ZMod r)

theorem compositeLogEven_mem_A {k : ℤ} (hk : Even k) {A P : ℕ}
    (hA : Squarefree A) (hAodd : Odd A) (hA1 : 1 < A)
    (hP : P.Prime) (hP2 : P ≠ 2) (hPndvd : ¬ P ∣ A)
    (hPdvd : (P : ℤ) ∣ (4 : ℤ) ^ A - k)
    (hsmall : ∀ p ∈ A.primeFactors, (4 : ZMod p) ^ (P * (A / p)) = (k : ZMod p)) :
    2 * A * P ∈ A k
```
Proofs follow the `two_mul_odd_two_prime_dvd_iff` pattern
(`primeFactors = {2,p,q,r}`, `Nat.mul_div_right/left`, `pow_mul`).
Census: unbalanced triples for even `k ∈ {6,10,12,18,−6,−10}` via the
Phase 187 q-major method (for each `P`, `A ≡ a_P (mod ord_P(4))` with
`A` semiprime).

## I4. Preseed double-adjoin: simultaneous two-prime step from an arbitrary preseed

**Description.** Single-preseed adjoin (`preseed_adjoin_prime_iff`,
`Phase10StructuralAndObstructions.lean`) is computationally dead at
step 1 (Phase 33: `k^p ≡ k (mod n)` fails for every candidate at all
12 seeds; Phase 12 S3: preseed chains have length ≤2). Adjoin **two**
primes simultaneously from a preseed `M` (not assumed in `A(k)`):
`M·p·q ∈ A(k)` iff `2^{v₂(M)} ∣ k`, `p ∣ 2^{Mq} − k`,
`q ∣ 2^{Mp} − k`, and `(2^M)^{pq} ≡ k (mod oddPart M)`. If moreover
`p, q ∣ 2^M − k`, the conditions reduce to cross congruences
`orderOf (k : ZMod p) ∣ q − 1`, `orderOf (k : ZMod q) ∣ p − 1`, and
`orderOf (k : ZMod (oddPart M)) ∣ pq − 1` — the old-modulus condition
is on the **product** `pq`, strictly weaker than `p ≡ 1` (resp.
`q ≡ 1`) modulo that order, which is where single adjoin dies.

**Why NEW.** The seeded composite criterion already exists for
`n ∈ A(k)` (`adjoin_composite_odd_iff`, `MultiPrimeExtensions.lean`,
with `k^Q ≡ k (mod n)` reduced by
`pow_modEq_self_mem_A_iff_orderOf`), but there is no *preseed*
two-prime iff (only the one-prime `preseed_adjoin_prime_iff`), and no
census has ever tested double steps at the Phase 33/48/49–52 seeds
where single steps provably fail. The preseed form is essential:
double steps can start from `M ∉ A(k)`, and intermediate `M·p ∉ A(k)`
is allowed — simultaneous membership is exactly what bypasses the
step-1 obstruction.

**Expected impact.** Medium-high if the census finds double steps
where single steps fail: it would give the first repeatable adjoin
mechanism since the Phase 48–52 chains stalled. Even a negative
result (no double step at any small seed) cleanly closes the adjoin
family.

**Effort.** M (criterion M by CRT over `2^{v₂(M)}`, `oddPart M`, `p`, `q`,
mirroring the one-prime proof; census M).

**Exact next Lean step.** New file
`ProofGen/Erdos479/Phase207DoubleAdjoin.lean` importing
`Phase10StructuralAndObstructions` and `MultiPrimeExtensions`:

```lean
theorem preseed_adjoin_two_primes_iff {k : ℤ} {M p q : ℕ}
    (hM : 1 ≤ M) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpn : ¬ p ∣ 2 * M) (hqn : ¬ q ∣ 2 * M) :
    M * p * q ∈ A k ↔
      (((2 ^ M.factorization 2 : ℕ) : ℤ) ∣ k) ∧
        ((p : ℤ) ∣ (2 : ℤ) ^ (M * q) - k) ∧
        ((q : ℤ) ∣ (2 : ℤ) ^ (M * p) - k) ∧
        ((2 : ZMod (oddPart M)) ^ M) ^ (p * q) = (k : ZMod (oddPart M))

theorem preseed_adjoin_two_primes_of_dvd {k : ℤ} {M p q : ℕ} ... 
  -- corollary under (p ∣ 2^M - k), (q ∣ 2^M - k):
  --   orderOf (k : ZMod p) ∣ q - 1 ∧ orderOf (k : ZMod q) ∣ p - 1 ∧
  --   orderOf (k : ZMod (oddPart M)) ∣ p * q - 1  ⟹  M * p * q ∈ A k
```
Census: for preseeds `M ≤ 200` and sample `k` (including the Phase 33
seeds, e.g. `k = 27`), factor `2^M − k`, list prime divisors, test all
pairs against the corollary's three divisibilities, and compare with
single-step failures from `preseed_adjoin_prime_iff`.

## I5. Log-primitive Bang abc-bypass for `k = 4^a·m`: primitive divisors of the shifted sequence `4^n − m`

**Description.** Phases 139–144 proved Bang for `4^n − 1` and deduced
`omegaFour_pos_eventually_four_pow` for `k = 4^a` — but `4^a = 2^{2a}`
is the already-known family, and `LEADS_STRUCTURAL.md` L15 records
that Bang does not extend past `k = 4^a`. Attack the shifted sequence
directly: write `k = 4^a·m` with `4 ∤ m`, so
`4^p − k = 4^a·(4^{p−a} − m)`. Call a prime `q ∣ 4^n − m`
**log-primitive** if `n < orderOf (4 : ZMod q)` (equivalently the exact
discrete log of `m` base 4 modulo `q` cannot be `< n` with
`4^n ≡ m` unless it equals `n mod ord`; log-primitivity forces
`ord_q(4) > n`). By the Phase 142 squareness lemma
(`dvd_half_sub_one_of_orderOf_four_eq`: `ord_q(4) ∣ (q−1)/2`), a
log-primitive divisor satisfies `q ≥ 2n + 1 > p` once `p > 2a`, hence
`0 < omegaFour k p` by `omegaFour_pos_of_prime_dvd_gt` — **AbcPow10
removed for all `k = 4^a·m` for which log-primitive divisors of
`4^{p−a} − m` exist for all large admissible `p`**.

**Why NEW.** Phase 139/142 needed `m = 1` so that `4^{p−a} − 1` has
the cyclotomic factor `Φ_{p−a}(4)` with the size bound
`3^{φ(n)} < Φ_n(4)` and LTE valuation bound
(`exists_primitive_prime_dvd_four_pow_sub_one`). For `m > 1` there is
no cyclotomic factorisation over ℤ; the relevant theorem is a
Bang–Schinzel-type primitive divisor theorem for the binary recurrence
`4^n − m` (roots `4, 1`, unequal coefficients), which is **not** in
Mathlib and not attempted anywhere in the repo (L15 verdict). The
halving observation shows where an elementary proof would have to
work: if `n = ℓ` is prime and `q ∣ 4^ℓ − m` is not log-primitive, then
either `ord_q(4) = ℓ` (so `q ∣ m − 1`, finite) or
`a_q = ℓ mod ord_q(4) < ℓ/2`, so `q ∣ 4^{a_q} − m` with `a_q < ℓ/2`.
The missing ingredient is an LTE/size bound showing the
non-log-primitive part cannot exhaust `4^ℓ − m` — exactly the
Schinzel/Bilu–Hanrot–Voutier depth of problem for Lucas-type
sequences, and small exceptions genuinely occur for shifted sequences
(e.g. `2^7 − 3 = 125` has no log-primitive divisor for base 2).

**Expected impact.** Very high if true in usable form: it removes
`AbcPow10` for **every** `k` (not just `4^a`), leaving only the
signed/Chebotarev hypotheses. Honest risk: XL, likely needs
Baker-type lower bounds; the census may instead reveal smooth
exceptions (`4^n − m` with all prime factors non-log-primitive) for
infinitely many `n`, refuting the clean form.

**Effort.** S for the reduction lemma + census; XL for the Bang theorem.

**Exact next Lean step.** In
`ProofGen/Erdos479/Phase208LogPrimitive.lean` (importing
`Phase139AbcBypass`, `Phase142OddBang`):

```lean
theorem four_pow_sub_eq_four_pow_mul {a p : ℕ} (m : ℤ) (h : a ≤ p) :
    (4 : ℤ) ^ p - (4 : ℤ) ^ a * m = (4 : ℤ) ^ a * ((4 : ℤ) ^ (p - a) - m)

theorem omegaFour_pos_of_logPrimitive {k : ℤ} {a m p q : ℕ}
    (hk : k = (4 : ℤ) ^ a * m) (hp : p ∈ admissibleFourPrimes k)
    (hap : a < p) (h2a : 2 * a + 1 ≤ p) (hq : q.Prime)
    (hqdvd : (q : ℤ) ∣ (4 : ℤ) ^ (p - a) - m)
    (hord : p - a < orderOf (4 : ZMod q)) :
    0 < omegaFour k p
```
Census first (Python, exact): for `m ∈ {3,5,6,10,15}` (i.e.
`k = 12,20,6,10,15` at `a = 1`, etc.) and admissible `p ≤ 10^4`, compute
prime divisors of `4^{p−a} − m` (via the q-major BSGS of Phase 187 —
no full factorisation needed: `q ∣ 4^n − m` and `ord_q(4)` are
computable per prime `q`), and record whether a log-primitive divisor
with `q > p` exists. **Kill criterion:** a single admissible `p` beyond
small exceptions with *no* prime divisor `q > p` at all refutes the
clean abc-bypass form for that `m`.

## I6. Non-squarefree `p²` shapes and the generalized Wieferich hunt (`β_p ≥ 2`)

**Description.** Phase 187 is squarefree-only. The simplest
non-squarefree shape is `n = 2·p²·q` (even track) or `n = p²·q·r`.
Modulo `p²` the condition is `2^n ≡ k (mod p²)`, governed by
`orderOf (2 : ZMod (p^2))`, which is `ord_p(2)` or `ord_p(2)·p`
(lift or not). By `padicVal_two_pow_sub_k_dvd_of_mem_A`
(`Phase6MonomialAndAlignment.lean`), a necessary condition for
`p² ∥ n ∈ A(k)` is `2 ≤ β_p(k) := v_p(k^{ord_p(k)} − 1)` — `p` must be
**Wieferich-type for the pair `(2,k)`**. The payoff: the factor `p²`
gives an extra exponent multiplier at the other primes (`p²` vs `p`
residues modulo their orders), and the `p²`-condition itself can be
automatic when `p² ∣ 2^{ord} − 1` lifts the log to mod `p²`.

**Why NEW.** `odd_prime_pow_dvd_two_pow_mul_sub_iff`
(`MultiPrimeExtensions.lean`) gives the exact prime-power lifting
equivalence `(p^e ∣ 2^{M·p^e} − k) ↔ (p ∣ 2^M − k ∧ p^e ∣ k^{p−1} − 1)`,
but no file packages a usable `p²·q` / `2p²q` criterion in the
squarefree-criterion style, and nobody has censused the
`β_p(k) ≥ 2` primes per `k` as candidate prime-power shapes. Note the
barrier respected: `p²` **alone** is dead by `A_le_one_infinite_iff`;
`p²` must appear with at least two other varying primes.

**Expected impact.** Medium. If `β_p(k) ≥ 2` admissible primes are
found in reasonable density for sample `k`, `p²`-shapes enlarge the
solution shape space (more exponent residues at the large prime). If
they are Wieferich-sparse (expected: heuristically ~`loglog X` such
primes, cf. base-2 Wieferich primes `1093, 3511`), the idea is
correctly demoted by the census at S cost.

**Effort.** S census, M criterion.

**Exact next Lean step.** In
`ProofGen/Erdos479/Phase209PrimeSquare.lean`:

```lean
theorem two_mul_prime_sq_prime_dvd_iff {k : ℤ} {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hpq : p ≠ q) :
    (((2 * p ^ 2 * q : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * p ^ 2 * q) - k) ↔
      Even k ∧ ((p ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (2 * p ^ 2 * q) - k ∧
        (4 : ZMod q) ^ (p ^ 2) = (k : ZMod q)
```
with the `p²` clause further reducible via
`odd_prime_pow_dvd_two_pow_mul_sub_iff` to
`(p ∣ 2^{2q} − k ∧ p² ∣ k^{p−1} − 1)`-form conditions. Census: compute
`β_p(k) ≥ 2` and `k ∈ ⟨2⟩ (mod p²)` admissible primes for
`k ∈ {3,5,6,10}` up to `10^6`, then test `2p²q` shapes against the
criterion.

## I7. Base-change semigroup gluing (`2^{ab} = (2^a)^b`): a uniform framework for multi-block constructions

**Description.** Generalize `A(k)` to base `B`:
`A_B(k) = {m ≥ 1 : m ∣ B^m − k}`. If coprime `a, b` satisfy
`a ∈ A_2(c)`, `b ∈ A_{2^a}(k)`, and `c^b ≡ k (mod a)`, then
`a·b ∈ A_2(k)`: modulo `a`, `2^{ab} = (2^a)^b ≡ c^b ≡ k`; modulo `b`,
`2^{ab} = (2^a)^b ≡ k` by the definition of `A_{2^a}(k)`. I1 is the
special case `c = 2^A` using the trivial seed `A ∈ A(2^A)` (the trick
behind `orderOf_two_pow_mod_oddPart_eq_outsideOrderIndex`,
`Phase10StructuralAndObstructions.lean`); `mem_A_prime_mul_of_prime_dvd_two_pow_sub`
(Phase 11) is the case `b` prime. The framework allows **towers**:
blocks `a₁ ∈ A(c₁)`, `a₂ ∈ A_{2^{a₁}}(c₂)`, … with compatibilities
`c_i^{a_{i+1}} ≡ c_{i+1} (mod a_i)`, where intermediate targets `c_i`
can be chosen from the *known* infinite families
(`A(0)`, `A(−1)`, `A(±2^i)`; cf. `A_neg_one_omegaO_eq_infinite`,
`A_two_pow_two_pow_omegaO_eq_two`) while the final target `k` is
arbitrary.

**Why NEW.** The project has `A(k)` for base 2 only (base 4 appears
only through the factor `2^a`, via
`A_infinite_iff_exists_two_pow_oddPart_infinite` in
`WeakenedReductions.lean`). No file defines `A_B(k)` for general `B`,
proves a gluing lemma, or uses towers with intermediate known targets.
Power transfers (`three_mul_mem_A_125_of_mem_A_five`,
`A_125_infinite_of_A_five_infinite`, Phase 13) only propagate
*upward* from a known infinite `A(c)` to `A(c^r)`; gluing propagates
*sideways* into a new target `k` through a base-changed block.

**Expected impact.** Medium as a framework: it unifies I1/I4 proof
patterns (one CRT gluing lemma instead of ad-hoc criteria) and opens
tower constructions where each block is chosen from a known pool.
Honest risk: compatibilities `c^b ≡ k (mod a)` are again congruence
conditions modulo growing `a`; towers do not by themselves create
supply.

**Effort.** S for the gluing lemma; M–L for any tower supply.

**Exact next Lean step.** In
`ProofGen/Erdos479/Phase210BaseChange.lean`:

```lean
def memAB (B k : ℤ) (m : ℕ) : Prop := 0 < m ∧ (m : ℤ) ∣ B ^ m - k

theorem mul_mem_A_of_base_pow {a b : ℕ} {c k : ℤ}
    (ha : a ∈ A c) (hb : b ∈ memAB ((2 : ℤ) ^ a) k)
    (hcompat : c ^ b ≡ k [ZMOD (a : ℤ)]) (hcop : Nat.Coprime a b) :
    a * b ∈ A k
```
then re-derive the I1 criterion as the case `c = 2^A`, `b = P` prime
(`hb` reduces by Fermat to `P ∣ 2^A − k`) to confirm the framework
specializes correctly.

## I8. Simultaneous nested-chain tower with odd part `ℓ` (generalizing the Fermat nested tower)

**Description.** `nested_order_adjoin_mem_A`
(`Phase15NestedTower.lean`) adjoins one prime `r` when
`orderOf (2 : ZMod (oddPart n)) ∣ orderOf (2 : ZMod r)` and
`r ∣ 2^n − k`; the Fermat specialization uses 2-power orders, and
Phase 16 found maximal depth 1 (no length-≥3 chains, gcd 1 at maximal
states). Generalize in two ways at once: orders `ℓ·2^s` for a fixed odd
prime `ℓ` depending on `k` (pool: Bang primes for
`D = ℓ·2^s` from `exists_primitive_prime_dvd_two_pow_sub_one`,
Phase 144, excluding `D = 6`), and adjoin a **chain** `r₁, r₂` with
`ord_{r₁}(2) ∣ ord_{r₂}(2)` simultaneously, where the condition at the
smaller prime is `r₁ ∣ 2^{n·r₂} − k` — automatic from `r₁ ∣ 2^n − k`
when `ord_{r₁}(2) ∣ r₂ − 1` (which nesting gives), leaving only the
large prime's residue condition.

**Why NEW.** Phase 15/16 nested tower is single-step and 2-power
(Fermat) only; the simultaneous chain version and the odd-part `ℓ`
pool are not in tree. Honest obstacle (why this is ranked low):
admissibility of a Bang prime with `ord_p(2) = D` requires
`k ∈ ⟨2⟩ (mod p)`, probability about `D/p`; Phase 16's depth-1
result for Fermat orders suggests the `ℓ·2^s` pool is similarly
sparse. The census is the deliverable; a negative result closes the
nested family properly.

**Expected impact.** Low-medium. **Effort.** M (criterion via
`adjoin_composite_odd_iff` + `pow_modEq_self_mem_A_iff_orderOf`;
census M).

**Exact next Lean step.** In `Phase210BaseChange.lean` or a new
`Phase211NestedChain.lean`:

```lean
theorem nested_chain_adjoin_mem_A {k : ℤ} {n r₁ r₂ : ℕ}
    (hn : n ∈ A k) (hn1 : 1 ≤ n) (hr₁ : r₁.Prime) (hr₂ : r₂.Prime)
    (hcop : Nat.Coprime (n * r₁) r₂) (hcop₁ : Nat.Coprime n r₁)
    (hord₁ : orderOf (2 : ZMod (oddPart n)) ∣ orderOf (2 : ZMod r₁))
    (hord₂ : orderOf (2 : ZMod r₁) ∣ orderOf (2 : ZMod r₂))
    (h₁ : (r₁ : ℤ) ∣ (2 : ℤ) ^ (n * r₂) - k)
    (h₂ : (r₂ : ℤ) ∣ (2 : ℤ) ^ (n * r₁) - k) :
    n * r₁ * r₂ ∈ A k
```
Census: Bang primes for `D = ℓ·2^s`, `ℓ ∈ {3,5}`, `s ≤ 6`, test
chain conditions at small seeds; compare depth with Phase 16.

## I9. Cyclotomic-gcd adjoin test: prime divisors of `gcd(Φ_L(2), 2^n − k)`, `L = orderOf (k mod oddPart n)`

**Description.** Single adjoin needs a prime `p ∣ 2^n − k` with
`L_n := orderOf (k : ZMod (oddPart n)) ∣ p − 1`. Prime divisors of
`Φ_{L_n}(2)` satisfy `ord_p(2) = L_n` (hence `L_n ∣ p − 1`) when
`p ∤ L_n`. So any prime divisor of `gcd(Φ_{L_n}(2), 2^n − k)` with
`p ∤ L_n·n` is an adjoinable prime — *if the gcd exceeds 1*. The old
condition then follows from `pow_modEq_self_mem_A_iff_orderOf`.

**Why NEW.** Single-adjoin searches (Phases 33, 48–52) searched prime
divisors of `2^n − k` up to a bound and tested `L_n ∣ p − 1`
directly; nobody computed the cyclotomic gcd, which packages the
`p ≡ 1 (mod L_n)` filter algebraically. Honest heuristic: a prime
divisor `p` of `Φ_{L_n}(2)` has `p ≈ 2^{φ(L_n)/ω}` huge and
`2^n ≡ k (mod p)` has probability `≈ 1/p`, so the gcd is expected to
be `1` except when `Φ_{L_n}(2)` has an unusually small prime factor
(`p = O(L_n)`). This is a cheap test that likely refutes itself —
valued as a phase-stopper in the style of `LEADS_STRUCTURAL.md`
L11–L15.

**Expected impact.** Low (likely negative), but S cost.
**Effort.** S.

**Exact next Lean step.** Criterion lemma in
`Phase211NestedChain.lean`:

```lean
theorem adjoin_prime_of_orderOf_two_eq {k : ℤ} {n p : ℕ}
    (hn : n ∈ A k) (hn1 : 1 ≤ n) (hp : p.Prime) (hpn : ¬ p ∣ 2 * n)
    (hord : orderOf (2 : ZMod p) = orderOf (k : ZMod (oddPart n)))
    (hpdvd : (p : ℤ) ∣ (2 : ℤ) ^ n - k) :
    n * p ∈ A k
```
(via `preseed_adjoin_prime_iff` + `pow_modEq_self_mem_A_iff_orderOf` +
`ZMod.orderOf_dvd_card_sub_one`.) Census: for small seeds compute
`gcd(Φ_L(2), 2^n − k)` via `2^L mod (2^n − k)` and Möbius over
divisors of `L`; record whether it ever exceeds the `L`-power part.

---

## Best 3

1. **I1 — Composite-log big prime (odd track), `n = A·P`, `P ∣ 2^A − k`.**
   The only idea here with a concrete, verified, *non-pair* witness in
   the existing record (`4700063497 ∈ A(3)`, Phase 187 census notes)
   and a heuristic count that diverges faster than pair supply because
   it averages over the composite cofactor `A`. Criterion is an S
   corollary of `squarefree_dvd_two_pow_sub_iff`
   (`compositeLog_mem_A`, `CompositeLogSupply`,
   `compositeLogSupply_implies_infinite` in
   `Phase205CompositeLog.lean`); the supply theorem is the L-effort
   prize. It escapes every barrier in the table: `A` grows (not fixed
   cofactor), `ω(A) ≥ 2` eventually (not ≤1 odd prime / fixed support),
   orders at `P` and at `p ∣ A` are unrelated (not equal-order, not
   order-aligned), and the exponent at `P` is `A → ∞` (not constant).
2. **I2 — Shape census + Lean `k = 3` triple witness.** S effort,
   de-risks I1/I3/I4 immediately: classify the Phase 47/49–52/187 hits
   by shape and verify `4700063497 ∈ A(3)` in Lean via
   `compositeLog_mem_A`. If composite-log/triple shapes dominate for
   odd `k`, the project's pair-focused supply hypotheses
   (`SelfLogSupplyOdd`, `ReciprocalTwoPrimeSupply`) should be demoted
   for odd `k` in favour of `CompositeLogSupply`.
3. **I3 — Even-track three-prime criteria + even composite-log**
   (`three_prime_dvd_iff`, `two_mul_three_prime_dvd_iff`,
   `compositeLogEven_mem_A` in `Phase206ThreePrime.lean`). S-effort
   criteria completing Phase 187's pair criteria to triples, carrying
   I1 to the even track where the project's terminal package lives.
   An even composite-log supply would bypass `SignedEquidHypFour`
   (pair equidistribution) for even `k` outright.

Runner-up: **I4 (preseed double-adjoin)** — the first adjoin mechanism
not already refuted at step 1, with a clean iff
(`preseed_adjoin_two_primes_iff`) and a decisive small-seed census.
**I5 (log-primitive Bang)** has the largest impact if true (removes
`AbcPow10` for all `k`) but is XL/Baker-depth; its S-cost reduction
lemma (`omegaFour_pos_of_logPrimitive`) and q-major census should be
run before any theorem attempt.
