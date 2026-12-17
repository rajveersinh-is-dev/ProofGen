# Phase 13 — Operation Factorized Target: Final Report

**Outcome: FAILED to achieve G1–G4.** No fixed `k ∈ K_remaining` was solved, no new
infinite class was reached unconditionally, no named-conjecture equivalence was proved,
and no disproof was found. G0 (repair) was completed in two passes after the red team
caught the first pass as incomplete. This report does not relabel the failure as success.

---

## 1. Primary target status

Erdős Problem 479 remains **OPEN** on
`K_remaining = ℤ \ ({0, −1, 1} ∪ {±2^i : i ≥ 1})`.
`Statement.lean` is byte-identical (0-byte diff).

## 2. G0 repairs

| Finding | Repair |
|---|---|
| `R4PS ⇒ H2♯` invalid (unboundedness ≠ density) | Withdrawn at the bridge, at the §2.4 table, in the §2.4 text, and in §6. Only the unbounded form `H2♯_∞` is now claimed to follow from R4PS. |
| `log_2 p ≤ d_p` false (`p = 5`) | Corrected to `log_2 (p−1) ≤ d_p` with the counterexample recorded. |
| §3.6 primitive-divisor scope | `d_p ∣ e` hypothesis added, with the `k = −30, p = 79, a_p = 23, d_p = 39, q = 179` counterexample. |
| Phase 10 barriers presented as machine-checked | Scope notes added to `PHASE10_PRIME_SUPPLY_ATTACKS.md` and `PHASE10_UNRESOLVED_OBLIGATIONS.md`. |
| Minor: Bridge 2.1 bound for `k < 0` | Corrected to `2p + log_2(1 + |k|)`. |
| Minor: descent-forest König's lemma | **Not repaired** (file outside the G0-authorised set); recorded in the obligations. |

## 3. Kernel-checked results

`ProofGen/Erdos479/Phase13FactorizedTarget.lean` (15 theorems, all on
`[propext, Classical.choice, Quot.sound]`):

1. `compositeSharp_of_squarefree_carmichael`: odd squarefree `M` with
   `r − 1 ∣ M − 1` for every prime `r ∣ M` is sharp for every `p`.
2. `carmichael_divisor_mem_A`: such an `M`, if `M ∣ 4^p − k` and
   `M ≡ a_p (mod d_p)`, gives `2·p·M ∈ A k` for even `k`.
3. `three_mul_mem_A_125_of_mem_A_five`: `t ∈ A 5 → 3t ∈ A 125` (a new transfer chain:
   LTE when `3 ∣ t`, Fermat-on-base when `3 ∤ t`).
4. `A_125_infinite_of_A_five_infinite`: `(A 5).Infinite → (A 125).Infinite`
   (conditional; both targets are open).
5. `eq_zero_of_infinite_prime_dvd`: an integer divisible by every prime in an
   infinite set is zero.
6. `eq_two_pow_of_infinite_prime_dvd_sub`: homogeneity rigidity core (S4 Fact 0.5) —
   if infinitely many primes divide `k − 2^A`, then `k = 2^A`.
7. `not_isSquare_two_of_mod_eight`: for `p ≡ 3, 5 (mod 8)`, `2` is not a square mod `p`.
8. `even_of_two_pow_eq_sq_of_not_isSquare`: if `2` is not a square mod `p`, `c ≢ 0`,
   and `2^a ≡ c²`, then `a` is even.
9. `not_selfLog_of_mod_eight`: for `p ≡ 3, 5 (mod 8)`, no odd prime `a > 2` can have
   `2^a ≡ c² (mod p)`; this is the S1 parity obstruction against self-log supply for
   square targets `k = c²`.
10. `mod_three_eq_one_of_prime_dvd_four_pow_add_three`: every odd prime `q ≠ 3`
    dividing `4^p + 3` satisfies `q ≡ 1 (mod 3)` (the `k = −3` Eisenstein norm-form
    constraint, proved by an order-3 argument).
11. `mod_five_eq_one_or_four_of_prime_dvd_four_pow_sub_five`: for `p ≥ 2`, every odd
    prime `q ≠ 5` dividing `4^p − 5` satisfies `q ≡ 1` or `4 (mod 5)` (the `k = 5`
    constraint via quadratic reciprocity).
12. `prime_dvd_two_pow_sub_or_add_of_dvd_four_pow_sub_sq`: the host-factor criterion for
    square targets: `q ∣ 4^p − c²` ⟹ `q ∣ 2^p − c` or `q ∣ 2^p + c`.
13. `NetworkSupply` (def) and `networkSupply_implies_infinite`: the squarefree-network
    supply hypothesis (Phase 10 exact `iff`) implies `(A k).Infinite`.
14. `networkSupply_implies_solutionSet_infinite`: the same for `solutionSet k`, `k ≠ 1`.
15. `trackF_composite_mem_A`: the odd-track composite criterion: `p` prime,
    `M > 0`, `Nat.Coprime p M`, `p ∣ 2^M − k`, `M ∣ 2^p − k`, and
    `orderOf (2 : ZMod M) ∣ p(M − 1)` ⟹ `p·M ∈ A k`. The coprimality is essential
    (the `p = M = 5` census case fails without it).

## 4. Programme results

- **Factorized targets (S1, `PHASE13_FACTORIZED_TARGETS.md`).** Exact cyclotomic host
  criteria; even/odd `c` split (for odd `c`, `n` is odd and the square factorization is
  vacuous); ranking `36 > 125 > 5 > 9 > 49 > −3`; sharpest sub-lemma the `A(5) → A(125)`
  transfer. S1's parity obstruction is now kernel-checked (`not_selfLog_of_mod_eight`):
  for `p ≡ 3, 5 (mod 8)` no odd prime `a > 2` satisfies `2^a ≡ c²`, so self-log supply for
  `k = c²` is confined to `p ≡ 1, 7 (mod 8)`. An extended exact `k = 9` search to
  `p ≤ 300,000` found only the two known Phase 9 witnesses (both `p ≡ 7 mod 8`) and no new
  hit. No new seed.
- **Signed pairs (S2, `PHASE13_SIGNED_PAIRS.md`).** 37 signed pairs for
  `c = 3, 5, 6, 7, 11` with `p ≤ 5000`, all independently revalidated. **0 give
  `pq ∈ A(c²)`**; the 6 that give `pq ∈ A(c)` are exactly the `(+,+)` pattern. A
  structural reason is given (membership forces `q ∣ c(c − s)`, `p ∣ c(c − t)`), and no
  parametric pattern exists because fixing one prime bounds the other.
- **Norm forms (S3, `PHASE13_NORM_FORMS.md`).** For `k = −3`, every prime divisor of
  `4^p + 3` is `≡ 1 (mod 3)`; for `k = 5, 125`, every odd divisor `≠ 5` is
  `≡ ±1 (mod 5)`. These constrain `a_p` only modulo small factors of `d_p`: necessary
  constraints, not supply. Verdict: fixed-modulus dead ends.
- **Mechanism audit (S4, `PHASE13_MECHANISM_AUDIT.md`).** Homogeneity rigidity
  (Fact 0.5): any mechanism whose target exponent is a constant `A` reaches only
  `k = ±2^A`, i.e. exactly the classes `K_remaining` excludes. Untwisted Carmichael
  constructions are provably empty on `A(k)` for `k ≠ 2`; Lucas–Carmichael is
  orthogonal to `ord_p(2)` beyond parity. Only a *twisted* subset-product mechanism
  survives, conditionally, with its subset-product lemma missing. No mechanism proves
  or refutes infinitude for any `k ∈ K_remaining`.
- **Red team (S5, `PHASE13_REDTEAM_AUDIT.md`).** 41 items audited. It confirmed
  `prime_dvd_four_pow_sub_dichotomy` (0 counterexamples in 5,935,304 explicit triples)
  and the `k = 9` parity claim, and it caught the incomplete G0 repair and two wrong
  ledger justifications, all now repaired. The König's-lemma defect remains documented.

## 5. Recursion fixpoint

`PHASE13_RECURSION_LEDGER.md` runs four full steps R1–R4. Every branch reduces to the
master supply statement. No live mechanism remains that is not the supply in new
notation.

## 6. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8260 jobs)`, 0 errors,
  0 `sorry` warnings (pre-existing style lints only).
- Axiom audit: **exit 0**, **395** declarations, **0** non-standard axioms.
- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan: **0 code hits**.
- `phase13_verify_suite.py`: **exit 0**, `PASS` (191 Phase 11/12 witnesses + 37 signed
  pairs revalidated exactly).

## 7. WHAT IS NOT PROVED

- Erdős Problem 479 for any `k ∈ K_remaining`.
- The master supply statement, `ReciprocalTwoHypothesis`, `ReciprocalFourPrimeSupply`,
  `ReciprocalCompositeSupply`, `SelfLogSupply`, `SelfLogSupplyOdd`.
- Any seed for `k = 5`, `9`, `36`, `49`, `125`, `−3` or any other target.
- `(A 5).Infinite`; hence the `A(125)` transfer remains conditional.
- The existence of a sharp composite divisor of `4^p − k` in class `a_p` for any
  `k ∈ K_remaining`.
- The analytic average-supply hypothesis `HD′`.
- Any priority claim: web search was unavailable (HTTP 402) and there is no
  MathSciNet/zbMATH access.

## 8. Honest assessment

The factorized-target route did not break the supply barrier. The square factorization
helps only in the even track (`n` even), which is unavailable for odd `k`; signed pairs
collapse to the base case; norm forms give necessary characters only. The phase's real
output is kernel-checked structure (Carmichael sharpness, one new transfer chain) and a
cleaner, better-audited statement of the obstruction. That is not a breakthrough.

## 9. Recommendation

Do not run another generic supply round. The only routes with any remaining structural
content are (i) a genuinely new prime-divisor theorem for fixed `k` (analytic or
algebraic), (ii) a new non-multiplicative transfer, or (iii) a proof that the master
supply is equivalent to a named conjecture. Absent one of those, further phases will
keep reproducing the same fixpoint.
