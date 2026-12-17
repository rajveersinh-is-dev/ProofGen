# Phase 13 — Novelty Audit

Taxonomy: **1** standard/formalization; **2** known solved family; **3**
reformulation/extraction; **4** candidate-new theorem (not found in searched literature);
**5** candidate-new obstruction; **6** conditional reduction; **7** finite computational
witness; **8** refuted claim.

> Search caveat: no web search (HTTP 402) and no MathSciNet/zbMATH access. "Not found"
> means not found in the local corpus (Tang, erdosproblems.com snapshot, OEIS snapshots,
> repository).

## Lean results

| Declaration | Class | Assessment |
|---|---|---|
| `compositeSharp_of_squarefree_carmichael` | **3** | Elementary sufficient condition: squarefree ⇒ `e = 1`; `ord_r(4) ∣ r − 1 ∣ M − 1 ∣ p(M−1)`. Useful, standard in content, formalization is the contribution. |
| `carmichael_divisor_mem_A` | **6** | Composition of the above with `composite_spectrum_mem_A`; a conditional reduction, not a supply theorem. |
| `three_mul_mem_A_125_of_mem_A_five` | **4\*** | New transfer `t ∈ A 5 → 3t ∈ A 125`, assembled from the LTE transfer (`3 ∣ t`) and the Fermat-on-base transfer (`3 ∤ t`). Not found in the local corpus; priority unverified. |
| `A_125_infinite_of_A_five_infinite` | **6** | Conditional infinitude transfer; `A 5` is still open, so no new class is reached unconditionally. |
| `eq_zero_of_infinite_prime_dvd` | **3** | Elementary: infinite prime divisors force zero (finite `primeFactors`). Kernel-checked form of a standard argument. |
| `eq_two_pow_of_infinite_prime_dvd_sub` | **3/5** | Homogeneity rigidity core (S4 Fact 0.5): constant-target mechanisms reach only `k = 2^A`. A no-go, not a new existence result. |
| `not_isSquare_two_of_mod_eight` | **1** | Standard: Euler criterion via `ZMod.exists_sq_eq_two_iff`. |
| `even_of_two_pow_eq_sq_of_not_isSquare` | **3** | Elementary parity argument in `ZMod p`; the formalization is the contribution. |
| `not_selfLog_of_mod_eight` | **5** | Kernel-checked parity obstruction (S1) for square targets `k = c²`: no odd prime `a > 2` with `2^a ≡ c²` when `p ≡ 3,5 (mod 8)`. A no-go. |
| `mod_three_eq_one_of_prime_dvd_four_pow_add_three` | **5** | Kernel-checked Eisenstein constraint: `q | 4^p + 3`, `q` odd prime, `q ≠ 3` ⟹ `q ≡ 1 (mod 3)`. Necessary only; a fixed-modulus constraint. |
| `mod_five_eq_one_or_four_of_prime_dvd_four_pow_sub_five` | **5** | Kernel-checked reciprocity constraint: `p ≥ 2`, `q | 4^p − 5`, `q` odd prime, `q ≠ 5` ⟹ `q ≡ 1 or 4 (mod 5)`. Necessary only. |
| `prime_dvd_two_pow_sub_or_add_of_dvd_four_pow_sub_sq` | **3** | Host-factor criterion: a prime divisor of `4^p − c²` divides `2^p − c` or `2^p + c`. Elementary, from `Nat.sq_sub_sq`. |
| `NetworkSupply` + `networkSupply_implies_infinite` / `_solutionSet_infinite` | **6** | Conditional bridge: the Phase 10 network supply implies infinitude. The supply itself is unproved. |
| `PHASE13_TARGET_SELECTION.md` | **7** | Data-driven target choice from the divisor-spectrum JSON: best validated conversion at `k = −3`, no evidence for an expensive generic seed hunt. |
| `trackF_composite_mem_A` | **3** | Odd-track composite sharpness criterion (with the essential `Nat.Coprime p M`); a sufficient condition, not a supply theorem. |
| `phase13_k9_extended.json` (`p ≤ 300,000`) | **7** | Finite search: 2 self-log hits, both known Phase 9 witnesses, no new hit. |
| `phase13_k9_rescoped_600k.json` (`p ≤ 600,000`, `p ≡ 1,7 mod 8`) | **7** | Parity-re-scoped finite search: 24,494 primes tested, still only the same 2 known self-log hits. |

## Programme outputs

| Output | Class | Assessment |
|---|---|---|
| `PHASE13_FACTORIZED_TARGETS.md` (S1) | **3/5** | Structural analysis; no new seed. |
| `PHASE13_SIGNED_PAIRS.md` (S2) | **7** | Finite search witnesses only. |
| `PHASE13_NORM_FORMS.md` (S3) | **5** | Fixed-character constraints; likely a no-go for supply. |
| `PHASE13_MECHANISM_AUDIT.md` (S4) | **3/6** | Mechanism audit; candidate mechanism at best conditional. |
| `PHASE13_REDTEAM_AUDIT.md` (S5) | **8** | Adversarial audit; verdicts per claim. |

## Outcome

**G1–G4: NOT ACHIEVED** (pending the final subagent verdicts). No fixed `k ∈ K_remaining`
was solved, no new infinite class was reached, no named-conjecture equivalence was proved,
no disproof was found. Phase 13 is classified as a documented failure with kernel-checked
structural progress.
