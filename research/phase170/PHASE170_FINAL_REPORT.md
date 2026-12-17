# Phase 170 — Not AveragedChebotarev (tier B + C(i))

**Outcome: `¬AveragedChebotarevHypFour` under named ℓ=3 lower-bound
hypothesis (∀k); AP piece unconditional; cubic piece pinpointed.**

New file `Phase170NotAvgCheb.lean` (13 theorems):
- **Tier B:** `ℓ3SplitLowerHyp170 k` (∃X₁ ∀X≥X₁ splitM4(3,k)(X) ≥
  (1/6−1/100)X/logX) ⟹ `not_AveragedChebotarevHypFour_of_ℓ3SplitLowerHyp170`
  ∀k (Finset.single_le_sum at ℓ=3; discrepancy 41/900·X/logX
  beats CX/(logX)² eventually).
- **Tier C(i) unconditional (k≠0):** mod-6 AP count via Mathlib
  PNT-AP (`Nat.tendsto_card_prime_modEq_mul_log_div_atTop`):
  `apFinset169 X 3 (E4' 3 k)` card ~ X/(2logX), eventually
  ≥(1/2−1/100)X/logX (exceptional set |E4'|≤2).
- **Tier C(ii):** ℓ=3 expansion `split = (1/3)APcount +
  (1/6)Σ_{j∈{1,2,4,5}}S_j`; reduction `split ≥ A/3 − B/6`;
  named `CubicCharSumSmall170 k` (Σ‖S_j‖≤(1/25)X/logX eventually)
  ⟹ ℓ3SplitLowerHyp170 (coeffs 49/300−1/150=1/6−1/100) ⟹ ¬AC
  (`not_AveragedChebotarevHypFour_of_cubic170`, k≠0).

Mathlib inventory: Dirichlet L nonvanishing on Re≥1 EXISTS
(`DirichletCharacter.LFunction_ne_zero_of_re_eq_one` etc.);
Wiener–Ikehara exists but real-nonneg only; PNT-AP packaged
exists (used); cubic reciprocity/Eisenstein integers ABSENT;
Chebotarev/Frobenius density ABSENT. Blocker: cubic
equidistribution of 2 mod p≡1(6) primes (splitting in
ℚ(ζ₃,∛2)) — no finite modulus decides it (proved examples).

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (9206 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **20838** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase170_verify_suite.py`: **exit 0**, `PASS` (19 checks).

## Recommendation

Commit Phase 170. Next: Phase 171 corrected terminal master
assembly (KMNCharRemainder169 + SignedEquidHypFour + AbcPow10
⟹ (A k).Infinite under finite-side conditions) + downstream
status table; cubic reciprocity foundations as later candidate.
