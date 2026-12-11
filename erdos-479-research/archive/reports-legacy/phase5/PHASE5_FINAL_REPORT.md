# Erdős Problem 479 — Phase 5 Final Research Report (`Operation Bottleneck Elimination`)

- **Project Branch**: `erdos-479-phase5` (branched cleanly from `erdos-479-phase4` `f855cd9`)
- **Primary Target Conjecture**: `ProofGen.Erdos479.Erdos479Statement`:
  \[\forall k \in \mathbb Z,\quad k \ne 1 \implies A(k) := \{n \in \mathbb N_{>0} : n \mid 2^n - k\}\text{ is infinite.}\]
- **Unresolved Domain**: $K_{\mathrm{remaining}} = \mathbb Z \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$.
- **Final Honest Status**: **PARTIALLY SOLVED — `Erdos479Statement` remains OPEN on $K_{\mathrm{remaining}}$.**

---

## 1. Executive Summary & Headline Phase 5 Advances

Phase 5 systematically audited Phase 4's reductions, exposed and removed hidden circularity, resolved multiple open research branches mathematically and in Lean 4, and sharpened the structural frontier:

1. **Audit & Replacement of Phase 4 Tautology (`ReductionAudit.lean`)**:
   - Proved formally (`weakened_disjunction_iff_infinite`) that Phase 4's `H_seeded_noncoprime_adjoin k ∨ H_multi_pair k ∨ H_analytic_anchored k` is propositionally equivalent to `(solutionSet k).Infinite` for `k ≠ 1`, because `H_multi_pair` is itself equivalent to infinitude (`H_multi_pair_iff_solutionSet_infinite`).
   - Replaced this with the genuinely constructive conditional reduction **`erdos_479_reduced_to_H_alt_or_ExpFamAP`**:
     for $k \in K_{\mathrm{remaining}}$, $(H_{\mathrm{alt}}(k) \lor H_{\mathrm{analytic\_anchored}}(k) \lor \mathrm{ExpFamAP}(k)) \implies (A(k)).\mathrm{Infinite}$.
   - Closed `H_seeded_neg_two_pow` for ALL `i ≥ 1` (including `i = 2^a` via `NegTwoPow.lean`) and proved the exact two-sided 2-adic tail invariant `neg_two_pow_chain_two_val_tail` (catching and resolving the missing `2^b * m < 2^a` case witnessed by `3 ∈ A(-2^{16})`).
   - Proved König finite-branching equivalence `H_fs1_implies_H_seeded` and general finite-set FLT / corrected twisted-cyclotomic criteria (`flt_divisor_finset_mem_A_iff`, `flt_divisor_pair_mem_A_iff`, `twisted_cyclotomic_mem_iff`).

2. **Unconditional Order-Power, Lifting & Triangularity Theorems (`OrderLiftingAndShift.lean`)**:
   - **N2 Exact Odd-Exponent Cap (`orderOf_k_prime_pow_eq_of_mem_A`)**: $\mathrm{ord}_{p^e}(k) = \mathrm{ord}_p(k)$ for every odd $p^e \mid n \in A(k)$, sharpening divisibility to $p^e \mid k^{\mathrm{ord}_p(k)} - 1$ (`odd_prime_pow_dvd_k_pow_orderOf_sub_one`).
   - **N3 Lifting Dichotomy (`infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes`)**: For $k \notin \{-1, 0, 1\}$, infinite $A(k)$ forces EITHER unbounded outside-order index $X(n) = \Lambda(n)/\gcd(\Lambda(n), n)$ OR infinitely many base-$k$ order-Wieferich primes $p \in W_k^*$ with $p^2 \mid n \in A(k)$.
   - **N4 Unconditional `d = 1` Elimination of $\omega_o \le R$ (`finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n`)**: Without ANY bound on the number of odd prime factors $\omega_o(n)$, if $\forall p \mid n_{\mathrm{odd}}$, $\mathrm{ord}_p(2) \mid C \cdot n$ ($k \notin \{-1,0,1\}$, $C \ge 1$), then $(p : \mathbb Z) \mid k^C - 1$, forcing `{n ∈ A k | ...}.Finite`. (Also proved general triangularity `monomial_triangular_order_primeFactors` separating `q = 2 ∧ 2 ∣ n`.)
   - **Group E Sharp NGW Shift & Bang/Alekseyev Bounds**: Proved `shift_order_dvd_u_pow_bound` ($M \mid u^{D/\gcd(D, n-s)} - 1$), unconditional finiteness `finite_ngw_linear_shift_of_not_two_pow`, super-threshold no-cycle theorem `alekseyev_no_nontrivial_power_cycle`, and `bang_adjoin_index_bound` ($d < p \le |k^{d/\gcd(d,n)} - 1|$).

3. **Exact Power-Transfer IFF & Density-1 + Prime-Power-Gap Multiplicity (`TransferAndMultiplicity.lean`)**:
   - **Exact Power-Transfer IFF (`exact_power_transfer_mem_A_iff`, `exact_power_transfer_zero_iff`)**: Complete necessary-and-sufficient criterion for $m t \in A(c^m)$ given $t \in A(c)$ ($c \ne 0$, $m \ge 1$): `(2 ∣ m → Even c)` together with `¬ p ∣ c ∧ orderOf ((2 : ZMod p)^t * c⁻¹) ∣ m` for every odd prime `p ∣ m`, via LTE congruence lifting `modEq_pow_prime_pow_from_ge`.
   - **Natural Density-1 Multiplicity (`density_one_exists_two_gt_one_mem_A`)**: Proved in Lean that EVERY $k \notin \{1, 3\}$ outside the zero-density prime-power gap $(k \bmod 6 \in \{1, 3\} \land |2-k| = p^e)$ admits at least two distinct solutions $n_1 \ne n_2 > 1$ in $A(k)$.
   - **Infinite Composite Families Inside the Prime-Power Gap**: Formalized `two_prime_add_prime_pow_mem_A`, general `(p, q)` AP family `crt_prime_pair_gap_family_mem_A`, and concrete infinite gap families:
     - `85 ∈ A(2 + 5^m)` for `m % 16 = 4` (`eighty_five_mem_A_two_add_five_pow`), and
     - `217 ∈ A(2 + 7^m)` for `m % 15 = 3` (`two_hundred_seventeen_mem_A_two_add_seven_pow`),
     both in `k ≡ 3 [ZMOD 6]` with `|2 - k| = p^m`.

---

## 2. Verification & Trust-Base Baseline (Reproduced After Final Edit)

| Check | Command | Exact Result |
|---|---|---|
| Baseline (Phase 4 `f855cd9`) | `lake build` & `AxiomAudit.lean` | Exit `0`, `6540` jobs, `119` audited declarations |
| Phase 5 Full Project Build | `lake build` | **Exit `0`**, **`6546` jobs**, zero errors, zero `sorry` warnings |
| Phase 5 Axiom Audit | `lake env lean erdos-479-research/formal/AxiomAudit.lean` | **Exit `0`**, **`159` declarations audited** (`119` Phase 1–4 + `40` Phase 5); only `[propext]`, `[propext, Quot.sound]`, `[propext, Classical.choice, Quot.sound]` |
| Forbidden Marker Scan | `Select-String -Path "ProofGen\Erdos479\*.lean" -Pattern "\bsorry\b\|\badmit\b\|\baxiom\b\|\bnative_decide\b\|\bUnsafe\b"` | Single prose doc-comment match (`SpecialCases.lean:9`); zero code markers |
| Target Integrity | `git diff erdos-479-phase4 -- ProofGen/Erdos479/Statement.lean` | Empty diff (target statement completely untouched) |
| Cycle 3 Witness Suite | `python erdos-479-research/research/computations/phase5_scripts/phase5_cycle3_verify.py` | **Exit `0`**, `cycle3_verify.json`: verified `[-500, 500]` (`798` non-gap, `201` gap points), `c=4,t=4` (`34` transfers `≤ 100`), `c=5,t=3`, `85 ∈ A(2+5^m)`, `217 ∈ A(2+7^m)`, `3 ∈ A(-2^{16})`, Bang bounds |

Additional computational evidence logs verified on `erdos-479-phase5`:
- `cycle1_probes.json`: chains in $[2, 2 \times 10^5]$ & $[2, 10^6]$, 51 gap cases ($37$ with $\ge 2$ solutions $\le 10^6$, $14$ with $1$, `k=3` with $0$ in $[2, 10^6]$).
- `cycle1_flt_chains.json`: `151` FLT divisor hits; two-prime $p \cdot q \in A(k)$ found for 5 stubborn gap cases (`k ∈ {-99, -29, -21, 9, 75}`).
- `cycle1_dynamics_subclasses.json`: `45` CRT pair classes.
- `cycle2_transfer_test.json`: `30` new transfer branch `2^t ≡ c (mod p)` hits (`m = t * p^r`).
- `cycle2_deep_probes.json`: `W_k^*` primes $\le 5000$, shift hits $2^n - k \in A(k)$, `(Λ, U, X)` profiles.

---

## 3. Research Group Summaries & Honest Obstructions

- **Group A (`H_seeded_noncoprime_adjoin`)**: Proved `H_seeded_neg_two_pow` for all `i ≥ 1`, sharpened `neg_two_pow_chain_two_val_tail`, and proved König equivalence `H_fs1_implies_H_seeded` (`adjoinStepLe_one_finite`) plus bounded-rank `H_fs2_implies_infinite`. **Open**: proving `H_seeded_noncoprime_adjoin k` unconditionally for any `k ∈ K_remaining`.
- **Group B (`H_multi_pair` & `ExpFamAP`)**: Exposed `H_multi_pair k ↔ (solutionSet k).Infinite` (`weakened_disjunction_iff_infinite`), formulated non-tautological exponent-first `ExpFamAP` (`ExpFamAP_implies_infinite`), and established `erdos_479_reduced_to_H_alt_or_ExpFamAP`. **Open**: constructing an aligned AP exponent family unconditionally.
- **Group C (`FLT` & Cyclotomic)**: Formalized general finset `flt_divisor_finset_mem_A_iff` and pair `flt_divisor_pair_mem_A_iff`; refuted bare `Q ≡ 1 [MOD D]` twisted cyclotomic condition (`p=19, ζ=7, D=3, k=4, n=8, Q=7`) and formalized the repaired exact iff `twisted_cyclotomic_mem_iff`.
- **Group D (Orders, Lifting, Monomial)**: Proved N2 (`orderOf_k_prime_pow_eq_of_mem_A`), N3 Lifting Dichotomy (`infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes`), and N4 (`monomial_triangular_order_primeFactors`, `finite_mem_A_of_forall_prime_orderOf_two_dvd_mul_n`). **Remaining Gap**: `d ≥ 2` monomial chains (`v_{p_i}(n) = 1` with `p_i^2 ∣ orderOf (2 : ZMod p_{i+1})`) without `ω_o ≤ R`.
- **Group E (NGW Shift, Bang, Alekseyev)**: Formalized `shift_order_dvd_u_pow_bound`, `finite_ngw_linear_shift_of_not_two_pow`, `alekseyev_no_nontrivial_power_cycle`, and `bang_adjoin_index_bound`.
- **Group F (Power Transfer & Multiplicity)**: Formalized `exact_power_transfer_mem_A_iff`, `exact_power_transfer_zero_iff`, `density_one_exists_two_gt_one_mem_A`, `crt_prime_pair_gap_family_mem_A`, `eighty_five_mem_A_two_add_five_pow`, and `two_hundred_seventeen_mem_A_two_add_seven_pow`.

---

## 4. OpenCode Model Utilization

Both mandatory OpenCode models were configured and executed via `erdos-479-research/research/computations/phase5_scripts/run_opencode_agents.py` using `--standalone --auto` with `stdin=DEVNULL` and isolated output files under `erdos-479-research/agent_outputs/phase5/`. Execution logs are recorded verbatim in `erdos-479-research/research/computations/phase5_results/wave*_exec_log.json`.

### Exact Model Identifiers
- **SubQ Savant**: `opencode/subq-savant-1.4-free`
- **Tinsel Alpha**: `opencode/tinsel-alpha-free`

### Invocation Counts & Wave Execution Logs (Verified from `wave*_exec_log.json`)
(Plus `test_2agents_log.json`, an initial 2-agent pre-`--standalone` connectivity test that timed out twice at `240.03s`.)

| Wave / Log File | `subq-savant-1.4-free` (OK / Total) | `tinsel-alpha-free` (OK / Total) | Notes |
|---|---:|---:|---|
| `wave1_exec_log.json` | 0 / 7 (7 TIMEOUT @ 240s) | 4 / 7 (3 TIMEOUT @ 240s) | Initial broad multi-question prompts; Tinsel succeeded on Groups B, C, E, F (`158.58s–227.09s`). |
| `wave1b_exec_log.json` | 0 / 3 (3 TIMEOUT @ 480s) | 3 / 3 (`191.81s–218.5s`) | Tinsel completed Groups A, D, G (`W1_Tinsel_GroupG_Adversarial`); SubQ timed out even at 480s on broad prompts. |
| `wave2_subq_exec_log.json` | 3 / 12 (9 TIMEOUT @ 240s) | — | SubQ completed `W2_SubQ_GroupD_LiftingDichotomy` (`212.49s`), `W2_SubQ_GroupD_MonomialTriangular` (`193.99s`), `W2_SubQ_GroupF_Transfer` (`179.61s`). |
| `wave3_subq_exec_log.json` | 7 / 9 (2 TIMEOUT @ 320s) | — | Tuning prompt length to `≤ 25` single-target lines yielded 7/9 SubQ completions (`149.63s–284.06s`): `GroupC_Subgroup`, `GroupC_FLTPair`, `GroupE_ShiftThreshold`, `GroupE_NewFamily`, `GroupF_Multiplicity`, `GroupF_BaseTransfer`, `GroupG_Lean`. |
| `wave4_exec_log.json` | 1 / 2 (`W4_SubQ_GroupA_Hfs1` `234.84s`; `GroupB_ExpFamAP` TIMEOUT @ 300s) | 3 / 3 (`50.5s–135.49s`) | Cross-examination & Lean refereeing: `W4_Tinsel_CrossExam_SubQ_Transfer`, `W4_Tinsel_CrossExam_SubQ_Triangular_Twist`, `W4_Tinsel_GroupG_LeanRef`. |
| `wave5_exec_log.json` & `wave5b_exec_log.json` | 0 / 2 (2 TIMEOUT @ 300s) | 1 / 1 (`153.15s`, `12199` chars) | Final Lean 4 refereeing: `W5_Tinsel_Referee` audited all 3 finalized Phase 5 Lean modules (`rc=0`); `W5_SubQ_Referee` & `W5b_SubQ_Referee` timed out at `300s`. |
| **Phase 5 Waves Total** | **11 OK / 35 launched** | **11 OK / 14 launched** | **22 completed reports across both required models (`49` wave runs total)**. |

### Parallel Execution Strategy & Availability Observations
- Running 6+ concurrent workers (`--workers 6`) without `--standalone` hung; adding `--standalone` and `stdin=DEVNULL` resolved deadlocks cleanly.
- `opencode/tinsel-alpha-free` handled full multi-part & multi-file prompts in `50.5s–227.09s` (`11/11` OK after Wave 1).
- `opencode/subq-savant-1.4-free` exhibited latency/timeout sensitivity to long/multi-part prompts (`24` timeouts on large prompts), but delivered high-precision algebraic derivations in `149.63s–284.06s` once prompts were scoped to single theorems (`Waves 2–4`).

### Independent Discoveries, Disagreements & Resolutions
- **SubQ Savant independent discoveries**: Exact Power-Transfer IFF (`W3_SubQ_GroupF_BaseTransfer`), `85 ∈ A(2 + 5^m)` (`m ≡ 4 mod 16`, `W3_SubQ_GroupF_Multiplicity`), impossibility of infinite AP inside prime-power gap, general `P`-finset FLT iff (`W3_SubQ_GroupC_FLTPair`), bounded-index subgroup refutation (`W3_SubQ_GroupC_Subgroup`), König `H_fs1 ↔ H_seeded` (`W4_SubQ_GroupA_Hfs1`), `d = 1` removal of `ω_o ≤ R` (`W2_SubQ_GroupD_MonomialTriangular`).
- **Tinsel Alpha independent discoveries**: Phase 4 tautology exposure (`H_multi_pair ↔ Infinite`, `W1_Tinsel_GroupG_Adversarial`), `ExpFamAP` replacement (`W1_Tinsel_GroupB`), `k = -(2^{2^a})` 2-adic tail invariance (`W1_Tinsel_GroupA`), `(Λ, U, X)` vs `W_k^*` dichotomy (`W1_Tinsel_GroupD`), NGW sharp threshold (`W1_Tinsel_GroupE`), Density-1 multiplicity outside prime-power gap & CRT `(p, q)` AP family (`W1_Tinsel_GroupF`, `W4_Tinsel_CrossExam_SubQ_Transfer`), plus pre-formalization Lean referee catches (`W4_Tinsel_GroupG_LeanRef`) and post-formalization audit (`W5_Tinsel_Referee`).
- **Disagreements resolved**:
  1. SubQ refuted Tinsel's bare `Q ≡ 1 [MOD D]` twisted cyclotomic claim with counterexample `p=19, ζ=7, D=3, k=4, n=8, Q=7` and derived `k^(Q-1) ≡ ζ⁻¹ (mod p)`; Tinsel verified in Wave 4 and Lean verified in `twisted_cyclotomic_mem_iff`.
  2. Prompt omission in `W2_SubQ_GroupD_LiftingDichotomy` caused SubQ to analyze `{k^{n-1}≡1}` instead of `A(k)`; Antigravity discarded that ungrounded derivation and independently verified/formalized `infinite_imp_unbounded_outsideOrderIndex_or_infinite_wieferichOrderPrimes` on `A(k)`.
  3. Antigravity Lean formalization + `W4_Tinsel_GroupG_LeanRef` caught missing `2^b * m < 2^a` cases in `neg_two_pow_chain_two_val_tail` (`3 ∈ A(-2^{16})`), missing `q = 2 ∧ 2 ∣ n` branch in `monomial_triangular_order_primeFactors`, and docstring scope notes recorded in `phase5_referee_reviews.md`.

All 22 completed agent markdown artifacts are preserved verbatim in `erdos-479-research/agent_outputs/phase5/`.
