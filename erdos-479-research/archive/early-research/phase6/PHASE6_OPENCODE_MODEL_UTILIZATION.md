# Phase 6 — OpenCode Model Utilization & Concurrency Log

## 1. Configured Models & Execution Harness
Phase 6 configured both mandatory OpenCode models strictly via [run_opencode_phase6.py](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/computations/phase6_scripts/run_opencode_phase6.py) (`opencode v2.4.3`, flags `--standalone --auto`, `stdin=DEVNULL`, disjoint output paths, JSON execution logs):

- **SubQ Savant**: `opencode/subq-savant-1.4-free`
- **Tinsel Alpha**: `opencode/tinsel-alpha-free`

No alternative or fallback OpenCode models were substituted when free quota became exhausted in Wave 2 and Wave 3; all failed runs and quota errors are recorded verbatim below.

## 2. Exact Wave Summary (From `wave*_exec_log.json`)

| Wave / Log File | `opencode/subq-savant-1.4-free` (OK / Total) | `opencode/tinsel-alpha-free` (OK / Total) | Exact Outcomes |
|---|---:|---:|---|
| [wave1_exec_log.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/computations/phase6_results/wave1_exec_log.json) | **4 / 6** (`2` TIMEOUT @ `320s`) | **5 / 6** (`1` TIMEOUT @ `240s`) | **9 / 12 OK** (`75.34s–249.94s`, `2,319–15,350` stdout chars) |
| [wave2_exec_log.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/computations/phase6_results/wave2_exec_log.json) | **0 / 6** (`6` ERROR `rc=1`) | **0 / 6** (`6` ERROR `rc=1`) | **0 / 12 OK** (`10.67s–11.93s`): all 12 failed with `Free usage limit reached` |
| [wave3_referee_exec_log.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/computations/phase6_results/wave3_referee_exec_log.json) | **0 / 1** (`1` ERROR `rc=1`) | **0 / 1** (`1` ERROR `rc=1`) | **0 / 2 OK** (`5.73s–5.74s`): both failed with `Free usage limit reached` |
| **Phase 6 Total** | **4 / 13 completed** (`2` timeout, `7` quota error) | **5 / 13 completed** (`1` timeout, `7` quota error) | **9 / 26 completed** across 3 waves (`9` preserved reports) |

*(Note: An initial pre-Wave-1 trial where tool calls were not suppressed timed out and allowed `Tinsel Alpha` to temporarily edit `TransferAndMultiplicity.lean`; that edit was immediately reverted with `git checkout -- ProofGen/Erdos479/TransferAndMultiplicity.lean`, and all subsequent manifests enforced `"Do NOT call tools. Reply in plain markdown text only."`.)*

## 3. Completed Wave 1 Reports & Mathematical Contributions

### SubQ Savant (`opencode/subq-savant-1.4-free`, 4 Completed)
1. **`W1_SubQ_TrackC_MonomialD2`** (`rc=0`, `178.62s`, `2,337` chars): Formulated Zsigmondy `d ≥ 2` square-chain obstruction vs. bounded height finiteness (`H_excess(n) ≤ H`).
2. **`W1_SubQ_TrackD_Alignment`** (`rc=0`, `249.94s`, `2,815` chars): Proposed `NAP(k)` and recursive prime-extension `R(k)`. Antigravity audit caught the bare `NAPBare` constant-`Q` loophole (`bare_NAP_of_odd_mem_A`) and formalized the repaired `NAPUnbounded` + `RecurrenceAlign` (`R(k)`).
3. **`W1_SubQ_TrackE_Synthesis`** (`rc=0`, `75.34s`, `2,319` chars): Synthesis of Track C excess-chain bounds and Track B transfer bounds.
4. **`W1_SubQ_TrackF_LTE_pAdic`** (`rc=0`, `184.75s`, `2,329` chars): Formulated the exact `p`-adic valuation formula `min(v_p(2^h-1)+v_p(n), v_p(k^e-1))`. Antigravity caught missing `k = ±1` and `k = 2^n` guards and proved the sound divisibility form `padicVal_two_pow_sub_k_dvd_of_mem_A`.
- Timed out: `W1_SubQ_TrackA_Anatomy` (`320.05s`), `W1_SubQ_TrackB_PrimePowerGap` (`320.08s`).

### Tinsel Alpha (`opencode/tinsel-alpha-free`, 5 Completed)
1. **`W1_Tinsel_TrackA_Dichotomy`** (`rc=0`, `217.17s`, `14,694` chars): Discovered the exact collapse `orderOf_k(oddPart n) = outsideOrderIndex(n)` proving `wieferichOrderPrimes` redundant, identified the `k = 0, -1` counterexamples, the `487 ∈ W_{10}^*` non-membership counterexample, the exact LTE prime-power order formula, and the 2-adic parity exclusion `odd_prime_not_dvd_mem_A_of_v2_ord_ne`.
2. **`W1_Tinsel_TrackB_DensityAndTransfer`** (`rc=0`, `236.57s`, `12,982` chars): Discovered exact `p ≥ 5` prime-power gap classification, density-1 strengthening to `≥ 3` solutions `> 1`, signed CRT `(p, q)` gap families (`85 ∈ A(2-5^m)`, `365 ∈ A(2+5^m)`, `133 ∈ A(2-7^m)`), exact negative power transfer IFF (`exact_neg_power_transfer_mem_A_iff`), and `c ≡ 5 (mod 6)` `3^r`-infinitude transfer.
3. **`W1_Tinsel_TrackC_MonomialD2`** (`rc=0`, `181.1s`, `13,077` chars): Proved the exact `ExcessEdge`/`ExcessChainBound` finiteness induction theorem unifying all `d ≥ 0` (`finite_mem_A_of_orderOf_two_dvd_mul_pow_of_excessChainBound_le`) and mapped the Zsigmondy chain barrier.
4. **`W1_Tinsel_TrackE_Synthesis`** (`rc=0`, `159.53s`, `15,350` chars): Integrated Phase 6 cross-track dependency graph, Lean module decomposition, and open-problem audit.
5. **`W1_Tinsel_TrackF_Dynamics_Analytic`** (`rc=0`, `180.83s`, `8,133` chars): Formulated `GoodPrimeStep`, `GoodBlockStep`, and squarefree-block infinitude criteria.
- Timed out: `W1_Tinsel_TrackD_Alignment` (`240.03s`).

## 4. Independent Antigravity Verification Compensation for Wave 2–3 Quota Exhaustion
Because OpenCode returned `Free usage limit reached` across all 14 Wave 2 and Wave 3 calls, every Phase 6 theorem was independently verified by:
1. Full formal proof in Lean 4 + Mathlib (`v4.36.0`) by Antigravity (`34` new audited theorems, zero `sorry`),
2. Full `lake build` (`6,552` jobs, exit `0`) and `AxiomAudit.lean` (`193` theorems audited on `[propext, Classical.choice, Quot.sound]`),
3. Independent Python exhaustive checks (`phase6_probes.py`, `phase6_gap_deep_probe.py`, `phase6_cycle4_verify.py` — all exit `0`, zero mismatches).
