# Phase 10 — OpenCode Agent Accounting Ledger

In strict compliance with Section 0 (**ONLY OPENCODE SUBAGENTS ARE PERMITTED**), zero Antigravity-native subagents were spawned. All delegated research, formalization, literature audit, and adversarial refereeing were executed via `opencode v2.4.3` (`opencode run --standalone --auto -m <model>` with `stdin=DEVNULL`).

## 1. Model Availability & Failure Accounting

- **Live Probe (`2026-12-08T05:04:53Z`):** Both `opencode/subq-savant-1.4-free` and `opencode/tinsel-alpha-free` responded `OK` with exit code `0`.
- **Execution Performance:**
  - `opencode/tinsel-alpha-free`: **16 / 18** tasks succeeded (`rc=0`), 2 timed out at `420s` in Wave 1 (`w1_progB_direct_odd`, `w1_progE_indep_group`) when doing open-ended repo reads; both succeeded when retried with focused prompts in Wave 1B/2.
  - `opencode/subq-savant-1.4-free`: **0 / 9** tasks completed within `420s–480s` (`TIMEOUT`, `rc=-1`, `0–950` chars) across Waves 1 and 1B. No outputs were fabricated; all timed-out tasks were either retried in Wave 1B/2 on `tinsel-alpha-free` or recorded as `TIMEOUT`. (Note: one timed-out Wave 1 task `w1_progE_indep_group` left a scratch file `ProofGen/Erdos479/ProgrammeE.lean` which was inspected and removed before Phase 10 Lean integration.)

---

## 2. Complete OpenCode Session Ledger

| Wave | Task ID | Role | Model | Status | Duration (s) | Output Path | Checked? |
|---|---|---|---|---|---:|---|---|
| W1 | `w1_progF_phase9_audit` | Phase 9 Auditor | `opencode/tinsel-alpha-free` | `OK` | 256.32 | [`w1_progF_phase9_audit.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1_progF_phase9_audit.md) | Yes (Orchestrator) |
| W1 | `w1_progA_prime_supply_1` | Prime-Supply Analyst 1 | `opencode/subq-savant-1.4-free` | `TIMEOUT` | 420.03 | [`w1_progA_prime_supply_1.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1_progA_prime_supply_1.md) | Retried W1B |
| W1 | `w1_progA_prime_supply_2` | Prime-Supply Analyst 2 | `opencode/tinsel-alpha-free` | `OK` | 362.68 | [`w1_progA_prime_supply_2.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1_progA_prime_supply_2.md) | Yes (W2 Referee) |
| W1 | `w1_progA_analytic_nt` | Analytic NT Researcher | `opencode/subq-savant-1.4-free` | `TIMEOUT` | 420.03 | `—` | Retried W1B |
| W1 | `w1_progA_algebraic_nt` | Algebraic NT Researcher | `opencode/tinsel-alpha-free` | `OK` | 185.20 | [`w1_progA_algebraic_nt.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1_progA_algebraic_nt.md) | Yes (W2 Referee) |
| W1 | `w1_progB_direct_even` | Direct-Seed (Even) | `opencode/subq-savant-1.4-free` | `TIMEOUT` | 420.04 | `—` | Retried W1B |
| W1 | `w1_progB_direct_odd` | Direct-Seed (Odd) | `opencode/tinsel-alpha-free` | `TIMEOUT` | 420.04 | [`w1_progB_direct_odd.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1_progB_direct_odd.md) | Retried W1B/W2 |
| W1 | `w1_progC_reciprocal_net` | Reciprocal-Network | `opencode/subq-savant-1.4-free` | `TIMEOUT` | 420.04 | `—` | Retried W1B |
| W1 | `w1_progD_structural` | Structural Theorem | `opencode/tinsel-alpha-free` | `OK` | 365.14 | [`w1_progD_structural.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1_progD_structural.md) | Yes (W2 Referee) |
| W1 | `w1_progE_indep_crt` | Independent A (CRT) | `opencode/subq-savant-1.4-free` | `TIMEOUT` | 420.04 | `—` | Retried W1B |
| W1 | `w1_progE_indep_group` | Independent B (Group) | `opencode/tinsel-alpha-free` | `TIMEOUT` | 420.03 | [`w1_progE_indep_group.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1_progE_indep_group.md) | Retried W1B |
| W1 | `w1_progE_indep_dyn` | Independent C (Dyn) | `opencode/subq-savant-1.4-free` | `TIMEOUT` | 420.03 | `—` | Retried W1B |
| W1B | `w1b_progA_prime_supply_1` | Prime-Supply Analyst 1 | `opencode/subq-savant-1.4-free` | `TIMEOUT` | 480.03 | `—` | Logged |
| W1B | `w1b_progA_analytic_nt` | Analytic NT Researcher | `opencode/tinsel-alpha-free` | `OK` | 329.21 | [`w1b_progA_analytic_nt.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1b_progA_analytic_nt.md) | Yes (Orchestrator) |
| W1B | `w1b_progB_direct_even` | Direct-Seed (Even) | `opencode/tinsel-alpha-free` | `OK` | 427.96 | [`w1b_progB_direct_even.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1b_progB_direct_even.md) | Yes (Orchestrator) |
| W1B | `w1b_progB_direct_odd` | Direct-Seed (Odd) | `opencode/subq-savant-1.4-free` | `TIMEOUT` | 480.03 | [`w1b_progB_direct_odd.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1b_progB_direct_odd.md) | Retried W2 |
| W1B | `w1b_progC_reciprocal_net` | Reciprocal-Network | `opencode/tinsel-alpha-free` | `OK` | 225.25 | [`w1b_progC_reciprocal_net.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1b_progC_reciprocal_net.md) | Yes (W2 Referee) |
| W1B | `w1b_progE_indep_crt` | Independent A (CRT) | `opencode/tinsel-alpha-free` | `OK` | 187.67 | [`w1b_progE_indep_crt.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1b_progE_indep_crt.md) | Yes (Orchestrator) |
| W1B | `w1b_progE_indep_group` | Independent B (Group) | `opencode/tinsel-alpha-free` | `OK` | 234.00 | [`w1b_progE_indep_group.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1b_progE_indep_group.md) | Yes (W2 Referee) |
| W1B | `w1b_progE_indep_dyn` | Independent C (Dyn) | `opencode/subq-savant-1.4-free` | `TIMEOUT` | 480.03 | `—` | Logged |
| W2 | `w2_referee_leads1_2` | Adversarial Referee (1–2) | `opencode/tinsel-alpha-free` | `OK` | 120.98 | [`w2_referee_leads1_2.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave2/w2_referee_leads1_2.md) | Yes (W3 Referee) |
| W2 | `w2_referee_leads3_4_5` | Adversarial Referee (3–5) | `opencode/tinsel-alpha-free` | `OK` | 194.71 | [`w2_referee_leads3_4_5.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave2/w2_referee_leads3_4_5.md) | Yes (W3 Referee) |
| W2 | `w2_deepen_odd_direct` | Direct-Seed (Odd Retry) | `opencode/tinsel-alpha-free` | `OK` | 236.52 | [`w2_deepen_odd_direct.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave2/w2_deepen_odd_direct.md) | Yes (Orchestrator) |
| W2 | `w2_deepen_compensation` | Product-Compensation | `opencode/tinsel-alpha-free` | `OK` | 240.90 | [`w2_deepen_compensation.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave2/w2_deepen_compensation.md) | Yes (Orchestrator) |
| W2 | `w2_literature_researcher` | Literature & Novelty | `opencode/tinsel-alpha-free` | `OK` | 121.45 | [`w2_literature_researcher.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave2/w2_literature_researcher.md) | Yes (Orchestrator) |
| W3 | `w3_lean_networks` | Lean Specialist (Networks) | `opencode/tinsel-alpha-free` | `OK` | 481.85 | [`w3_lean_networks.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave3/w3_lean_networks.md) | Yes (Build + W3 Ref) |
| W3 | `w3_lean_structural` | Lean Specialist (Struct) | `opencode/tinsel-alpha-free` | `OK` | 401.58 | [`w3_lean_structural.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave3/w3_lean_structural.md) | Yes (Build + W3 Ref) |
| W3 | `w3_final_referee` | Final Integrity Referee | `opencode/tinsel-alpha-free` | `OK` | 91.71 | [`w3_final_referee.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave3/w3_final_referee.md) | Yes (Orchestrator) |

Execution logs: [`wave1_exec_log.json`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/computational/wave1_exec_log.json), [`wave1b_exec_log.json`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/computational/wave1b_exec_log.json), [`wave2_exec_log.json`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/computational/wave2_exec_log.json), [`wave3_exec_log.json`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/computational/wave3_exec_log.json), [`wave3_referee_exec_log.json`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/computational/wave3_referee_exec_log.json).
