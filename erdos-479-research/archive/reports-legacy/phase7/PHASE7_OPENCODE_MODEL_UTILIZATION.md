# Phase 7 — OpenCode Model Utilization & Execution Log

## 1. Configured Models & Runner Harness

Phase 7 configured both mandated OpenCode models strictly via [run_opencode_phase7.py](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase7/computational/run_opencode_phase7.py) (`opencode v2.4.3`, flags `run --standalone --auto -m <model>`, `stdin=DEVNULL`, disjoint `out_path` validation, JSON execution logging):
- **SubQ Savant**: `opencode/subq-savant-1.4-free`
- **Tinsel Alpha**: `opencode/tinsel-alpha-free`

No alternative or fallback models were substituted when free usage limits were encountered.

---

## 2. Exact Execution Summary

### Wave 1 ([wave1_manifest.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase7/computational/wave1_manifest.json) → [wave1_exec_log.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase7/computational/wave1_exec_log.json))
All 10 parallel jobs (5 `opencode/subq-savant-1.4-free`, 5 `opencode/tinsel-alpha-free`, `workers=5`, `timeout=420s`) were dispatched at `2026-12-07T12:42:47Z`–`12:42:53Z`:

| Task ID | Model | Track | Duration (s) | Exit Code | Status | Error / Output |
|---|---|---|---:|---:|---|---|
| `W1_SubQ_TrackA_UnboundedLift` | `opencode/subq-savant-1.4-free` | Track A | 5.95 | 1 | `ERROR` | `Free usage limit reached` (`0` chars) |
| `W1_Tinsel_TrackA_UnboundedLift` | `opencode/tinsel-alpha-free` | Track A | 6.31 | 1 | `ERROR` | `Free usage limit reached` (`0` chars) |
| `W1_SubQ_TrackB_PrimePowerGap` | `opencode/subq-savant-1.4-free` | Track B | 6.20 | 1 | `ERROR` | `Free usage limit reached` (`0` chars) |
| `W1_Tinsel_TrackB_GapClassification` | `opencode/tinsel-alpha-free` | Track B | 6.02 | 1 | `ERROR` | `Free usage limit reached` (`0` chars) |
| `W1_SubQ_TrackC_MonomialChains` | `opencode/subq-savant-1.4-free` | Track C | 6.27 | 1 | `ERROR` | `Free usage limit reached` (`0` chars) |
| `W1_Tinsel_TrackC_MonomialChains` | `opencode/tinsel-alpha-free` | Track C | 6.02 | 1 | `ERROR` | `Free usage limit reached` (`0` chars) |
| `W1_SubQ_TrackD_AlignmentConstruct` | `opencode/subq-savant-1.4-free` | Track D | 5.90 | 1 | `ERROR` | `Free usage limit reached` (`0` chars) |
| `W1_Tinsel_TrackD_AlignmentEliminate` | `opencode/tinsel-alpha-free` | Track D | 5.89 | 1 | `ERROR` | `Free usage limit reached` (`0` chars) |
| `W1_SubQ_TrackE_pAdicCyclotomic` | `opencode/subq-savant-1.4-free` | Track E | 5.72 | 1 | `ERROR` | `Free usage limit reached` (`0` chars) |
| `W1_Tinsel_TrackE_DynamicsAndComb` | `opencode/tinsel-alpha-free` | Track E | 5.81 | 1 | `ERROR` | `Free usage limit reached` (`0` chars) |

### Wave 2 Quota Retry ([wave2_probe_manifest.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase7/computational/wave2_probe_manifest.json) → [wave2_exec_log.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/erdos-479-research/research/phase7/computational/wave2_exec_log.json))
A targeted 2-job retry was executed after Cycle 1 computational analysis:

| Task ID | Model | Track | Duration (s) | Exit Code | Status | Error / Output |
|---|---|---|---:|---:|---|---|
| `W2_SubQ_QuotaRetry_TrackB` | `opencode/subq-savant-1.4-free` | Track B | 3.77 | 1 | `ERROR` | `Free usage limit reached` (`0` chars) |
| `W2_Tinsel_QuotaRetry_Referee` | `opencode/tinsel-alpha-free` | Referee | 3.70 | 1 | `ERROR` | `Free usage limit reached` (`0` chars) |

- **Total OpenCode Runs**: **0 / 12 completed** (`6 / 6` SubQ Savant `Free usage limit reached`; `6 / 6` Tinsel Alpha `Free usage limit reached`).
- **Continuity Procedure Followed**: Per Section 8.3 rules, all failures were logged verbatim, no alternative OpenCode models were substituted, unfinished manifests were preserved, and mathematical research, computational probing, 4-role adversarial refereeing (via independent Antigravity `research` subagents), and Lean 4 formalization were completed by the orchestrator.
