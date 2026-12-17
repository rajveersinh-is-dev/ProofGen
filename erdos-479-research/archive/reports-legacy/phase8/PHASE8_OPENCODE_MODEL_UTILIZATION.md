# Phase 8 — OpenCode Model Utilization & Execution Log

## 1. Configured Models & Runner Harness

Phase 8 enforced the two mandated OpenCode research models strictly via [run_opencode_phase8.py](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/run_opencode_phase8.py) (`opencode v2.4.3`, `opencode run --standalone --auto -m <model>`, `stdin=DEVNULL`, disjoint `out_path` validation, JSON execution logs):

1. **SubQ Savant**: `opencode/subq-savant-1.4-free`
2. **Tinsel Alpha**: `opencode/tinsel-alpha-free`

No substitute OpenCode models were used when usage limits were encountered. Separate internal Antigravity subagents and orchestrator runs are clearly distinguished in Section 3 below.

---

## 2. Exact OpenCode Execution Logs

### Wave 1 ([wave1_manifest.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/wave1_manifest.json) → [wave1_exec_log.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/wave1_exec_log.json))
Dispatched `2026-12-07T13:05:32Z` (`workers=4`, `timeout=420s`):

| Task ID | Model | Track | Duration (s) | Exit Code | Status | Exact Returned Error |
|---|---|---|---:|---:|---|---|
| `W1_SubQ_SeedSearch_SmallK` | `opencode/subq-savant-1.4-free` | Track A | 4.78 | 1 | `ERROR` | `Free usage limit reached. Connect a provider or subscribe to OpenCode Go to keep going, or switch models.` (`0` chars) |
| `W1_SubQ_Carmichael_DivisorSupply` | `opencode/subq-savant-1.4-free` | Tracks D & E | 4.90 | 1 | `ERROR` | `Free usage limit reached. Connect a provider or subscribe to OpenCode Go to keep going, or switch models.` (`0` chars) |
| `W1_Tinsel_SeedSearch_Adversarial` | `opencode/tinsel-alpha-free` | Track A | 4.71 | 1 | `ERROR` | `Free usage limit reached. Connect a provider or subscribe to OpenCode Go to keep going, or switch models.` (`0` chars) |
| `W1_Tinsel_Transfer_Reciprocal_TrackF` | `opencode/tinsel-alpha-free` | Tracks B, C, F | 4.86 | 1 | `ERROR` | `Free usage limit reached. Connect a provider or subscribe to OpenCode Go to keep going, or switch models.` (`0` chars) |

### Wave 2 Quota Retry ([wave2_manifest.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/wave2_manifest.json) → [wave2_exec_log.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/wave2_exec_log.json))
Dispatched `2026-12-07T13:13:59Z` (`workers=2`, `timeout=300s`):

| Task ID | Model | Track | Duration (s) | Exit Code | Status | Exact Returned Error |
|---|---|---|---:|---:|---|---|
| `W2_SubQ_QuotaRetry_SeedProof` | `opencode/subq-savant-1.4-free` | Quota Retry | 3.63 | 1 | `ERROR` | `Free usage limit reached. Connect a provider or subscribe to OpenCode Go to keep going, or switch models.` (`0` chars) |
| `W2_Tinsel_QuotaRetry_Adversarial` | `opencode/tinsel-alpha-free` | Quota Retry | 3.83 | 1 | `ERROR` | `Free usage limit reached. Connect a provider or subscribe to OpenCode Go to keep going, or switch models.` (`0` chars) |

- **Total OpenCode Runs**: **`0 / 6` completed** (`3 / 3` `opencode/subq-savant-1.4-free` and `3 / 3` `opencode/tinsel-alpha-free` failed with exit code `1`, `Free usage limit reached`).
- **Compliance**: Per Section 9.4 rules, exact model IDs, exit codes, and error strings were logged verbatim, no failed outputs were fabricated, and no substitute OpenCode models were invoked.

---

## 3. Separate Antigravity Subagents & Orchestrator Workstreams

Because both mandated OpenCode free models remained quota-exhausted, parallel mathematical research and independent 4-role refereeing were executed via Antigravity subagents and the orchestrator (kept strictly distinct from OpenCode metrics):

| Agent / Conversation ID | Role | Outcome | Key Contributions |
|---|---|---|---|
| `f6737879-a527-4231-8dfa-1e2b32209f16` (`research`) | Track A Seed Constructor | Completed | Pre-seed cofactor unboundedness, $X(np)$ LCM law, dead-end counterexamples, $\mathsf{H}_{\mathrm{rec},2}$ reduction |
| `77b2f022-e09d-483e-8f63-12a3dfa7aafa` (`research`) | Track B Transfer Auditor | Completed | Full 20-theorem transfer audit, new `odd_order_power_transfer_infinite`, exact saturation & obstructions |
| `9c5cdad4-5c27-4c13-b19f-3d3538540237` (`research`) | Tracks C & D Researcher | Completed | Legendre/reciprocal-order refinement, multi-prime cycle counterexamples, Carmichael equivalence |
| `4b24a0c0-43ef-47e7-9559-779c47efcb92` (`research`) | Track F Obstruction Attacker | Errored (`HTTP 429`) | Individual quota reached before completion; Track F completed directly by orchestrator |
| Referee Subagents (Cycle 5) | Referees 1–4 | Executed post-formalization | Independent quantifier, number-theory, construction, and formalization audits (logged in `PHASE8_REFEREE_REVIEWS.md`) |
