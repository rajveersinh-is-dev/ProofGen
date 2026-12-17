---
name: computational-exploration
description: Use for Python censuses, ECM/factoring experiments, witness hunts, and any computation supporting or refuting a mathematical route in ProofGen. Evidence is labelled evidence, never proof.
---

# Computational Exploration

Computations guide routes and produce witnesses; they never prove
theorems. Label everything honestly.

## Rules

1. **State bounds explicitly.** NMAX, bit-length caps, B1 bounds,
   ranges covered, algorithms used. "No witness found" is only
   meaningful WITH its bound ([PROVED within bound] vs [OPEN]).
2. **Save the script.** Every reported number must be reproducible:
   script + command + exit code under
   `research/phaseNN/computational/`. Validate new machinery
   (e.g. Montgomery ladder vs affine) on known cases first.
3. **Keep outputs small.** Summaries only; JSON >1MB is regenerable
   and excluded from commits by design. Never commit huge dumps.
4. **Honest labels.** VERIFIED FACT / HEURISTIC / REFUTED. A found
   witness (single-step continuation, divisor, hit) is DATA.
   Refuted mechanisms (iteration, combined adjoins) are valuable
   negative results — document them as refutations, never spin
   them as progress toward proof.
5. **Direct-decide ceiling awareness.** Kernel `decide` on
   `n ∣ 2^n − k` passes at 16,297,953 and fails at 17,009,517;
   `Nat.pow` numeral size (~2²¹ bytes) is the wall. Census beyond
   that needs native computation + Lean-side `adjoin_coprime_of_dvd`
   style proofs, not bigger `decide`.
6. **Report** to lead: question, bounds, headline counts, files,
   exact command/exit, and precisely what it does/does not show.
