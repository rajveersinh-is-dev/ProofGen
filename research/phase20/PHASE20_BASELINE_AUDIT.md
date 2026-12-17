# Phase 20 — Baseline Audit

**Date:** 2026-12-08
**Branch:** `erdos-479-phase9`, **HEAD** `1b954d1` (Phases 10–20 uncommitted).
**Mandate:** (i) port `omegaFour_pos_eventually_of_abcPow10` to base 2;
(ii) formalize the paper-only rpow bridge `AbcConjecture ⇒ AbcPow10`;
(iii) attack reciprocal-totient divergence.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8316` jobs |
| Axiom audit | exit 0, `463` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits |

Pre-Phase-20 baseline was 8314 jobs / 451 declarations; Phase 20 added
12 audited theorems in one new module.

## 2. New Lean module `ProofGen/Erdos479/Phase20AbcBridge.lean`

**RPow bridge (mandate ii — DONE):**
- `AbcConjecture`: full rpow abc (∀ ε>0, ∃ C:ℝ uniform over coprime triples).
- `abcConjecture_imp_abcPow10`: specialize ε=1/10, `C₁=max C 1`, raise to the
  10th power in ℝ (`pow_le_pow_left₀`), `(R^(11/10))^10 = R^11` via
  `Real.rpow_mul_natCast`, take `C₀ = ⌈C₁^10⌉₊`.
- `omegaFour_pos_eventually_of_abcConjecture`: composition with Phase 19 —
  the **full** abc conjecture now implies eventual non-smoothness in Lean.

**Base-2 port (mandate i — IMPOSSIBLE via this route, formalized):**
- `ten_log_two_lt`: `10·log 2 < 66/5` (the base-2 margin δ₂ is negative).
- `not_exists_primorial_le_exp_of_lt_one`: PNT rules out every eventual
  `primorial p ≤ exp(c·p)` with `c < 1`.
- `no_primorial_constant_for_base_two`: no `c` with `(11/10)c < log 2` admits
  such a bound. The port would need exactly that; hence **no base-2 analogue
  of the Phase 19 theorem exists via primorial+abc** (base 4 is the minimal
  working base: `log 4 > (6/5)(11/10) > log 2`).

**Reciprocal reduction (mandate iii — reduction DONE, divergence OPEN):**
- `inv_le_invTotientFour` / `inv_le_invTotientTwo`: `1/p ≤ 1/φ(d_p)` for
  admissible `p` (`φ(d_p) ≤ d_p ≤ p`, via `orderOf_four_dvd_half` /
  `ZMod.orderOf_dvd_card_sub_one`).
- `sumInvPrime*_le_sumInvTotient*`, `tendsto_sumInvTotient*_of_tendsto_sumInvPrime*`.
- `tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour`: full chain
  abc + `Σ_{P_k}1/p = ∞` ⟹ `Main → ∞` (base 4).

## 3. Scope

Touched `Phase20AbcBridge.lean` (new), `Main.lean`, `ProofGen.lean`,
`AxiomAudit.lean`, `research/phase20/`, status indexes. `Statement.lean` untouched.
