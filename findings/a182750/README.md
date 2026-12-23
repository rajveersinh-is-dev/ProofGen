# OEIS A182750 — Jon E. Schoenfield's Conjecture (2024)

> `a(n) = the largest multiple of n with n digits and exactly n divisors; a(n) = 0 if no such number exists.`  
> **Conjecture:** `a(n) > 0 for all nonsquarefree n except for n = 4.` (Jon E. Schoenfield, Jun 01 2024, https://oeis.org/A182750)

## Formalization Status

- **Unconditional in Lean 4** (zero `sorry`, zero custom axioms, `[propext, Classical.choice, Quot.sound]` only):
  - `ProofGen.A182750.greedy_factorization` (**Lemma 1**, including the repaired `q > p_i` subcase for `C_i ≥ p_i`)
  - `ProofGen.A182750.B_props` (**Lemma 2**)
  - `ProofGen.A182750.log_B_lt_half_n` (**Lemma 3**)
  - `ProofGen.A182750.targetX_bounds` (**Lemma 4**)
  - `ProofGen.A182750.a_pos_of_prime_in_interval` (assembly lemma)
  - `ProofGen.A182750.a_pos_of_sq_dvd_two_or_three`: **`0 < a n` for every `n ≠ 4` with `4 ∣ n ∨ 9 ∣ n`** (via Mathlib's Bertrand's postulate)
- **Conditional on explicit `Prop` hypotheses** (zero `sorry`, zero custom axioms):
  - `ProofGen.A182750.a182750_of_nagura_dusart : NaguraHypothesis → DusartHypothesis → A182750Conjecture`
    - `NaguraHypothesis`: Nagura (1952), prime in `(x, 6x/5)` for `x ≥ 25`.
    - `DusartHypothesis`: Dusart (2018, Prop. 6.8), prime in `(x, x (1 + 1/(25 log² x))]` for `x ≥ 396738`.

## Files

- [`ProofGen/A182750/Statement.lean`](../../ProofGen/A182750/Statement.lean) — Exact definitions and prime-gap hypotheses.
- [`ProofGen/A182750/Construction.lean`](../../ProofGen/A182750/Construction.lean) — Lemmas 1–5, unconditional Bertrand theorem, and `a182750_of_nagura_dusart`.
- [`ProofGen/A182750/Main.lean`](../../ProofGen/A182750/Main.lean) — Module barrel.
- [`findings/a182750/proof.md`](./proof.md) — Self-contained proof and formalization notes.
- [`findings/a182750/check_greedy.py`](./check_greedy.py) — Sanity check script for `8 ≤ n ≤ 5000`.
- [`findings/a182750/audit.lean`](./audit.lean) — `#print axioms` audit script.

## Reproducing

```bash
lake build ProofGen.A182750.Main
lake env lean findings/a182750/audit.lean
python3 findings/a182750/check_greedy.py
```
