---
name: lean-pitfalls
description: Use when debugging Lean 4/Mathlib proofs in ProofGen, especially Erdos479/Kummer work. Accumulated traps from Phases 55-68 that repeatedly cost hours.
---

# Lean Pitfalls (ProofGen, Phases 55–68)

## Arithmetic / junk values

- `ℕ` subtraction truncates: `4^p - k` in ℕ is junk when `k > 4^p`;
  use `((4:ℤ)^p − k).natAbs`.
- `orderOf 0 = 0`; `Ideal.absNorm` is a `MonoidZeroHom` (0 at ⊥).
- Kernel `Nat.pow` numeral cap (~2²¹ bytes) bounds direct `decide`:
  passes at 16,297,953, fails at 17,009,517 for `n ∣ 2^n − k`.
  Huge `exponentiation.threshold` (10²⁹) panics kernel `Nat.pow`.
- `norm_num` primality fails at 27196313; primality by `decide`
  can OOM (`minFac` explosion). Prefer `adjoin_coprime_of_dvd`
  (needs no primality). `Nat.pos_iff.mp` does not exist — use
  `Nat.pos_of_ne_zero` / `Finsupp.mem_support_iff` with `.ne'`.

## Instances / elaboration

- `Fintype (primesOver)` is NOT synthesized: `fintypePrimesOverSpanInt`.
- `open Classical` at file top is load-bearing (filter decidability).
- `haveI` algebra instances are opaque to simp/defeq — use `letI`
  when unfolding is needed. `set` tactic renames dependent hyps —
  use `let` for field abbreviations.
- `subset_adjoin` base argument must be the true base field (`ℚ`),
  not the intermediate field, or elaboration diverges (whnf loop).
- `IsCyclotomicExtension.Rat.finrank (k K)` takes explicit args;
  needs `[NeZero k]`. `IsPrimitiveRoot.pow` signature:
  `(hn : 0 < n) (h) (hprod : n = a*b)`.
- `Ideal.Quotient.field` as a local instance is needed for
  `NormalizationMonoid (R⧸I)[X]`; `ZMod.castHom (ringChar.eq …)`.

## Lemma-name traps (verified)

- `Polynomial.finsetSum_coeff` (not `coeff_sum`/`Finsupp.finsetSum_apply`).
- `Module.Basis.repr_self`. `Finsupp.single_eq_of_ne` takes
  evaluated-index ≠ single-index (use `Ne.symm` where needed).
- `Nat.lcm_dvd` is a function of two dvd proofs, not an iff.
  `Nat.factorization_lcm` signature `(hm hn)`;
  `Nat.squarefree_iff_factorization_le_one (hn : n ≠ 0)`;
  `Nat.factorization_div` takes only the dvd proof;
  `Nat.support_factorization` bridges support ↔ `primeFactors`.
- `Finset.gcd` over ℕ → ℤ needs cast care: `((s.gcd e : ℕ) : ℤ)`;
  `Function.update_of_ne` (with explicit `i ≠ a` proof);
  `show` conversions to `Nat.gcd` form before `Nat.gcd_eq_gcd_ab`.
- `mul_inv_cancel₀`/`div_mul_cancel₀` argument order matters.
- `if_pos`/`if_neg` deprecated → `ite_eq_left`/`ite_eq_right`
  (warnings only). New code: use the modern names.

## Style traps

- Docstrings: never insert `set_option … in` between docstring and
  declaration — put `set_option` BEFORE the docstring.
- Inline `hadjtop`-style generation proofs in the SAME generic
  context where the algebra instance was built with `letI`
  (Phase 65 pattern); abstracting them into standalone lemmas with
  instance arguments breaks defeq (`show` failures, timeouts).
- Prefer one `lake env lean <file>` loop; batch fixes; check the
  highest-heartbeat setting before blaming Mathlib lemmas.
