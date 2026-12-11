module

public import ProofGen.Erdos479.Phase128SplitChar
public import ProofGen.Erdos479.Phase42LargeTail
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Erdős Problem 479: Phase 129 — Small-Order Tail Counting

Gate G129 (roadmap): prove `#{p ≤ X : ord_p(a) = d} ≪ φ(d)` via
`p ∣ Φ_d(a)`, and the resulting tail estimate for levels
`ℓ ≳ √X · log X`.

## Inventory of pre-existing tail results (found before proving)

- Phase 40 §4.4 (`research/phase40/PHASE40_SECTOR_THEORY.md:312-326`,
  informal): if `ℓ > √X log X` and `p` is bad at level `ℓ`, then
  `ord_p(a) < √X / log X`, primes of exact order `d` divide `Φ_d(a)`,
  `|Φ_d(a)| ≤ (|a|+1)^{φ(d)}`, so their number is
  `≤ ω(|Φ_d(a)|) ≤ φ(d) log(|a|+1)/log 2`; summing `d ≤ Z` gives
  `≪ Z² ≪ X/(log X)² = o(π(X))`.  §4.5 (`:354-374`): the intermediate
  range is the open gap (recorded OPEN there).
- Phase 41 (`ProofGen/Erdos479/Phase41UB.lean`): elementary bad sets
  `bad4SetFour`/`badkSetFour`/`badFour` (`:333-344`), the union-form
  large bad set `largeBadSetFour` (`:347-351`), and the named
  hypothesis `LargeTailHypFour` (`:603-605`): the *cardinality of the
  union over large levels* is `≤ ε·π(X)` eventually.
- Phase 42 (`ProofGen/Erdos479/Phase42LargeTail.lean`): the union-form
  tail is **already discharged unconditionally** for `k ∉ {1,-1}`
  (`LargeTailHypFour_of_ne`, `:238-386`), via the cruder divisor bound
  `p ∣ a^d − 1` and `card_smallOrder_le` (`:106-169`):
  `#{p ≤ X : 1 ≤ ord_p(a) ≤ Y} ≤ (log₂(|a|+1)+1)·(Y+1)²`, whose
  per-exact-order content is `ω(a^d−1) ≤ d·(log₂(|a|+1)+1)`.
- Phase 80 (`ProofGen/Erdos479/Phase80AvgUB.lean:56-60`):
  `UBAveragedHypFour` sums `badFour k X ℓ` only over
  `y₀ < ℓ ≤ √X·log X`.  Levels `ℓ > √X·log X` do not occur in that sum
  at all; in the Phase 41/42 architecture they enter through the
  union set `largeBadSetFour`, already discharged.  The remaining open
  range inside `UBAveragedHypFour` is therefore exactly the
  intermediate range `y₀ < ℓ ≤ √X·log X` (Phase 40 §4.5).

## What this file proves (new)

(A) **Cyclotomic exact-order bound** (sharpening Phase 42's `d` to
`φ(d)`): for `2 ≤ a` (in particular `a = 4`), `d ≥ 1`,
`orderOf (a : ZMod p) = d ⟹ p ∣ Φ_d(a)` in `ℤ`
(`prime_dvd_natAbs_cyclotomic_eval_of_orderOf_eq`; no `p ∤ d`
hypothesis is needed for this direction: a primitive `d`-th root of
unity is a root of `cyclotomic d (ZMod p)` in any domain,
`IsPrimitiveRoot.isRoot_cyclotomic`), the magnitude bound
`|Φ_d(a)| ≤ (|a|+1)^{φ(d)}`
(`natAbs_cyclotomic_eval_le_of_two_le`, from Mathlib's real bound
`Polynomial.cyclotomic_eval_le_add_one_pow_totient`), whence
`#{p : ord_p(a) = d} ≤ φ(d)·(log₂(|a|+1)+1)`
(`card_filter_orderOf_eq_le_cyclotomic`), and for `a = 4`:
`≤ 3·φ(d)` (`card_filter_orderOf_eq_four_le`).
The restriction `2 ≤ a` is where the φ-exponent magnitude bound is
proved here; for negative `a` (e.g. negative `k` on the `Mk` side)
the tail applications below use Phase 42's `a^d − 1` bound instead,
which needs only `a ≠ ±1`.

(B) **Summed small-order form**:
`#{p ≤ X : 1 ≤ ord_p(a) ≤ Y} ≤ (log₂(|a|+1)+1)·∑_{d≤Y} φ(d)`
(`card_smallOrderSetFour_le_cyclotomic`), the per-level bound for
`M4` split primes via Phase 128
(`card_splitPrimesLe_M4_le`: exception finset `E4'` plus the
small-order set at `Y = X/(2ℓ)`; in particular levels with
`2ℓ > X` contribute only the `≤ 2` exceptions), and the
**ℓ-summed tail**: for prime levels `ℓ > √X·log X`, each prime `p`
can be (nonexceptionally) split at most once across levels
(multiplicity via `s_p = (p−1)/ord_p(a)`: split at `ℓ` forces
`2ℓ ∣ s_p`, and two distinct such `ℓ` would force `ℓ₁ℓ₂ ∣ s_p ≤ X`,
contradicting `ℓ₁ℓ₂ > X (log X)² ≥ X`), so
`∑_{ℓ > √X log X} #(split primes at ℓ, outside E') ≤ #{p ≤ X : ord_p(4) ≤ ⌊√X/(2 log X)⌋₊}`,
which is `o(π(X))` (finite form
`sum_splitPrimesLe_M4_sdiff_le`, `ε`-form
`tailSum_splitPrimesLe_M4_le_eps`, and the `badFour` form
`tailSum_badFour_le_eps`).

## ℓ-range honestly discharged (G129 verdict)

- **Discharged:** levels `ℓ > √X · log X` (summed form, `o(π(X))`),
  and the union form for all such levels (already Phase 42).
  Per-level finite bound at every `ℓ` (useful only for
  `ℓ ≳ √(X log X)`; see docstring of `card_splitPrimesLe_M4_le`).
- **Not discharged (remains inside the named hypothesis
  `UBAveragedHypFour`):** the intermediate range
  `y₀ < ℓ ≤ √X · log X`.  There the small-order bound has
  `Y = X/(2ℓ) ≥ √X/(2 log X)`, so `Y² ≳ X/(log X)²` per level and
  summation over `≍ √X log X` levels cannot give `o(π(X))`; this
  matches Phase 40 §4.5 / the Phase 126 scout.  No infinitude is
  claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical Polynomial
open scoped NumberField Topology

/-- **(A1) Cyclotomic divisor lemma.** If `p` is prime, `d ≥ 1` and
`a` has multiplicative order exactly `d` modulo `p`, then
`p ∣ Φ_d(a)` in `ℤ` (as naturals dividing `|Φ_d(a)|`).
No `p ∤ d` hypothesis is needed: `(a : ZMod p)` is a primitive
`d`-th root of unity, hence a root of `cyclotomic d (ZMod p)`
(`IsPrimitiveRoot.isRoot_cyclotomic`), and `cyclotomic d` over
`ZMod p` is the image of `cyclotomic d ℤ`
(`Polynomial.cyclotomic.eval_apply`). -/
theorem prime_dvd_natAbs_cyclotomic_eval_of_orderOf_eq {a : ℤ} {p d : ℕ}
    (hp : p.Prime) (hd : 0 < d) (hord : orderOf (a : ZMod p) = d) :
    p ∣ ((Polynomial.cyclotomic d ℤ).eval a).natAbs := by
  have : Fact p.Prime := ⟨hp⟩
  have hprim : IsPrimitiveRoot (a : ZMod p) d :=
    IsPrimitiveRoot.iff_orderOf.mpr hord
  have hroot : (Polynomial.cyclotomic d (ZMod p)).eval (a : ZMod p) = 0 :=
    hprim.isRoot_cyclotomic hd
  have h0 : (((Polynomial.cyclotomic d ℤ).eval a : ℤ) : ZMod p) = 0 :=
    (Polynomial.cyclotomic.eval_apply a d (Int.castRingHom (ZMod p))).symm.trans hroot
  have hdvdZ : ((p : ℕ) : ℤ) ∣ (Polynomial.cyclotomic d ℤ).eval a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  have h1 : ((p : ℕ) : ℤ) ∣ (((Polynomial.cyclotomic d ℤ).eval a).natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    exact (dvd_abs _ _).mpr hdvdZ
  exact Int.natCast_dvd_natCast.mp h1

/-- **(A2) Magnitude bound.** For `2 ≤ a` and any `d`,
`|Φ_d(a)| ≤ (|a|+1)^{φ(d)}` in `ℕ`.
From Mathlib's real bound `Polynomial.cyclotomic_eval_le_add_one_pow_totient`
(`(cyclotomic n ℝ).eval q ≤ (q+1)^{φ(n)}` for `1 < q`) and
nonnegativity of `Φ_d` on inputs `≥ 1`
(`Polynomial.cyclotomic_nonneg`). -/
theorem natAbs_cyclotomic_eval_le_of_two_le {a : ℤ} (ha : 2 ≤ a) (d : ℕ) :
    ((Polynomial.cyclotomic d ℤ).eval a).natAbs ≤ (a.natAbs + 1) ^ Nat.totient d := by
  have haR : (1 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 1 < a)
  have hna : ((a.natAbs : ℕ) : ℝ) = (a : ℝ) := by
    rw [Nat.cast_natAbs, abs_of_nonneg (by exact_mod_cast (by omega : 0 ≤ a))]
  have hnn : 0 ≤ (Polynomial.cyclotomic d ℝ).eval (a : ℝ) :=
    Polynomial.cyclotomic_nonneg d haR.le
  have hleR : (Polynomial.cyclotomic d ℝ).eval (a : ℝ) ≤
      ((a : ℝ) + 1) ^ Nat.totient d :=
    Polynomial.cyclotomic_eval_le_add_one_pow_totient haR d
  have hcast : (((Polynomial.cyclotomic d ℤ).eval a : ℤ) : ℝ) =
      (Polynomial.cyclotomic d ℝ).eval (a : ℝ) := by
    have h := Polynomial.cyclotomic.eval_apply a d (algebraMap ℤ ℝ)
    simpa using h.symm
  have hnatAbsR : (((Polynomial.cyclotomic d ℤ).eval a).natAbs : ℝ) =
      (Polynomial.cyclotomic d ℝ).eval (a : ℝ) := by
    calc (((Polynomial.cyclotomic d ℤ).eval a).natAbs : ℝ)
        = |(((Polynomial.cyclotomic d ℤ).eval a : ℤ) : ℝ)| := by
          rw [Nat.cast_natAbs, Int.cast_abs]
      _ = (Polynomial.cyclotomic d ℝ).eval (a : ℝ) := by
          rw [hcast]; exact abs_of_nonneg hnn
  have hleN : (((Polynomial.cyclotomic d ℤ).eval a).natAbs : ℝ) ≤
      (((a.natAbs + 1) ^ Nat.totient d : ℕ) : ℝ) := by
    rw [hnatAbsR, Nat.cast_pow, Nat.cast_add, Nat.cast_one, hna]
    exact hleR
  exact_mod_cast hleN

/-- **(A2′) Nonvanishing.** For `2 ≤ a` and `d ≥ 1`, `Φ_d(a) ≠ 0`.
For `d ≥ 2` this is Mathlib's
`Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval`; for
`d = 1`, `Φ_1(a) = a − 1 ≠ 0`.  (Nonvanishing is essential: without
it every prime divides `Φ_d(a) = 0` and the counting bound is
false, e.g. `a = 1`, `d = 1`.) -/
theorem cyclotomic_eval_ne_zero_of_two_le {a : ℤ} (ha : 2 ≤ a) {d : ℕ}
    (hd : 0 < d) : (Polynomial.cyclotomic d ℤ).eval a ≠ 0 := by
  have hna2 : 2 ≤ a.natAbs := by
    have hcast : ((a.natAbs : ℕ) : ℤ) = a := by
      rw [Int.natCast_natAbs, abs_of_nonneg (by omega : (0 : ℤ) ≤ a)]
    have h2 : (2 : ℤ) ≤ ((a.natAbs : ℕ) : ℤ) := by rw [hcast]; exact ha
    exact_mod_cast h2
  rcases d with _ | _ | d
  · omega
  · show (Polynomial.cyclotomic 1 ℤ).eval a ≠ 0
    rw [Polynomial.cyclotomic_one]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    exact sub_ne_zero.mpr (by omega : a ≠ 1)
  · have hlt := Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval
      (n := d + 2) (q := a.natAbs) (by omega) (by omega)
    have hcast : ((a.natAbs : ℕ) : ℤ) = a := by
      rw [Int.natCast_natAbs, abs_of_nonneg (by omega : (0 : ℤ) ≤ a)]
    rw [hcast] at hlt
    intro hzero
    have hpos : 0 < ((Polynomial.cyclotomic (d + 2) ℤ).eval a).natAbs :=
      lt_of_le_of_lt (Nat.zero_le _) hlt
    rw [hzero] at hpos
    simp only [Int.natAbs_zero] at hpos
    exact Nat.lt_irrefl 0 hpos

/-- **(A3) Prime-divisor (ω) bound for `Φ_d(a)`.** For `2 ≤ a`,
`d ≥ 1`: `ω(|Φ_d(a)|) ≤ φ(d)·(log₂(|a|+1)+1)`.  Distinct prime
divisors are `≥ 2`, so `2^{ω} ≤ |Φ_d(a)| ≤ (|a|+1)^{φ(d)}`
(Phase 42 `card_primeFactors_le_log2`, `log2_pow_le`). -/
theorem card_primeFactors_natAbs_cyclotomic_eval_le {a : ℤ} (ha : 2 ≤ a)
    {d : ℕ} (hd : 0 < d) :
    ((Polynomial.cyclotomic d ℤ).eval a).natAbs.primeFactors.card ≤
      Nat.totient d * (Nat.log 2 (a.natAbs + 1) + 1) := by
  refine le_trans (card_primeFactors_le_log2
    (Int.natAbs_pos.mpr (cyclotomic_eval_ne_zero_of_two_le ha hd))) ?_
  refine le_trans (Nat.log_mono_right (natAbs_cyclotomic_eval_le_of_two_le ha d)) ?_
  exact log2_pow_le _ _

/-- **(A4) Exact-order count.** For `2 ≤ a`, `d ≥ 1`, uniformly in
`X`: at most `φ(d)·(log₂(|a|+1)+1)` primes `p ≤ X` have
`ord_p(a) = d`, since each such prime divides `Φ_d(a)` (A1) and
there are only `ω(|Φ_d(a)|)` of those (A3).  This sharpens Phase
42's per-order bound `d·(log₂(|a|+1)+1)` (via `a^d − 1`) to
exponent `φ(d)`. -/
theorem card_filter_orderOf_eq_le_cyclotomic {a : ℤ} (ha : 2 ≤ a) (X d : ℕ)
    (hd : 0 < d) :
    ((Finset.Icc 2 X).filter
      (fun p => p.Prime ∧ orderOf (a : ZMod p) = d)).card ≤
      Nat.totient d * (Nat.log 2 (a.natAbs + 1) + 1) := by
  classical
  have hsub : (Finset.Icc 2 X).filter
        (fun p => p.Prime ∧ orderOf (a : ZMod p) = d) ⊆
      ((Polynomial.cyclotomic d ℤ).eval a).natAbs.primeFactors := by
    intro p hp
    obtain ⟨-, hprime, hord⟩ := Finset.mem_filter.mp hp
    rw [Nat.mem_primeFactors]
    exact ⟨hprime, prime_dvd_natAbs_cyclotomic_eval_of_orderOf_eq hprime hd hord,
      Int.natAbs_ne_zero.mpr (cyclotomic_eval_ne_zero_of_two_le ha hd)⟩
  exact le_trans (Finset.card_le_card hsub)
    (card_primeFactors_natAbs_cyclotomic_eval_le ha hd)

/-- **(A4′) Exact-order count for `a = 4`.** At most `3·φ(d)`
primes have `ord_p(4) = d` (any `X`), since
`log₂(|4|+1) + 1 = log₂ 5 + 1 = 3`. -/
theorem card_filter_orderOf_eq_four_le (X d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 2 X).filter
      (fun p => p.Prime ∧ orderOf ((4 : ℤ) : ZMod p) = d)).card ≤
      3 * Nat.totient d := by
  have h := card_filter_orderOf_eq_le_cyclotomic (a := (4 : ℤ)) (by norm_num) X d hd
  have hlog : Nat.log 2 ((4 : ℤ).natAbs + 1) + 1 = 3 := by
    have h4 : (4 : ℤ).natAbs = 4 := by decide
    rw [h4]
    decide
  rw [hlog] at h
  calc ((Finset.Icc 2 X).filter
        (fun p => p.Prime ∧ orderOf ((4 : ℤ) : ZMod p) = d)).card
      ≤ Nat.totient d * 3 := h
    _ = 3 * Nat.totient d := Nat.mul_comm _ _

/-- **(B1) Summed small-order bound (cyclotomic form).** For
`2 ≤ a`: `#{p ≤ X : 1 ≤ ord_p(a) ≤ Y} ≤ (log₂(|a|+1)+1)·∑_{d=1}^{Y} φ(d)`,
since primes of exact order `d` lie in the prime divisors of
`Φ_d(a)` (A1) and there are `≤ φ(d)·(log₂(|a|+1)+1)` of those (A3).
This is the `φ`-sharpening of Phase 42 `card_smallOrder_le`. -/
theorem card_smallOrderSetFour_le_cyclotomic {a : ℤ} (ha : 2 ≤ a) (X Y : ℕ) :
    (smallOrderSetFour a X Y).card ≤
      (Nat.log 2 (a.natAbs + 1) + 1) * ∑ d ∈ Finset.Icc 1 Y, Nat.totient d := by
  classical
  have hsub : smallOrderSetFour a X Y ⊆
      (Finset.Icc 1 Y).biUnion
        (fun d => ((Polynomial.cyclotomic d ℤ).eval a).natAbs.primeFactors) := by
    intro p hp
    obtain ⟨-, hprime, hord1, hordY⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_biUnion.mpr ⟨orderOf (a : ZMod p), ?_, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨hord1, hordY⟩
    · rw [Nat.mem_primeFactors]
      exact ⟨hprime,
        prime_dvd_natAbs_cyclotomic_eval_of_orderOf_eq hprime hord1 rfl,
        Int.natAbs_ne_zero.mpr (cyclotomic_eval_ne_zero_of_two_le ha hord1)⟩
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans Finset.card_biUnion_le ?_
  have hterm : ∀ d ∈ Finset.Icc 1 Y,
      ((Polynomial.cyclotomic d ℤ).eval a).natAbs.primeFactors.card ≤
        Nat.totient d * (Nat.log 2 (a.natAbs + 1) + 1) :=
    fun d hd => card_primeFactors_natAbs_cyclotomic_eval_le ha (Finset.mem_Icc.mp hd).1
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_mul]
  exact le_of_eq (mul_comm _ _)

/-- **(B1′) Crude closed form of (B1).** The summed bound is at most
`(log₂(|a|+1)+1)·(Y+1)²`, since `φ(d) ≤ d ≤ Y` on `1 ≤ d ≤ Y`. -/
theorem card_smallOrderSetFour_le_cyclotomic_sq {a : ℤ} (ha : 2 ≤ a) (X Y : ℕ) :
    (smallOrderSetFour a X Y).card ≤
      (Nat.log 2 (a.natAbs + 1) + 1) * (Y + 1) ^ 2 := by
  refine le_trans (card_smallOrderSetFour_le_cyclotomic ha X Y) ?_
  refine Nat.mul_le_mul_left _ ?_
  refine le_trans (Finset.sum_le_card_nsmul (Finset.Icc 1 Y) Nat.totient Y
    (fun d hd => le_trans (Nat.totient_le d) (Finset.mem_Icc.mp hd).2)) ?_
  have hcard : (Finset.Icc 1 Y).card = Y := by simp [Nat.card_Icc]
  rw [hcard, smul_eq_mul, pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

/-- **(B1″) Summed bound for `a = 4`.** Small-order primes for base
`4` are at most `3·(Y+1)²`. -/
theorem card_smallOrderSetFour_four_le (X Y : ℕ) :
    (smallOrderSetFour (4 : ℤ) X Y).card ≤ 3 * (Y + 1) ^ 2 := by
  have h := card_smallOrderSetFour_le_cyclotomic_sq (a := (4 : ℤ)) (by norm_num) X Y
  have hlog : Nat.log 2 ((4 : ℤ).natAbs + 1) + 1 = 3 := by
    have h4 : (4 : ℤ).natAbs = 4 := by decide
    rw [h4]
    decide
  rwa [hlog] at h

/-- The Phase 97 exception finset `E4' ℓ k` has at most two elements
(it is contained in `{2, ℓ}`). -/
theorem card_E4prime_le_two {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    (E4' ℓ k).card ≤ 2 := by
  refine le_trans (Finset.card_le_card (E4'_subset hℓ hk)) ?_
  have h := Finset.card_insert_le (2 : ℕ) ({ℓ} : Finset ℕ)
  simp only [Finset.card_singleton] at h
  exact h

/-- **Nonexceptional `M4` split primes have small order.** If `p`
splits completely in `M4 ℓ k` (Phase 128) and `p ∉ E4' ℓ k`, then
by the Phase 128 `orderOf` form `ord_p(4) ∣ (p−1)/(2ℓ) ≤ X/(2ℓ)`,
so `p` lies in the small-order set at level `Y = X/(2ℓ)`. -/
theorem splitPrimesLe_M4_sdiff_subset_smallOrder {ℓ : ℕ} (hℓ : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    splitPrimesLe (M4 ℓ k) X \ E4' ℓ k ⊆
      smallOrderSetFour (4 : ℤ) X (X / (2 * ℓ)) := by
  classical
  intro p hp
  obtain ⟨hp_split, hp_notE⟩ := Finset.mem_sdiff.mp hp
  have hp_split' : p ∈ (Finset.Ioc 0 X).filter
      (fun p => p.Prime ∧ splitCompletely (M4 ℓ k) p) := hp_split
  obtain ⟨hmemIoc, hp_prime, hp_splitC⟩ := Finset.mem_filter.mp hp_split'
  have hpX : p ≤ X := (Finset.mem_Ioc.mp hmemIoc).2
  obtain ⟨h2ℓdvd, hordvd⟩ :=
    (splitCompletely_M4_iff_orderOf hℓ hk hp_prime hp_notE).mp hp_splitC
  have hordvd' : orderOf ((4 : ℤ) : ZMod p) ∣ (p - 1) / (2 * ℓ) := by
    simpa using hordvd
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hp_notE (two_mem_E4prime hℓ k)
  have hp3 : 3 ≤ p := by have h2 := hp_prime.two_le; omega
  have hquot_pos : 1 ≤ (p - 1) / (2 * ℓ) :=
    Nat.div_pos (Nat.le_of_dvd (by omega) h2ℓdvd) (mul_pos (by norm_num) hℓ.pos)
  have hord1 : 1 ≤ orderOf ((4 : ℤ) : ZMod p) :=
    Nat.pos_of_dvd_of_pos hordvd' hquot_pos
  have hord_le : orderOf ((4 : ℤ) : ZMod p) ≤ X / (2 * ℓ) :=
    le_trans (Nat.le_of_dvd hquot_pos hordvd')
      (Nat.div_le_div_right (by omega : p - 1 ≤ X))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp3, hpX⟩, hp_prime, hord1, hord_le⟩

/-- **(B2) Per-level bound for `M4` split primes.** At every prime
level `ℓ`,
`#(splitPrimesLe (M4 ℓ k) X) ≤ |E4' ℓ k| + #{p ≤ X : ord_p(4) ≤ X/(2ℓ)}`.
The bound is numerically useful (`o(π(X))` per level) only when
`X/(2ℓ)` is small, i.e. `ℓ ≳ √(X log X)`; at intermediate levels it
does not beat `π(X)`, and summing it over levels does not give the
tail (see the multiplicity argument below, which works only for
`ℓ > √X·log X`). -/
theorem card_splitPrimesLe_M4_le {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    (X : ℕ) :
    (splitPrimesLe (M4 ℓ k) X).card ≤
      (E4' ℓ k).card + (smallOrderSetFour (4 : ℤ) X (X / (2 * ℓ))).card := by
  classical
  have hsub : splitPrimesLe (M4 ℓ k) X ⊆
      E4' ℓ k ∪ smallOrderSetFour (4 : ℤ) X (X / (2 * ℓ)) := by
    intro p hp
    by_cases hpE : p ∈ E4' ℓ k
    · exact Finset.mem_union_left _ hpE
    · exact Finset.mem_union_right _
        (splitPrimesLe_M4_sdiff_subset_smallOrder hℓ hk X
          (Finset.mem_sdiff.mpr ⟨hp, hpE⟩))
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- **(B2′) Per-level bound, closed form.** At every prime level
`ℓ`, `#(splitPrimesLe (M4 ℓ k) X) ≤ 2 + 3·(X/(2ℓ)+1)²`. -/
theorem card_splitPrimesLe_M4_le_sq {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    (X : ℕ) :
    (splitPrimesLe (M4 ℓ k) X).card ≤ 2 + 3 * (X / (2 * ℓ) + 1) ^ 2 := by
  refine le_trans (card_splitPrimesLe_M4_le hℓ hk X) ?_
  exact Nat.add_le_add (card_E4prime_le_two hℓ hk)
    (card_smallOrderSetFour_four_le X (X / (2 * ℓ)))

/-- **(B2″) Very large levels contribute only exceptions.** If
`X < 2ℓ` then `X/(2ℓ) = 0`, no prime has order `≤ 0`, and the
per-level count is at most the `≤ 2` exceptions in `E4' ℓ k`. -/
theorem card_splitPrimesLe_M4_le_two_of_lt {ℓ : ℕ} (hℓ : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) {X : ℕ} (h : X < 2 * ℓ) :
    (splitPrimesLe (M4 ℓ k) X).card ≤ 2 := by
  have hY : X / (2 * ℓ) = 0 := Nat.div_eq_of_lt h
  have hSO : (smallOrderSetFour (4 : ℤ) X (X / (2 * ℓ))).card ≤ 0 := by
    have h1 := card_smallOrderSetFour_le_cyclotomic (a := (4 : ℤ))
      (by norm_num) X (X / (2 * ℓ))
    rw [hY] at h1
    rw [hY]
    simpa using h1
  have h1 := card_splitPrimesLe_M4_le hℓ hk X
  have h2 := card_E4prime_le_two hℓ hk
  omega

/-- **Multiplicity at large levels is at most one.** Fix a prime
`p ≤ X` and a base `a` with `(a : ZMod p) ≠ 0` forced by the
hypotheses.  If `p` satisfies the elementary split conditions
`2ℓᵢ ∣ p−1 ∧ ord_p(a) ∣ (p−1)/(2ℓᵢ)` at two prime levels
`ℓ₁, ℓ₂ > √X`, then `ℓ₁ = ℓ₂`: writing `s_p = (p−1)/ord_p(a)`,
each condition gives `2ℓᵢ ∣ s_p`, distinct primes would give
`ℓ₁ℓ₂ ∣ s_p ≤ p−1 ≤ X`, contradicting `ℓ₁ℓ₂ > √X·√X = X`. -/
theorem eq_of_split_conditions_of_sqrt_lt {a : ℤ} {p X ℓ₁ ℓ₂ : ℕ}
    (hp : p.Prime) (hpX : p ≤ X)
    (hℓ₁ : ℓ₁.Prime) (hℓ₂ : ℓ₂.Prime)
    (h1 : Real.sqrt X < (ℓ₁ : ℝ)) (h2 : Real.sqrt X < (ℓ₂ : ℝ))
    (hc1 : 2 * ℓ₁ ∣ p - 1 ∧ orderOf (a : ZMod p) ∣ (p - 1) / (2 * ℓ₁))
    (hc2 : 2 * ℓ₂ ∣ p - 1 ∧ orderOf (a : ZMod p) ∣ (p - 1) / (2 * ℓ₂)) :
    ℓ₁ = ℓ₂ := by
  by_contra hne
  have hp1 : 0 < p - 1 := by have h2p := hp.two_le; omega
  have hquot1 : 1 ≤ (p - 1) / (2 * ℓ₁) :=
    Nat.div_pos (Nat.le_of_dvd hp1 hc1.1) (mul_pos (by norm_num) hℓ₁.pos)
  have hord_pos : 0 < orderOf (a : ZMod p) := Nat.pos_of_dvd_of_pos hc1.2 hquot1
  have : Fact p.Prime := ⟨hp⟩
  have ha_ne : (a : ZMod p) ≠ 0 := by
    intro h0
    have hord0 : orderOf (a : ZMod p) = 0 := by
      rw [h0]; exact orderOf_zero (ZMod p)
    omega
  have hord_dvd : orderOf (a : ZMod p) ∣ p - 1 :=
    ZMod.orderOf_dvd_card_sub_one ha_ne
  set s : ℕ := (p - 1) / orderOf (a : ZMod p) with hsdef
  have hs_pos : 0 < s :=
    Nat.div_pos (Nat.le_of_dvd hp1 hord_dvd) hord_pos
  have hs_eq : orderOf (a : ZMod p) * s = p - 1 := Nat.mul_div_cancel' hord_dvd
  have key : ∀ {ℓ : ℕ}, ℓ.Prime → 2 * ℓ ∣ p - 1 →
      orderOf (a : ZMod p) ∣ (p - 1) / (2 * ℓ) → 2 * ℓ ∣ s := by
    intro ℓ _hℓ h2ℓ hordℓ
    obtain ⟨t, ht⟩ := hordℓ
    have hpm : p - 1 = 2 * ℓ * (orderOf (a : ZMod p) * t) := by
      rw [← ht]
      exact (Nat.mul_div_cancel' h2ℓ).symm
    have heq : orderOf (a : ZMod p) * s =
        orderOf (a : ZMod p) * (2 * ℓ * t) := by
      rw [hs_eq, hpm]; ring
    exact ⟨t, Nat.mul_left_cancel hord_pos heq⟩
  have hdvd1 : ℓ₁ ∣ s :=
    dvd_trans (dvd_mul_left ℓ₁ 2) (key hℓ₁ hc1.1 hc1.2)
  have hdvd2 : ℓ₂ ∣ s :=
    dvd_trans (dvd_mul_left ℓ₂ 2) (key hℓ₂ hc2.1 hc2.2)
  have hprod_dvd : ℓ₁ * ℓ₂ ∣ s :=
    ((Nat.coprime_primes hℓ₁ hℓ₂).mpr hne).mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
  have hprod_le : ℓ₁ * ℓ₂ ≤ X := by
    refine le_trans (Nat.le_of_dvd hs_pos hprod_dvd) ?_
    refine le_trans (Nat.div_le_self (p - 1) (orderOf (a : ZMod p))) ?_
    omega
  have hprod_gt : (X : ℝ) < ((ℓ₁ * ℓ₂ : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    calc (X : ℝ) = Real.sqrt X * Real.sqrt X :=
          (Real.mul_self_sqrt (Nat.cast_nonneg X)).symm
      _ < (ℓ₁ : ℝ) * (ℓ₂ : ℝ) :=
          mul_lt_mul'' h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hleR : ((ℓ₁ * ℓ₂ : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hprod_le
  exact absurd hleR (not_le.mpr hprod_gt)

/-- **Generic ℓ-summed tail bound.** Let `Lset` be a finset of
prime levels all `> √X · log X`, and `S ℓ` finsets of primes
satisfying the elementary split conditions at level `ℓ`
(`p ≤ X`, `2ℓ ∣ p−1`, `ord_p(a) ∣ (p−1)/(2ℓ)`).  Then
`∑_{ℓ ∈ Lset} #(S ℓ) ≤ #{p ≤ X : ord_p(a) ≤ ⌊√X/(2 log X)⌋₊}`:
each `(ℓ, p)` pair in the sigma finset maps to `p` in the
small-order set, and this map is injective by multiplicity-one
(`eq_of_split_conditions_of_sqrt_lt`, using `ℓ > √X·log X ≥ √X`
since `log X > 1` for `X ≥ 3`). -/
theorem sum_card_le_smallOrderSetFour_of_sqrt_log_lt {a : ℤ} {X : ℕ} (hX : 3 ≤ X)
    {Lset : Finset ℕ} {S : ℕ → Finset ℕ}
    (hL : ∀ ℓ ∈ Lset, ℓ.Prime ∧ Real.sqrt X * Real.log X < (ℓ : ℝ))
    (hS : ∀ ℓ ∈ Lset, ∀ p ∈ S ℓ, p.Prime ∧ p ≤ X ∧ 2 * ℓ ∣ p - 1 ∧
      orderOf (a : ZMod p) ∣ (p - 1) / (2 * ℓ)) :
    (∑ ℓ ∈ Lset, (S ℓ).card) ≤
      (smallOrderSetFour a X ⌊Real.sqrt X / (2 * Real.log X)⌋₊).card := by
  classical
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hsqrtpos : 0 < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXposR
  have hlog1 : (1 : ℝ) < Real.log (X : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hXposR]
    exact lt_of_lt_of_le Real.exp_one_lt_three (by exact_mod_cast hX)
  have hmaps : ∀ ℓ ∈ Lset, ∀ p ∈ S ℓ,
      p ∈ smallOrderSetFour a X ⌊Real.sqrt X / (2 * Real.log X)⌋₊ := by
    intro ℓ hℓ p hp
    obtain ⟨hℓprime, hℓgt⟩ := hL ℓ hℓ
    obtain ⟨hp_prime, hpX, h2ℓ, hordvd⟩ := hS ℓ hℓ p hp
    have hp1 : 0 < p - 1 := by have h2p := hp_prime.two_le; omega
    have hp3 : 3 ≤ p := by
      have hle := Nat.le_of_dvd hp1 h2ℓ
      have hℓ2 := hℓprime.two_le
      omega
    have hquot_pos : 1 ≤ (p - 1) / (2 * ℓ) :=
      Nat.div_pos (Nat.le_of_dvd hp1 h2ℓ) (mul_pos (by norm_num) hℓprime.pos)
    have hord1 : 1 ≤ orderOf (a : ZMod p) :=
      Nat.pos_of_dvd_of_pos hordvd hquot_pos
    have hord_le : orderOf (a : ZMod p) ≤
        ⌊Real.sqrt X / (2 * Real.log X)⌋₊ := by
      apply Nat.le_floor
      have h1 : (orderOf (a : ZMod p) : ℝ) ≤
          (((p - 1) / (2 * ℓ) : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_of_dvd hquot_pos hordvd
      refine le_trans h1 ?_
      refine le_trans Nat.cast_div_le ?_
      have hstep2 : (((p - 1 : ℕ)) : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast (by omega : p - 1 ≤ X)
      have hℓposR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓprime.pos
      have hcast2ℓ : (((2 * ℓ : ℕ)) : ℝ) = 2 * (ℓ : ℝ) := by push_cast; ring
      rw [hcast2ℓ]
      refine le_trans
        (div_le_div_of_nonneg_right hstep2 (mul_nonneg (by norm_num) hℓposR.le)) ?_
      have hle1 : (X : ℝ) / (2 * (ℓ : ℝ)) ≤
          (X : ℝ) / (2 * (Real.sqrt X * Real.log X)) := by
        apply div_le_div_of_nonneg_left (Nat.cast_nonneg X)
          (mul_pos (by norm_num) (mul_pos hsqrtpos hlogpos))
        linarith [hℓgt.le]
      refine le_trans hle1 ?_
      have hid : (X : ℝ) / (2 * (Real.sqrt X * Real.log X)) =
          Real.sqrt X / (2 * Real.log X) := by
        have h1 : (X : ℝ) = Real.sqrt X * Real.sqrt X :=
          (Real.mul_self_sqrt (Nat.cast_nonneg X)).symm
        rw [h1]
        field_simp
        rw [Real.sqrt_sq (Real.sqrt_nonneg (X : ℝ))]
      exact le_of_eq hid
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp3, hpX⟩, hp_prime, hord1, hord_le⟩
  have hinj : Set.InjOn (fun q : Σ _ : ℕ, ℕ => q.2) (Lset.sigma S : Set _) := by
    rintro ⟨ℓ₁, p₁⟩ hq1 ⟨ℓ₂, p₂⟩ hq2 hpq
    simp only [Finset.mem_coe, Finset.mem_sigma] at hq1 hq2
    obtain ⟨hℓ₁mem, hp₁mem⟩ := hq1
    obtain ⟨hℓ₂mem, hp₂mem⟩ := hq2
    have hpq' : p₁ = p₂ := hpq
    subst hpq'
    obtain ⟨hℓ₁prime, hℓ₁gt⟩ := hL ℓ₁ hℓ₁mem
    obtain ⟨hℓ₂prime, hℓ₂gt⟩ := hL ℓ₂ hℓ₂mem
    have hsqrt_le : ∀ {ℓ : ℕ}, Real.sqrt X * Real.log X < (ℓ : ℝ) →
        Real.sqrt X < (ℓ : ℝ) := by
      intro ℓ hgt
      refine lt_of_le_of_lt ?_ hgt
      calc Real.sqrt X = Real.sqrt X * 1 := (mul_one _).symm
        _ ≤ Real.sqrt X * Real.log X :=
            mul_le_mul_of_nonneg_left hlog1.le (Real.sqrt_nonneg _)
    obtain ⟨hp_prime, hpX, h2ℓ₁, hord₁⟩ := hS ℓ₁ hℓ₁mem p₁ hp₁mem
    obtain ⟨-, -, h2ℓ₂, hord₂⟩ := hS ℓ₂ hℓ₂mem p₁ hp₂mem
    have hℓeq : ℓ₁ = ℓ₂ :=
      eq_of_split_conditions_of_sqrt_lt hp_prime hpX hℓ₁prime hℓ₂prime
        (hsqrt_le hℓ₁gt) (hsqrt_le hℓ₂gt) ⟨h2ℓ₁, hord₁⟩ ⟨h2ℓ₂, hord₂⟩
    subst hℓeq
    rfl
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun q : Σ _ : ℕ, ℕ => q.2) ?_ hinj
  rintro ⟨ℓ, p⟩ hq
  simp only [Finset.mem_coe, Finset.mem_sigma] at hq
  exact Finset.mem_coe.mpr (hmaps ℓ hq.1 p hq.2)

/-- **(B3) Finite summed tail for `M4`.** The sum, over prime
levels `ℓ > √X·log X`, of the nonexceptional split-prime counts
is at most the number of primes `p ≤ X` with
`ord_p(4) ≤ ⌊√X/(2 log X)⌋₊`.  Exceptional primes
(`p ∈ E4' ℓ k ⊆ {2, ℓ}`) are excluded levelwise; see the
`badFour` bridge below, where they are shown not to occur for
bad-set primes at all. -/
theorem sum_splitPrimesLe_M4_sdiff_le {k : ℤ} (hk : k ≠ 0) {X : ℕ} (hX : 3 ≤ X) :
    (∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
        (fun ℓ : ℕ => ℓ.Prime),
      (splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card) ≤
      (smallOrderSetFour (4 : ℤ) X ⌊Real.sqrt X / (2 * Real.log X)⌋₊).card := by
  classical
  refine sum_card_le_smallOrderSetFour_of_sqrt_log_lt (a := (4 : ℤ)) hX ?_ ?_
  · intro ℓ hℓ
    obtain ⟨hℓIcc, hℓprime⟩ := Finset.mem_filter.mp hℓ
    refine ⟨hℓprime, ?_⟩
    have h2 : ((⌊Real.sqrt X * Real.log X⌋₊ + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hℓIcc).1
    push_cast at h2
    linarith [Nat.lt_floor_add_one (Real.sqrt X * Real.log X), h2]
  · intro ℓ hℓ p hp
    obtain ⟨hℓIcc, hℓprime⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hp_split, hp_notE⟩ := Finset.mem_sdiff.mp hp
    have hp_split' : p ∈ (Finset.Ioc 0 X).filter
        (fun p => p.Prime ∧ splitCompletely (M4 ℓ k) p) := hp_split
    obtain ⟨hmemIoc, hp_prime, hp_splitC⟩ := Finset.mem_filter.mp hp_split'
    obtain ⟨h2ℓ, hord⟩ :=
      (splitCompletely_M4_iff_orderOf hℓprime hk hp_prime hp_notE).mp hp_splitC
    have hord' : orderOf ((4 : ℤ) : ZMod p) ∣ (p - 1) / (2 * ℓ) := by
      simpa using hord
    exact ⟨hp_prime, (Finset.mem_Ioc.mp hmemIoc).2, h2ℓ, hord'⟩

/-- **(B3′) Finite summed tail for `Mk`.** Same statement with
`Mk ℓ k`, `Ek' ℓ k` and base `k` (no size hypothesis on `k` is
needed for the multiplicity/sigma step). -/
theorem sum_splitPrimesLe_Mk_sdiff_le {k : ℤ} (hk : k ≠ 0) {X : ℕ} (hX : 3 ≤ X) :
    (∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
        (fun ℓ : ℕ => ℓ.Prime),
      (splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card) ≤
      (smallOrderSetFour k X ⌊Real.sqrt X / (2 * Real.log X)⌋₊).card := by
  classical
  refine sum_card_le_smallOrderSetFour_of_sqrt_log_lt (a := k) hX ?_ ?_
  · intro ℓ hℓ
    obtain ⟨hℓIcc, hℓprime⟩ := Finset.mem_filter.mp hℓ
    refine ⟨hℓprime, ?_⟩
    have h2 : ((⌊Real.sqrt X * Real.log X⌋₊ + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hℓIcc).1
    push_cast at h2
    linarith [Nat.lt_floor_add_one (Real.sqrt X * Real.log X), h2]
  · intro ℓ hℓ p hp
    obtain ⟨hℓIcc, hℓprime⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hp_split, hp_notE⟩ := Finset.mem_sdiff.mp hp
    have hp_split' : p ∈ (Finset.Ioc 0 X).filter
        (fun p => p.Prime ∧ splitCompletely (Mk ℓ k) p) := hp_split
    obtain ⟨hmemIoc, hp_prime, hp_splitC⟩ := Finset.mem_filter.mp hp_split'
    obtain ⟨h2ℓ, hord⟩ :=
      (splitCompletely_Mk_iff_orderOf hℓprime hk hp_prime hp_notE).mp hp_splitC
    exact ⟨hp_prime, (Finset.mem_Ioc.mp hmemIoc).2, h2ℓ, hord⟩

/-- **Bridge: `bad4SetFour` primes are nonexceptional split
primes.** The Phase 41 elementary bad set at level `ℓ` is
contained in `splitPrimesLe (M4 ℓ k) X \ E4' ℓ k`: bad primes
satisfy `p ≥ 3` and `ℓ ∣ (p−1)/2`, hence `p ∉ E4' ⊆ {2, ℓ}`
(`p = ℓ` would give `ℓ ≤ (ℓ−1)/2`), and the Phase 97 criterion
applies. -/
theorem bad4SetFour_subset_splitPrimesLe_M4_sdiff {k : ℤ} (hk : k ≠ 0)
    {X ℓ : ℕ} (hℓ : ℓ.Prime) :
    bad4SetFour k X ℓ ⊆ splitPrimesLe (M4 ℓ k) X \ E4' ℓ k := by
  classical
  intro p hp
  obtain ⟨hpIcc, hp_prime, hℓdvd, hpow⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hpIcc
  have hp_notE : p ∉ E4' ℓ k := by
    intro hpE
    have hmem := E4'_subset hℓ hk hpE
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · omega
    · have hle : p ≤ (p - 1) / 2 :=
        Nat.le_of_dvd (by omega) hℓdvd
      omega
  have hsplit : splitCompletely (M4 ℓ k) p :=
    (splitCompletely_M4_iff' hℓ hk p hp_prime hp_notE).mpr ⟨hℓdvd, hpow⟩
  have hmem : p ∈ splitPrimesLe (M4 ℓ k) X :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_prime.pos, hpX⟩, hp_prime, hsplit⟩
  exact Finset.mem_sdiff.mpr ⟨hmem, hp_notE⟩

/-- **Bridge: `badkSetFour` primes are nonexceptional split
primes.** Contained in `splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k`:
bad primes satisfy `p ≥ 3`, `p ≠ ℓ` as above, and
`p ∤ k` (else `(k : ZMod p) = 0` and the positive power in the
bad condition would be `0 ≠ 1`), hence `p ∉ Ek' ⊆ {2,ℓ} ∪ pf(k)`. -/
theorem badkSetFour_subset_splitPrimesLe_Mk_sdiff {k : ℤ} (hk : k ≠ 0)
    {X ℓ : ℕ} (hℓ : ℓ.Prime) :
    badkSetFour k X ℓ ⊆ splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k := by
  classical
  intro p hp
  obtain ⟨hpIcc, hp_prime, hℓdvd, hpow⟩ := Finset.mem_filter.mp hp
  obtain ⟨hp3, hpX⟩ := Finset.mem_Icc.mp hpIcc
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_notE : p ∉ Ek' ℓ k := by
    intro hpE
    have hmem := Ek'_subset hℓ hk hpE
    rcases Finset.mem_union.mp hmem with hleft | hright
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hleft
      rcases hleft with rfl | rfl
      · omega
      · have hle : p ≤ (p - 1) / 2 :=
          Nat.le_of_dvd (by omega) hℓdvd
        omega
    · have hpkdvd : p ∣ k.natAbs := (Nat.mem_primeFactors.mp hright).2.1
      have hdvdZ : ((p : ℕ) : ℤ) ∣ k := by
        have h1 : ((p : ℕ) : ℤ) ∣ ((k.natAbs : ℕ) : ℤ) := by
          exact_mod_cast hpkdvd
        rw [Int.natCast_natAbs] at h1
        exact (dvd_abs _ _).mp h1
      have hk0 : (k : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mpr hdvdZ
      have hexp : 1 ≤ ((p - 1) / 2) / ℓ :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hℓdvd) hℓ.pos
      rw [hk0, zero_pow (by omega : ((p - 1) / 2) / ℓ ≠ 0)] at hpow
      exact zero_ne_one hpow
  have hsplit : splitCompletely (Mk ℓ k) p :=
    (splitCompletely_Mk_iff' hℓ hk p hp_prime hp_notE).mpr ⟨hℓdvd, hpow⟩
  have hmem : p ∈ splitPrimesLe (Mk ℓ k) X :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_prime.pos, hpX⟩, hp_prime, hsplit⟩
  exact Finset.mem_sdiff.mpr ⟨hmem, hp_notE⟩

/-- **Small-order set at the tail scale is `o(π(X))`.** If the
small-order count is `≤ C·(Y+1)²` (real form), then at
`Y = ⌊√X/(2 log X)⌋₊` it is eventually `≤ ε·π(X)`: since
`(Y+1)² ≤ X/(2 (log X)²) + 2` and `π(X) ≥ X/(2 log X)`
eventually (Phase 39 `primeCounting_bounds_eventually`), the
ratio is `O(1/log X) + O((log X)/X)`.  Adaptation of the
Phase 42 asymptotics (`LargeTailHypFour_of_ne`). -/
theorem smallOrderSetFour_tail_card_le_eps {a : ℤ} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ X Y : ℕ, ((smallOrderSetFour a X Y).card : ℝ) ≤
      C * ((Y : ℝ) + 1) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ((smallOrderSetFour a X ⌊Real.sqrt X / (2 * Real.log X)⌋₊).card : ℝ) ≤
        ε * (Nat.primeCounting X : ℝ) := by
  classical
  have hCne : C ≠ 0 := ne_of_gt hC
  have hlogtop : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ))
      Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun X : ℕ => (Real.log (X : ℝ))⁻¹)
      Filter.atTop (nhds 0) := tendsto_inv_atTop_zero.comp hlogtop
  have hdiv : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 hinv) (ε / (2 * C)) (by positivity)
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 hdiv) (ε / (8 * C)) (by positivity)
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  refine ⟨max N1 (max N2 (max Xπ 3)), fun X hX => ?_⟩
  have hX1 : N1 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : N2 ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXπ : Xπ ≤ X :=
    le_trans (le_trans (le_trans (le_max_left Xπ 3) (le_max_right N2 _))
      (le_max_right N1 _)) hX
  have hX3 : 3 ≤ X :=
    le_trans (le_trans (le_trans (le_max_right Xπ 3) (le_max_right N2 _))
      (le_max_right N1 _)) hX
  have hlogpos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hXposR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hinvX : (Real.log (X : ℝ))⁻¹ < ε / (2 * C) := by
    have h := hN1 X hX1
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hlogpos)] at h
    exact h
  have hdivX : Real.log (X : ℝ) / (X : ℝ) < ε / (8 * C) := by
    have h := hN2 X hX2
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hlogpos hXposR)] at h
    exact h
  have hπX : (X : ℝ) / (2 * Real.log (X : ℝ)) ≤ (Nat.primeCounting X : ℝ) :=
    (hπ X hXπ).1
  set Yv : ℕ := ⌊Real.sqrt X / (2 * Real.log X)⌋₊ with hYdef
  have hYbound : (Yv : ℝ) ≤ Real.sqrt X / (2 * Real.log X) := by
    rw [hYdef]
    exact Nat.floor_le (div_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) hlogpos.le))
  have hexp : ((Yv : ℝ) + 1) ^ 2 ≤ (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) + 2 := by
    have h1 : ((Yv : ℝ) + 1) ^ 2 ≤
        (Real.sqrt X / (2 * Real.log X) + 1) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith [hYbound]) 2
    refine le_trans h1 ?_
    have hsq : (Real.sqrt X / (2 * Real.log (X : ℝ))) ^ 2 =
        (X : ℝ) / (4 * (Real.log (X : ℝ)) ^ 2) := by
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg X)]
      congr 1
      ring
    have hexp2 : (Real.sqrt X / (2 * Real.log (X : ℝ)) + 1) ^ 2 ≤
        2 * (Real.sqrt X / (2 * Real.log (X : ℝ))) ^ 2 + 2 := by
      nlinarith [sq_nonneg (Real.sqrt X / (2 * Real.log (X : ℝ)) - 1)]
    rw [hsq] at hexp2
    have htmp : (2 : ℝ) * ((X : ℝ) / (4 * (Real.log (X : ℝ)) ^ 2)) =
        (X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) := by
      field_simp
      ring
    linarith [hexp2, htmp]
  have hsumle : C / Real.log (X : ℝ) +
      4 * C * (Real.log (X : ℝ) / (X : ℝ)) ≤ ε := by
    have hA : C / Real.log (X : ℝ) < ε / 2 := by
      have h1 : C * (Real.log (X : ℝ))⁻¹ < C * (ε / (2 * C)) :=
        mul_lt_mul_of_pos_left hinvX hC
      have h2 : C * (ε / (2 * C)) = ε / 2 := by
        field_simp
      have h3 : C / Real.log (X : ℝ) = C * (Real.log (X : ℝ))⁻¹ :=
        div_eq_mul_inv _ _
      linarith [h1, h2, h3.ge]
    have hB : 4 * C * (Real.log (X : ℝ) / (X : ℝ)) < ε / 2 := by
      have h1 : 4 * C * (Real.log (X : ℝ) / (X : ℝ)) <
          4 * C * (ε / (8 * C)) :=
        mul_lt_mul_of_pos_left hdivX (by positivity)
      have h2 : (4 : ℝ) * C * (ε / (8 * C)) = ε / 2 := by
        have h8 : ((4 : ℝ) * C) ≠ 0 := ne_of_gt (mul_pos (by norm_num) hC)
        field_simp [hCne, h8]
        ring
      linarith [h1, h2.le]
    linarith [hA.le, hB.le]
  have hid : C * ((X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) + 2) =
      ((X : ℝ) / (2 * Real.log (X : ℝ))) *
        (C / Real.log (X : ℝ) + 4 * C * (Real.log (X : ℝ) / (X : ℝ))) := by
    have hne1 : Real.log (X : ℝ) ≠ 0 := ne_of_gt hlogpos
    have hne2 : (X : ℝ) ≠ 0 := ne_of_gt hXposR
    field_simp
    ring
  calc ((smallOrderSetFour a X Yv).card : ℝ) ≤ C * ((Yv : ℝ) + 1) ^ 2 :=
      hbound X Yv
    _ ≤ C * ((X : ℝ) / (2 * (Real.log (X : ℝ)) ^ 2) + 2) :=
        mul_le_mul_of_nonneg_left hexp hC.le
    _ = ((X : ℝ) / (2 * Real.log (X : ℝ))) *
        (C / Real.log (X : ℝ) + 4 * C * (Real.log (X : ℝ) / (X : ℝ))) := hid
    _ ≤ ((X : ℝ) / (2 * Real.log (X : ℝ))) * ε :=
        mul_le_mul_of_nonneg_left hsumle (div_nonneg hXposR.le (by positivity))
    _ ≤ (Nat.primeCounting X : ℝ) * ε :=
        mul_le_mul_of_nonneg_right hπX hε.le
    _ = ε * (Nat.primeCounting X : ℝ) := mul_comm _ _

/-- **(C) Summed `M4` tail is `o(π(X))`.** For every `ε > 0`,
eventually
`∑_{ℓ prime, √X·log X < ℓ ≤ X} #(split primes of M4 ℓ k outside E4') ≤ ε·π(X)`.
Finite form: `sum_splitPrimesLe_M4_sdiff_le` plus (B1″). -/
theorem tailSum_splitPrimesLe_M4_le_eps {k : ℤ} (hk : k ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
          (fun ℓ : ℕ => ℓ.Prime),
        ((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) ≤
        ε * (Nat.primeCounting X : ℝ) := by
  classical
  have hbound4 : ∀ X Y : ℕ, ((smallOrderSetFour (4 : ℤ) X Y).card : ℝ) ≤
      (3 : ℝ) * ((Y : ℝ) + 1) ^ 2 := by
    intro X Y
    have hcast : ((smallOrderSetFour (4 : ℤ) X Y).card : ℝ) ≤
        (((3 * (Y + 1) ^ 2 : ℕ)) : ℝ) := by
      exact_mod_cast card_smallOrderSetFour_four_le X Y
    push_cast at hcast
    exact hcast
  obtain ⟨X0, hX0⟩ := smallOrderSetFour_tail_card_le_eps (a := (4 : ℤ)) (C := (3 : ℝ))
    (by norm_num) hbound4 hε
  refine ⟨max X0 3, fun X hX => ?_⟩
  have hX0X : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hsumℕ := sum_splitPrimesLe_M4_sdiff_le hk hX3 (X := X)
  calc (∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
          (fun ℓ : ℕ => ℓ.Prime),
        ((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ))
      = ((∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
          (fun ℓ : ℕ => ℓ.Prime),
        (splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℕ) : ℝ) :=
        (Nat.cast_sum _ _).symm
    _ ≤ ((smallOrderSetFour (4 : ℤ) X ⌊Real.sqrt X / (2 * Real.log X)⌋₊).card : ℝ) := by
        exact_mod_cast hsumℕ
    _ ≤ ε * (Nat.primeCounting X : ℝ) := hX0 X hX0X

/-- **(C′) Summed `Mk` tail is `o(π(X))`.** For `k ∉ {0, ±1}`,
eventually
`∑_{ℓ prime, √X·log X < ℓ ≤ X} #(split primes of Mk ℓ k outside Ek') ≤ ε·π(X)`.
The numeric input on this side is Phase 42's `a^d − 1` bound
(`card_smallOrder_le`), valid for every `k ≠ ±1`, including
negative `k` where the φ-form (A) is not proved here. -/
theorem tailSum_splitPrimesLe_Mk_le_eps {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hkm1 : k ≠ -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
          (fun ℓ : ℕ => ℓ.Prime),
        ((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ)) ≤
        ε * (Nat.primeCounting X : ℝ) := by
  classical
  obtain ⟨X0, hX0⟩ := smallOrderSetFour_tail_card_le_eps
    (a := k) (C := (Nat.log 2 (k.natAbs + 1) + 1 : ℝ))
    (by positivity)
    (fun X Y => card_smallOrder_le
      (fun d hd => pow_ne_one_of_ne hk1 hkm1 hd) X Y) hε
  refine ⟨max X0 3, fun X hX => ?_⟩
  have hX0X : X0 ≤ X := le_trans (le_max_left _ _) hX
  have hX3 : 3 ≤ X := le_trans (le_max_right _ _) hX
  have hsumℕ := sum_splitPrimesLe_Mk_sdiff_le hk0 hX3 (X := X)
  calc (∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
          (fun ℓ : ℕ => ℓ.Prime),
        ((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ))
      = ((∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
          (fun ℓ : ℕ => ℓ.Prime),
        (splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℕ) : ℝ) :=
        (Nat.cast_sum _ _).symm
    _ ≤ ((smallOrderSetFour k X ⌊Real.sqrt X / (2 * Real.log X)⌋₊).card : ℝ) := by
        exact_mod_cast hsumℕ
    _ ≤ ε * (Nat.primeCounting X : ℝ) := hX0 X hX0X

/-- **(C″) Summed `badFour` tail is `o(π(X))` (G129 discharge).**
For `k ∉ {0, ±1}` and every `ε > 0`, eventually
`∑_{ℓ prime, √X·log X < ℓ ≤ X} badFour k X ℓ ≤ ε·π(X)`,
via the two bridges (`bad4SetFour`/`badkSetFour` are contained
in the nonexceptional split sets) and (C)+(C′).  This discharges
the levels `ℓ > √X·log X` in summed form.  It does **not**
discharge the intermediate range `y₀ < ℓ ≤ √X·log X` inside
`UBAveragedHypFour` (Phase 80), which remains a named open
hypothesis; note the `UBAveragedHypFour` sum stops at
`√X·log X`, so no tail term occurs there. -/
theorem tailSum_badFour_le_eps {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hkm1 : k ≠ -1) {ε : ℝ} (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
          (fun ℓ : ℕ => ℓ.Prime), (badFour k X ℓ : ℝ)) ≤
        ε * (Nat.primeCounting X : ℝ) := by
  classical
  obtain ⟨X1, hX1⟩ := tailSum_splitPrimesLe_M4_le_eps hk0 (ε := ε / 2) (by linarith)
  obtain ⟨X2, hX2⟩ := tailSum_splitPrimesLe_Mk_le_eps hk0 hk1 hkm1
    (ε := ε / 2) (by linarith)
  refine ⟨max X1 (max X2 3), fun X hX => ?_⟩
  have hX1X : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hX2X : X2 ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hpoint : ∀ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
        (fun ℓ : ℕ => ℓ.Prime),
      (badFour k X ℓ : ℝ) ≤
        ((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) +
          ((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ) := by
    intro ℓ hℓ
    have hℓprime : ℓ.Prime := (Finset.mem_filter.mp hℓ).2
    have hbad : (badFour k X ℓ : ℝ) =
        ((bad4SetFour k X ℓ).card : ℝ) + ((badkSetFour k X ℓ).card : ℝ) := by
      unfold badFour
      exact Nat.cast_add _ _
    rw [hbad]
    have hle4 : (bad4SetFour k X ℓ).card ≤
        (splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card :=
      Finset.card_le_card (bad4SetFour_subset_splitPrimesLe_M4_sdiff hk0 hℓprime)
    have hleK : (badkSetFour k X ℓ).card ≤
        (splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card :=
      Finset.card_le_card (badkSetFour_subset_splitPrimesLe_Mk_sdiff hk0 hℓprime)
    exact add_le_add (by exact_mod_cast hle4) (by exact_mod_cast hleK)
  calc (∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
          (fun ℓ : ℕ => ℓ.Prime), (badFour k X ℓ : ℝ))
      ≤ ∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
          (fun ℓ : ℕ => ℓ.Prime),
        (((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ) +
          ((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ)) :=
        Finset.sum_le_sum hpoint
    _ = (∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
          (fun ℓ : ℕ => ℓ.Prime),
        ((splitPrimesLe (M4 ℓ k) X \ E4' ℓ k).card : ℝ)) +
        (∑ ℓ ∈ (Finset.Icc (⌊Real.sqrt X * Real.log X⌋₊ + 1) X).filter
          (fun ℓ : ℕ => ℓ.Prime),
        ((splitPrimesLe (Mk ℓ k) X \ Ek' ℓ k).card : ℝ)) :=
        Finset.sum_add_distrib
    _ ≤ ε / 2 * (Nat.primeCounting X : ℝ) +
        ε / 2 * (Nat.primeCounting X : ℝ) :=
        add_le_add (hX1 X hX1X) (hX2 X hX2X)
    _ = ε * (Nat.primeCounting X : ℝ) := by ring

end ProofGen.Erdos479
