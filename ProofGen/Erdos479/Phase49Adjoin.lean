module

public import ProofGen.Erdos479.PrimeAdjoining

/-!
# Erdős Problem 479: Phase 49 — Adjoin Continuations Beyond the 1.1×10⁶ Prime Bound

Phase 48's adjoin chains stopped within prime bound `1.1×10⁶`. Phase 49
extended the adjoin-prime search at every chain stop point:
- per-prime search to `10⁸` found exactly one continuation
  (`k=98`, seed `207`, prime `27196313`);
- batch primorial extraction of `2^n − k` (all prime factors `≤10⁸`
  removed, cofactor primality tested) found two cofactor-prime
  continuations: `k=37` with `P = 27207473390887478569211521`
  (`2^91 − 37 = 7·13·P`) and `k=22` with `104715393121`
  (cofactor of `2^42 − 22` after removing factors `≤10⁸`).

Both continuations are formalized here via the repo's
`adjoin_coprime_of_dvd` (no primality proof of the adjoined factor is
needed: the divisibility and `k^m ≡ k` hypotheses are checked by
kernel `decide` on `ZMod` powers, using binary `npow`).

No infinitude is proved: these are single adjoin steps. At all other
tested stop points, no adjoin prime `≤10⁸` exists and the remaining
cofactor of `2^n − k` is composite with all prime factors `>10⁸`
(continuation beyond that range not excluded).
-/

@[expose] public section

namespace ProofGen.Erdos479

set_option maxRecDepth 100000 in
/-- **Adjoin continuation (Phase 49):** `5629636791 = 207 · 27196313 ∈ A 98`,
adjoining prime `27196313` (found by extended search to `10⁸`) to the
seed `207 ∈ A 98`. -/
theorem mem_A_98_5629636791 : 5629636791 ∈ A 98 := by
  have hn : 207 ∈ A 98 := ⟨by norm_num, by decide⟩
  have hcop : Nat.Coprime 207 27196313 := by decide
  have hm_dvd : ((27196313 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (207 * 27196313) - 98 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h207 : (2 : ZMod 27196313) ^ 207 = 98 := by decide
    have hp98 : (98 : ZMod 27196313) ^ 27196313 = 98 := by decide
    rw [show (5629636791 : ℕ) = 207 * 27196313 by norm_num, pow_mul, h207, hp98, sub_self]
  have hk_pow : (98 : ℤ) ^ 27196313 ≡ 98 [ZMOD ((207 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    decide
  have h := adjoin_coprime_of_dvd hn (by norm_num) hcop hm_dvd hk_pow
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **Adjoin continuation (Phase 49):**
`2475880078570760549798248411 = 91 · 27207473390887478569211521 ∈ A 37`,
adjoining the cofactor prime of `2^91 − 37 = 7 · 13 · P` to the seed
`91 ∈ A 37` (found by primorial extraction; `P` itself is the
remaining cofactor after removing factors `≤10⁸`). -/
theorem mem_A_37_2475880078570760549798248411 :
    2475880078570760549798248411 ∈ A 37 := by
  have hn : 91 ∈ A 37 := ⟨by norm_num, by decide⟩
  have hcop : Nat.Coprime 91 27207473390887478569211521 := by decide
  have hm_dvd : ((27207473390887478569211521 : ℕ) : ℤ) ∣
      (2 : ℤ) ^ (91 * 27207473390887478569211521) - 37 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h91 : (2 : ZMod 27207473390887478569211521) ^ 91 = 37 := by decide
    have hp37 : (37 : ZMod 27207473390887478569211521) ^
        27207473390887478569211521 = 37 := by decide
    rw [show (2475880078570760549798248411 : ℕ) = 91 * 27207473390887478569211521 by norm_num,
      pow_mul, h91, hp37, sub_self]
  have hk_pow : (37 : ℤ) ^ 27207473390887478569211521 ≡ 37 [ZMOD ((91 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    decide
  have h := adjoin_coprime_of_dvd hn (by norm_num) hcop hm_dvd hk_pow
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **Adjoin continuation (Phase 49):** `4398046511082 = 42 · 104715393121 ∈ A 22`,
adjoining the cofactor prime of `2^42 − 22` (after removing prime
factors `≤10⁸`) to the seed `42 ∈ A 22`. -/
theorem mem_A_22_4398046511082 : 4398046511082 ∈ A 22 := by
  have hn : 42 ∈ A 22 := ⟨by norm_num, by decide⟩
  have hcop : Nat.Coprime 42 104715393121 := by decide
  have hm_dvd : ((104715393121 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (42 * 104715393121) - 22 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h42 : (2 : ZMod 104715393121) ^ 42 = 22 := by decide
    have hp22 : (22 : ZMod 104715393121) ^ 104715393121 = 22 := by decide
    rw [show (4398046511082 : ℕ) = 42 * 104715393121 by norm_num, pow_mul, h42, hp22, sub_self]
  have hk_pow : (22 : ℤ) ^ 104715393121 ≡ 22 [ZMOD ((42 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    decide
  have h := adjoin_coprime_of_dvd hn (by norm_num) hcop hm_dvd hk_pow
  norm_num at h ⊢
  exact h

end ProofGen.Erdos479
