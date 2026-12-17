module

public import ProofGen.Erdos479.PrimeAdjoining

/-!
# Erdős Problem 479: Phase 50 — Pollard-Factored Cofactor Adjoin Continuations

Phase 49's primorial extraction left composite cofactors of `2^n − k`
at small stop points (all prime factors `>10⁸`). Phase 50 factored
those cofactors (≤600 bits) by batched Brent Pollard rho
(multiprocessing, 19s wall) and tested every divisor found against
the adjoin conditions (`gcd(n,q)=1`, `q | 2^(nq) − k` mod `q`,
`k^q ≡ k (mod n)`). Qualifying adjoin primes `>10⁸` were found at
three stop points; the five single-step continuations are
kernel-verified here via `adjoin_coprime_of_dvd`:

- `k=-26`, seed `150`: `q = 3171661539346577513462857709887766969739437`;
- `k=-10`, seed `261`: `q = 7098365623743521558533087203597726151924596761112065228472495571366322123521`;
- `k=-34`, seed `273`: three distinct qualifying primes
  (`5748074953`, `33438778613`, and a 60-digit prime), each adjoining
  singly; sequential/combined adjoins among them fail numerically.

At the other factored stop points, no divisor found qualifies;
remaining unresolved cofactors (118–584 bits, Pollard cap exhausted)
may hide qualifying primes `>10⁸` — undetermined. No infinitude is
proved; these are single adjoin steps.
-/

@[expose] public section

namespace ProofGen.Erdos479

set_option maxRecDepth 100000 in
/-- **Adjoin continuation (Phase 50):** `475749230901986627019428656483165045460915550 = 150 · 3171661539346577513462857709887766969739437 ∈ A (-26)`,
adjoining the Pollard-found prime factor `3171661539346577513462857709887766969739437` of `2^150 − (-26)`
to the seed `150 ∈ A (-26)` (conditions checked by kernel `decide`). -/
theorem mem_A_neg_26_475749230901986627019428656483165045460915550 : 475749230901986627019428656483165045460915550 ∈ A (-26) := by
  have hn : 150 ∈ A (-26) := ⟨by norm_num, by decide⟩
  have hcop : Nat.Coprime 150 3171661539346577513462857709887766969739437 := by decide
  have hm_dvd : ((3171661539346577513462857709887766969739437 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (150 * 3171661539346577513462857709887766969739437) - (-26) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h1 : (2 : ZMod 3171661539346577513462857709887766969739437) ^ 150 = (-26) := by decide
    have h2 : ((-26) : ZMod 3171661539346577513462857709887766969739437) ^ 3171661539346577513462857709887766969739437 = (-26) := by decide
    rw [show (475749230901986627019428656483165045460915550 : ℕ) = 150 * 3171661539346577513462857709887766969739437 by norm_num, pow_mul, h1, h2, sub_self]
  have hk_pow : (-26 : ℤ) ^ 3171661539346577513462857709887766969739437 ≡ (-26) [ZMOD ((150 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    decide
  have h := adjoin_coprime_of_dvd hn (by norm_num) hcop hm_dvd hk_pow
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **Adjoin continuation (Phase 50):** `1852673427797059126777135760139006525652319754650249024631321344126610074238981 = 261 · 7098365623743521558533087203597726151924596761112065228472495571366322123521 ∈ A (-10)`,
adjoining the Pollard-found prime factor `7098365623743521558533087203597726151924596761112065228472495571366322123521` of `2^261 − (-10)`
to the seed `261 ∈ A (-10)` (conditions checked by kernel `decide`). -/
theorem mem_A_neg_10_1852673427797059126777135760139006525652319754650249024631321344126610074238981 : 1852673427797059126777135760139006525652319754650249024631321344126610074238981 ∈ A (-10) := by
  have hn : 261 ∈ A (-10) := ⟨by norm_num, by decide⟩
  have hcop : Nat.Coprime 261 7098365623743521558533087203597726151924596761112065228472495571366322123521 := by decide
  have hm_dvd : ((7098365623743521558533087203597726151924596761112065228472495571366322123521 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (261 * 7098365623743521558533087203597726151924596761112065228472495571366322123521) - (-10) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h1 : (2 : ZMod 7098365623743521558533087203597726151924596761112065228472495571366322123521) ^ 261 = (-10) := by decide
    have h2 : ((-10) : ZMod 7098365623743521558533087203597726151924596761112065228472495571366322123521) ^ 7098365623743521558533087203597726151924596761112065228472495571366322123521 = (-10) := by decide
    rw [show (1852673427797059126777135760139006525652319754650249024631321344126610074238981 : ℕ) = 261 * 7098365623743521558533087203597726151924596761112065228472495571366322123521 by norm_num, pow_mul, h1, h2, sub_self]
  have hk_pow : (-10 : ℤ) ^ 7098365623743521558533087203597726151924596761112065228472495571366322123521 ≡ (-10) [ZMOD ((261 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    decide
  have h := adjoin_coprime_of_dvd hn (by norm_num) hcop hm_dvd hk_pow
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **Adjoin continuation (Phase 50):** `1569224462169 = 273 · 5748074953 ∈ A (-34)`,
adjoining the Pollard-found prime factor `5748074953` of `2^273 − (-34)`
to the seed `273 ∈ A (-34)` (conditions checked by kernel `decide`). -/
theorem mem_A_neg_34_1569224462169 : 1569224462169 ∈ A (-34) := by
  have hn : 273 ∈ A (-34) := ⟨by norm_num, by decide⟩
  have hcop : Nat.Coprime 273 5748074953 := by decide
  have hm_dvd : ((5748074953 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (273 * 5748074953) - (-34) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h1 : (2 : ZMod 5748074953) ^ 273 = (-34) := by decide
    have h2 : ((-34) : ZMod 5748074953) ^ 5748074953 = (-34) := by decide
    rw [show (1569224462169 : ℕ) = 273 * 5748074953 by norm_num, pow_mul, h1, h2, sub_self]
  have hk_pow : (-34 : ℤ) ^ 5748074953 ≡ (-34) [ZMOD ((273 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    decide
  have h := adjoin_coprime_of_dvd hn (by norm_num) hcop hm_dvd hk_pow
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **Adjoin continuation (Phase 50):** `9128786561349 = 273 · 33438778613 ∈ A (-34)`,
adjoining the Pollard-found prime factor `33438778613` of `2^273 − (-34)`
to the seed `273 ∈ A (-34)` (conditions checked by kernel `decide`). -/
theorem mem_A_neg_34_9128786561349 : 9128786561349 ∈ A (-34) := by
  have hn : 273 ∈ A (-34) := ⟨by norm_num, by decide⟩
  have hcop : Nat.Coprime 273 33438778613 := by decide
  have hm_dvd : ((33438778613 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (273 * 33438778613) - (-34) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h1 : (2 : ZMod 33438778613) ^ 273 = (-34) := by decide
    have h2 : ((-34) : ZMod 33438778613) ^ 33438778613 = (-34) := by decide
    rw [show (9128786561349 : ℕ) = 273 * 33438778613 by norm_num, pow_mul, h1, h2, sub_self]
  have hk_pow : (-34 : ℤ) ^ 33438778613 ≡ (-34) [ZMOD ((273 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    decide
  have h := adjoin_coprime_of_dvd hn (by norm_num) hcop hm_dvd hk_pow
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **Adjoin continuation (Phase 50):** `39480804350577575214986502914911785471901950893178220769192517 = 273 · 144618330954496612509108069285391155574732420854132676810229 ∈ A (-34)`,
adjoining the Pollard-found prime factor `144618330954496612509108069285391155574732420854132676810229` of `2^273 − (-34)`
to the seed `273 ∈ A (-34)` (conditions checked by kernel `decide`). -/
theorem mem_A_neg_34_39480804350577575214986502914911785471901950893178220769192517 : 39480804350577575214986502914911785471901950893178220769192517 ∈ A (-34) := by
  have hn : 273 ∈ A (-34) := ⟨by norm_num, by decide⟩
  have hcop : Nat.Coprime 273 144618330954496612509108069285391155574732420854132676810229 := by decide
  have hm_dvd : ((144618330954496612509108069285391155574732420854132676810229 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (273 * 144618330954496612509108069285391155574732420854132676810229) - (-34) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h1 : (2 : ZMod 144618330954496612509108069285391155574732420854132676810229) ^ 273 = (-34) := by decide
    have h2 : ((-34) : ZMod 144618330954496612509108069285391155574732420854132676810229) ^ 144618330954496612509108069285391155574732420854132676810229 = (-34) := by decide
    rw [show (39480804350577575214986502914911785471901950893178220769192517 : ℕ) = 273 * 144618330954496612509108069285391155574732420854132676810229 by norm_num, pow_mul, h1, h2, sub_self]
  have hk_pow : (-34 : ℤ) ^ 144618330954496612509108069285391155574732420854132676810229 ≡ (-34) [ZMOD ((273 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    decide
  have h := adjoin_coprime_of_dvd hn (by norm_num) hcop hm_dvd hk_pow
  norm_num at h ⊢
  exact h

end ProofGen.Erdos479
