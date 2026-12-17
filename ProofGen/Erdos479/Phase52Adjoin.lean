module

public import ProofGen.Erdos479.PrimeAdjoining

/-!
# Erdős Problem 479: Phase 52 — ECM-Found Adjoin Continuations (Higher-B1 Campaign)

Higher-B1 Montgomery ECM campaign (B1 ∈ {10⁶, 3×10⁶}, many curves,
pure Python) on the cofactors left unresolved by Phase 51 found two
further qualifying adjoin primes `>10⁸` at stop points `k=82`
(seed `594`) and `k=94` (seed `930`); both single-step continuations
are kernel-verified here via `adjoin_coprime_of_dvd`. Further rounds
of the campaign (same script, `research/phase52/computational/`)
may add more; the file is updated accordingly before commit.

No infinitude is proved: these are single adjoin steps.
-/

@[expose] public section

namespace ProofGen.Erdos479

set_option maxRecDepth 100000 in
/-- **Adjoin continuation (Phase 52):** `55619730959085420534 = 594 · 93635910705531011 ∈ A 82`,
adjoining the ECM-found prime factor `93635910705531011` of `2^594 − 82` to the
seed `594 ∈ A 82` (conditions checked by kernel `decide`). -/
theorem mem_A_82_55619730959085420534 : 55619730959085420534 ∈ A 82 := by
  have hn : 594 ∈ A 82 := ⟨by norm_num, by decide⟩
  have hcop : Nat.Coprime 594 93635910705531011 := by decide
  have hm_dvd : ((93635910705531011 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (594 * 93635910705531011) - 82 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h1 : (2 : ZMod 93635910705531011) ^ 594 = (82) := by decide
    have h2 : ((82) : ZMod 93635910705531011) ^ 93635910705531011 = (82) := by decide
    rw [show (55619730959085420534 : ℕ) = 594 * 93635910705531011 by norm_num, pow_mul, h1, h2, sub_self]
  have hk_pow : (82 : ℤ) ^ 93635910705531011 ≡ (82) [ZMOD ((594 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    decide
  have h := adjoin_coprime_of_dvd hn (by norm_num) hcop hm_dvd hk_pow
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **Adjoin continuation (Phase 52):** `32360547675460201794930 = 930 · 34796287823075485801 ∈ A 94`,
adjoining the ECM-found prime factor `34796287823075485801` of `2^930 − 94` to the
seed `930 ∈ A 94` (conditions checked by kernel `decide`). -/
theorem mem_A_94_32360547675460201794930 : 32360547675460201794930 ∈ A 94 := by
  have hn : 930 ∈ A 94 := ⟨by norm_num, by decide⟩
  have hcop : Nat.Coprime 930 34796287823075485801 := by decide
  have hm_dvd : ((34796287823075485801 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (930 * 34796287823075485801) - 94 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have h1 : (2 : ZMod 34796287823075485801) ^ 930 = (94) := by decide
    have h2 : ((94) : ZMod 34796287823075485801) ^ 34796287823075485801 = (94) := by decide
    rw [show (32360547675460201794930 : ℕ) = 930 * 34796287823075485801 by norm_num, pow_mul, h1, h2, sub_self]
  have hk_pow : (94 : ℤ) ^ 34796287823075485801 ≡ (94) [ZMOD ((930 : ℕ) : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    decide
  have h := adjoin_coprime_of_dvd hn (by norm_num) hcop hm_dvd hk_pow
  norm_num at h ⊢
  exact h

end ProofGen.Erdos479
