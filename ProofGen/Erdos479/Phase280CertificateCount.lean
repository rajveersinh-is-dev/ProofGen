module

public import ProofGen.Erdos479.Phase277OrderCertificates

/-!
# Erdős Problem 479: Phase 280 — certificate set ⇒ order-witness lower bound (M4.2)

Formalises M4.2 of `research/wave21/SIGNED_BUDGET_NEXT.md` §M4.

Given a finite set `E` of certified order classes (each `e ∈ E` divides `p - 1`,
is `> 1`, is a multiple of `d_p = ord_p(4)`, and has no prime candidate
`q ≤ p` with `q ≡ 1 (mod e)` dividing `Φ_e(4)`), the M4.1 certificate
(`exists_hit_of_no_small_candidate`, Phase 277) produces for each `e` a retained
prime `q_e` with `ord_{q_e}(4) = e`.  Since `q_e` is an order witness
(`q_e ∈ bigPrimeDivsFour` and `d_p ∣ ord_{q_e}(4)`) and `e ↦ q_e` is injective
(the order is recovered from `q_e`), the certificate set injects into the
witness set, so `#E ≤ orderWitnessCountFour p`.

Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-- **M4.2.** A certified set of order classes injects into the order witnesses,
giving `#E ≤ orderWitnessCountFour p`. -/
theorem orderWitnessCountFour_ge_of_certificates {p : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) {E : Finset ℕ}
    (hE : ∀ e ∈ E, e ∣ p - 1 ∧ 1 < e ∧ ordFour p ∣ e ∧
      ∀ q : ℕ, q.Prime → q ≤ p → q ≡ 1 [MOD e] →
        ¬ (q : ℤ) ∣ (Polynomial.cyclotomic e ℤ).eval (4 : ℤ)) :
    E.card ≤ orderWitnessCountFour p := by
  -- For each certified class choose the primitive prime `q e` supplied by M4.1.
  choose q hq using fun e he =>
    exists_hit_of_no_small_candidate hp (hE e he).1 (hE e he).2.1
      (hE e he).2.2.1 (hE e he).2.2.2
  -- Totalise the choice to a function on all of `ℕ` (junk value `0` outside `E`).
  let f : ℕ → ℕ := fun e => if he : e ∈ E then q e he else 0
  have hf : ∀ e (he : e ∈ E), f e = q e he := fun e he => dite_eq_left he
  -- `f e` is an order witness for every `e ∈ E`.
  have hmem : ∀ e ∈ E,
      f e ∈ (bigPrimeDivsFour (4 : ℤ) p).filter
        (fun r => ordFour p ∣ orderOf (4 : ZMod r)) := by
    intro e he
    obtain ⟨hhit, hord⟩ := hq e he
    rw [hitPrimeDivsFour, Finset.mem_filter] at hhit
    rw [hf e he, Finset.mem_filter]
    exact ⟨hhit.1, by rw [hord]; exact (hE e he).2.2.1⟩
  -- `f` is injective on `E`: the class is recovered as the order of `4` mod `f e`.
  have hinj : (E : Set ℕ).InjOn f := by
    intro e1 he1 e2 he2 heq
    have h1 : orderOf (4 : ZMod (f e1)) = e1 := by
      rw [hf e1 he1]; exact (hq e1 he1).2
    have h2 : orderOf (4 : ZMod (f e2)) = e2 := by
      rw [hf e2 he2]; exact (hq e2 he2).2
    rw [← h1, ← h2, heq]
  -- Inject `E` into the witness set.
  have h := Finset.card_le_card_of_injOn f (fun e he => hmem e he) hinj
  simpa only [orderWitnessCountFour] using h

end ProofGen.Erdos479
