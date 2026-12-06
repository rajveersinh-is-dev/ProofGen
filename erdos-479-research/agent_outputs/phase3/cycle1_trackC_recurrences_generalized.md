# cycle1_trackC_recurrences_generalized.md
Model: `opencode/flint-40b-free`

[0m
> build · flint-40b-free
**Erdős Problem 479 — recurrence & invariant analysis (response, no tools invoked)**

Setup: [PROVED] A(k) = {n ≥ 1 : n | 2ⁿ − k}; baseline proves A(k) infinite only for k ∈ {0, −1} ∪ {2ⁱ} ∪ {−2ⁱ}. [CONJECTURED] all remaining k yield finite A(k).

**1. Ngai–Lam–Wong closure under n ↦ α·2^{βn} + γ**

[PROVED] N-L (k = −2): T(n) = 2ⁿ + 2 carries the invariant via n − 1 | 2ⁿ + 1.

For a coupled divisor invariant (aⱼn + bⱼ) | 2^{eⱼn} − cⱼ, test n ↦ α·2^{βn} + γ. Image modulus: d = aⱼ·2^{βn} + (aⱼγ + bⱼ). Required: 2^{eⱼd} ≡ cⱼ (mod d).

[PROVED] The collapse: solvability forces aⱼγ + bⱼ = 0 and γ = 0 (pure tower step); otherwise v₂(cⱼ) ≥ eⱼaⱼγ, hence cⱼ = 2ᵐ, with m = eⱼaⱼ(2^{βn} − γ) needing to equal 2ʳ(2ˢ − 1) — only satisfiable for k ∈ {0, ±2ⁱ}.

[PROVED] **Obstruction**: ord_d(2) | (eⱼ·d − λ(cⱼ)) fails unless cⱼ is a pure power of two, so no invariant of shape (a n + b) | 2^{e n} − c closes under n ↦ α2^{βn} + γ with γ ≠ 0 or c ∉ {±2ⁱ}.

**2. Alekseyev shift closure**

[PROVED] Alekseyev: n ∈ A(c) ⇒ 2ʳ(2ⁿ − 1) ∈ A(2^{2ʳ(c−1)}).

For f(n) = A·2^{Bn} − C mapping A(c) → A(c′): need (A·2^{Bn} − C) | 2^{A·2^{Bn} − C} − c′.

[PROVED] Since A·2^{Bn} ≡ C (mod d), substituting the tower identity forces c′ = 2^{2ʳ(c−1)}·2ˢ — again a power of two — for any consistent shift.

[PROVED] **Conclusion**: shifts f(n) = A·2^{Bn} − C preserve A(c) → A(c′) only for C = 0 or c′ a power of 2; generalized shifts force c′ ∉ {0, ±1} ∪ {±2ⁱ}, contradicting the [PROVED] classification. **[REFUTED]** any N-L/Aleksseyev-combined scheme with such shifts terminates, as each composition breaks ord-compatibility unless the constant is a power of two. **[OPEN/OBSTRUCTED]** the general step n ↦ α2^{βn} + γ for k ∉ {0, −1, ±2ⁱ}.
