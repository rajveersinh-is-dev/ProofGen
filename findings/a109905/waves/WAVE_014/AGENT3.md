# Project A109905 Wave 14 Agent 3

**Elementary small-vs-large covering tradeoff on `Q_out`**

*(Analytical report; no tools were called.)*

## 1. Setup and a key simplification

Let `N > 54` be a zero of A109905, `L = ⌊N/2⌋`, and `Q = Q_in ⊔ Q_ram ⊔ Q_out` the covering set (Lean-verified partition). `S(N) = {k ∈ [1,L] : ∀ p | N, p ∤ P_N(k)}`.

**Lemma 1 (residues collapse to one class).** *For prime `p | N`: `p | P_N(k) ⟺ p | k`.*
Proof: `P_N(k) = ∏_{j=1}^k (N-j) ≡ (-1)^k k! (mod p)`, and `p | k! ⟺ p | k` for `k ≥ 1`. ∎

Hence `S(N) = {k ≤ L : gcd(k,N) = 1}` and, since every `p | N` lies in `Q`,
`B := [1,L] \ S(N) = ⋃_{q∈Q} {k ≤ L : q | k}` **exactly**.

**Lemma 2 (hits).** For `q ∈ Q`, `h_q = #{k ≤ L : q | k} = ⌊L/q⌋`. *Note `ν_q` never enters*: as `q | N`, the only residue is `k ≡ 0 (mod q)`. If `q ≤ L`: `h_q ≤ L/q ≤ N/(2q) < N/(2q)+1 ≤ N/q+2`. If `q > L`: `h_q = 0 ≤ 2` (Lean-verified `card_dvd_P_le_two_of_gt_half`). Both `ν_q = 1` and `ν_q = 2` give the same `N/(2q)+1`; the `+2` for `Q_small` is valid but not sharp.

## 2. The exact tradeoff (corrected direction)

Union bound on `B` plus `L ≤ N/2` gives the true, sharp form:

> **(T)** `1/2 − |S(N)|/N ≤ Σ_{Q_ram}(1/(2q)+1/N) + Σ_{Q_small}(1/q+2/N) + 2|Q_large|/N`.

The upper-bound form `Σ… ≥ |S|/N − Σ_{Q_ram}…` is **false as literally stated**: for prime `N`, `S = [1,L]`, `Q_small = ∅`, `Q_ram ⊆ {N}`, `Q_large = {N}`, so LHS `= 2/N` while RHS `≈ 1/2`. The correct right-hand side is `1/2 − |S|/N`; equivalently `|S|/N ≤ 1/2`.

**Corollary.** `|S(N)| = (φ(N) − 1)/2` for odd `N`, `φ(N)/2` for even `N` (fixed points of `k ↔ N−k`). With `|Q_ram| ≤ 0.862 log_2 N`, `q ≥ 5` and Mertens: `Σ_{Q_ram} 1/(2q) ≤ (1/2) logloglog N + O(1)`, so

> **(C)** `Σ_{Q_small}(1/q+2/N) + 2|Q_large|/N ≥ 1/2 − |S|/N − (1/2)logloglog N − o(1)`.

## 3. The two extreme regimes

**A. `Q_large = ∅`.** (C) gives `Σ_{Q_small} 1/q ≥ 1/2 − |S|/N − (1/2)logloglog N − o(1)`. If `|S|/N ≍ 1/2` (prime/semiprime-like), this is `≥ 1/2 − o(1)` up to the `logloglog` slack, comfortably compatible with the character-sum heuristic `Σ_{q ≤ N/2, χ_D(q)=1} 1/q ~ (1/2)loglog N`, since `loglog N ≫ logloglog N`. For primorial-like `N` (`|S|/N ≍ 1/(loglog N)^2`, the project's estimate) the bound is eventually vacuous.

**B. `Q_small = ∅`.** (C) gives `|Q_large| ≥ N/4 − |S|/2 − O(N logloglog N)`; the `|S|` term enters with a **negative**, not positive, sign.

**The honest comparison.** `logloglog N / (1/(loglog N)^2) = (loglog N)^2 logloglog N → ∞`. So `Σ_{Q_ram}1/(2q)` indeed eventually **exceeds** `|S|/N` for primorial-like `N`: the tradeoff is vacuous there. Conversely, when `N` is prime/semiprime-like, `|S|/N ≍ 1/2` while `Q_ram` contributes `o(1)` (for prime `N`, at most `1/(2N)+1/N`), so the tradeoff is strong and forces `Q_out` mass.

## 4. Lean-formalizable form of Step 1

```lean
theorem tradeoff (N : ℕ) (hN : 54 < N) (hzero : IsA109905Zero N)
    (Qram Qsmall Qlarge : Finset ℕ) (hpart : Qram ∪ Qsmall ∪ Qlarge = coveringPrimes N) :
    ((N / 2 : ℕ) : ℝ) ≤ (S N).card +
      ∑ q ∈ Qram, ((N : ℝ) / (2 * q) + 1) +
      ∑ q ∈ Qsmall, ((N : ℝ) / q + 2) +
      2 * (Qlarge.card : ℝ) := by
  sorry -- to be proved by Finset.card_union_le + floor_le_div, using Lemma 1
```

## Summary

1. For `q | N` only the class `k ≡ 0 (mod q)` occurs, so `ν_q` is irrelevant and `h_q = ⌊L/q⌋`.
2. The exact tradeoff is the **deficiency** inequality (T); the sign of `|S|/N` in the requested form is wrong.
3. `Q_ram`'s weight `(1/2)logloglog N` eventually dominates `|S|/N` for primorial-like `N` (vacuous), but is `o(1)` when `|S|/N ≍ 1/2`, where the tradeoff has real content.