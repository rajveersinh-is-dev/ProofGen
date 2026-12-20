# Wave 2 · Agent 5 — Lean 4 Formalization & Adversarial Proof Audit (A109905)

- Environment: Lean 4 `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`, Windows, repo `ProofGen`.
- Scope rule respected: **I made no edits under `ProofGen/`.** The A109905 nodes below
  were verified by compiling the existing working tree read-only (see Commands).
  (The working tree already carried an earlier Wave-2 attempt's uncommitted additions to
  `ProofGen/A109905/*.lean`; this report independently re-verifies them.)
- No `sorry`, `admit`, `axiom`, `native_decide`, `ofReduceBool`, `trustCompiler`, or `unsafe`
  appears in any new code. Marker scan of `ProofGen/A109905` finds only two comment mentions.

## Status of the 7 assigned items

| # | Item | Verdict |
|---|------|---------|
| 1 | `a_pos_iff_exists_shifted_prime_factorization` | **VERIFIED** (tree `PrimeExistence.lean`) + edge cases `n = 0, 1, 2` machine-checked |
| 2 | `not_dvd_two_P_of_ge_n` (+ sharper `dvd_sub_or_add_of_dvd_two_P`, helper `P_add_mul_sub_eq`) | **VERIFIED** (tree `Divisibility.lean`) |
| 3 | `lcm_covering_gt` | **REFUTED as stated** (kernel-checked counterexamples). Corrected version **PROVED** (new, below) |
| 4 | `sq_add_four_poly_natDegree_zero`, `sq_add_four_poly_int_eq_zero` | **PROVED** (new, below) |
| 5 | `a_eq_zero_iff_forall_exists_prime_dvd_le` | **VERIFIED** (tree `Covering.lean`) |
| 6 | `a_pos_of_four_mul_sub_fifteen_prime`, `P_two_mul_three_pow_six_mul`, `five_not_dvd_P_two_mul_three_pow_of_even_b` | **VERIFIED** (tree) |

All nine declarations already present in the working tree depend only on
`[propext, Classical.choice, Quot.sound]`; the two new polynomial theorems and the corrected
lcm barrier do too. Full `#print axioms` output is reproduced under Commands.

## Item 3 is false as stated (adversarial audit)

The proposed statement

```lean
theorem lcm_covering_gt {n : ℕ} (hn : 2 ≤ n) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (h2 : 2 ∈ Q)
    (hcover : ∀ d ∈ Finset.range (n - 1), d % 2 = n % 2 →
      ∃ q ∈ Q, (d : ZMod q) ^ 2 = (n : ZMod q) ^ 2 + 4) :
    n < Q.lcm id
```

is refuted. Root cause: for `q = 2`, `d % 2 = n % 2` already forces
`d² ≡ d ≡ n ≡ n² ≡ n² + 4 (mod 2)`, so the hypothesis `h2 : 2 ∈ Q` makes the `q = 2` part of
`hcover` automatic; any `Q ∋ 2` with `Q.lcm id ≤ n` then covers. Counterexamples,
**kernel-checked in Lean** (`decide`, file `Counterexamples.lean`):

- `n = 4`, `Q = {2}`: even `d ∈ {0, 2}` both satisfy the congruence mod 2, but `lcm = 2 ≤ 4`.
- `n = 6`, `Q = {2}`: `lcm = 2 ≤ 6`.
- Even dropping `h2`, `n = 3`, `Q = {3}`: `d = 1` is the only odd `d`, and `1 ≡ 13 ≡ 1 (mod 3)`,
  but `lcm = 3 ≤ 3` (this is why a lower bound `4 ≤ n` is also needed).

The same counterexamples were confirmed by an independent Python census (not shown as proof;
the `decide` proofs above are the certificate).

### Corrected statement (new, PROVED)

Adding `hodd : ∀ q ∈ Q, q ≠ 2` (so `q = 2` can no longer trivially cover) and `hn : 4 ≤ n`
makes the barrier true. Verified with exit 0, axioms `[propext, Classical.choice, Quot.sound]`:

```lean
theorem lcm_covering_gt {n : ℕ} (hn : 4 ≤ n) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (hodd : ∀ q ∈ Q, q ≠ 2)
    (hcover : ∀ d ∈ Finset.range (n - 1), d % 2 = n % 2 →
      ∃ q ∈ Q, (d : ZMod q) ^ 2 = (n : ZMod q) ^ 2 + 4) :
    n < Q.lcm id := by
  by_contra hcon
  set M := Q.lcm id with hM
  have hMle : M ≤ n := by
    rw [hM]
    exact Nat.le_of_not_gt hcon
  have hMpos : 0 < M := by
    rw [Nat.pos_iff_ne_zero]
    rw [hM]
    rw [Finset.lcm_ne_zero_iff]
    intro q hq
    exact (hQ q hq).ne_zero
  -- Helper: a natural number that is zero in `ZMod q` is divisible by `q`.
  have zmod_zero_dvd : ∀ {q c : ℕ}, (c : ZMod q) = 0 → q ∣ c := by
    intro q c h
    exact (ZMod.natCast_eq_zero_iff c q).mp h
  -- Helper: an odd prime cannot divide `4`.
  have not_dvd_four : ∀ {q : ℕ}, q ∈ Q → q ∣ 4 → False := by
    intro q hq hdvd
    have hq2 : q ∣ 2 := by
      have h' : q ∣ 2 * 2 := by simpa using hdvd
      rcases (hQ q hq).dvd_mul.mp h' with h | h <;> exact h
    have hqeq : q = 2 := (Nat.prime_dvd_prime_iff_eq (hQ q hq) Nat.prime_two).mp hq2
    exact hodd q hq hqeq
  -- Helper: extracting `4 = 0` from `a² = a² + 4`.
  have four_zero_of_sq_eq {q : ℕ} {a : ZMod q} (h : a ^ 2 = a ^ 2 + 4) :
      (4 : ZMod q) = 0 := by
    have h' : a ^ 2 + 0 = a ^ 2 + 4 := by simpa using h
    exact (add_left_cancel h').symm
  by_cases hA : 2 * M ≤ n
  · -- Case A: `2M ≤ n`, choose `d = n - 2M`, so `d ≡ n (mod q)`.
    have hd : n - 2 * M ∈ Finset.range (n - 1) := by
      rw [Finset.mem_range]
      omega
    have hpar : (n - 2 * M) % 2 = n % 2 := by omega
    obtain ⟨q, hq, hqeq⟩ := hcover (n - 2 * M) hd hpar
    have hqM : q ∣ M := by
      rw [hM]
      exact Finset.dvd_lcm (f := id) hq
    have hMq : (M : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff M q).mpr hqM
    have hdn : ((n - 2 * M : ℕ) : ZMod q) = (n : ZMod q) := by
      rw [Nat.cast_sub hA, Nat.cast_mul, hMq, mul_zero, sub_zero]
    have h4 : (4 : ZMod q) = 0 :=
      four_zero_of_sq_eq (a := (n : ZMod q)) (by simpa [hdn] using hqeq)
    exact not_dvd_four hq (zmod_zero_dvd h4)
  · -- Now `n < 2M`.
    have hn2M : n ≤ 2 * M := by omega
    by_cases hB : M ≤ n - 1
    · -- Case B: `M ≤ n - 1`, choose `d = 2M - n`, so `d ≡ -n (mod q)`.
      have hd : 2 * M - n ∈ Finset.range (n - 1) := by
        rw [Finset.mem_range]
        omega
      have hpar : (2 * M - n) % 2 = n % 2 := by omega
      obtain ⟨q, hq, hqeq⟩ := hcover (2 * M - n) hd hpar
      have hqM : q ∣ M := by
        rw [hM]
        exact Finset.dvd_lcm (f := id) hq
      have hMq : (M : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff M q).mpr hqM
      have hdn : ((2 * M - n : ℕ) : ZMod q) = -(n : ZMod q) := by
        rw [Nat.cast_sub hn2M, Nat.cast_mul, hMq, mul_zero, zero_sub]
      have h4 : (4 : ZMod q) = 0 :=
        four_zero_of_sq_eq (a := (n : ZMod q)) (by simpa [hdn, neg_sq] using hqeq)
      exact not_dvd_four hq (zmod_zero_dvd h4)
    · -- In the remaining case, `M = n`.
      have hMn : M = n := by omega
      have hnq_of : ∀ q ∈ Q, (n : ZMod q) = 0 := by
        intro q hq
        have hqM : q ∣ M := by
          rw [hM]
          exact Finset.dvd_lcm (f := id) hq
        have hMq : (M : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff M q).mpr hqM
        rwa [hMn] at hMq
      by_cases h3 : 3 ∈ Q
      · -- Case D: `3 ∈ Q`, hence `3 ∣ n` and `n ≥ 6`; choose `d = n - 6`.
        have h3dvdM : 3 ∣ M := by
          rw [hM]
          exact Finset.dvd_lcm (f := id) h3
        have h3dvdn : 3 ∣ n := by rwa [hMn] at h3dvdM
        obtain ⟨c, hc⟩ := h3dvdn
        have hn6 : 6 ≤ n := by omega
        have hd : n - 6 ∈ Finset.range (n - 1) := by
          rw [Finset.mem_range]
          omega
        have hpar : (n - 6) % 2 = n % 2 := by omega
        obtain ⟨q, hq, hqeq⟩ := hcover (n - 6) hd hpar
        have hnq : (n : ZMod q) = 0 := hnq_of q hq
        have hdn : ((n - 6 : ℕ) : ZMod q) = -(6 : ZMod q) := by
          rw [Nat.cast_sub hn6, hnq, zero_sub]
          norm_num
        have h32 : (32 : ZMod q) = 0 := by
          have h := hqeq
          rw [hdn, hnq] at h
          have hsub : (-6 : ZMod q) ^ 2 - ((0 : ZMod q) ^ 2 + 4) = 0 :=
            sub_eq_zero.mpr h
          have heq : (-6 : ZMod q) ^ 2 - ((0 : ZMod q) ^ 2 + 4) = 32 := by ring
          rwa [heq] at hsub
        have hq32 : q ∣ 32 := zmod_zero_dvd h32
        have hq2 : q ∣ 2 := by
          have hpow : q ∣ 2 ^ 5 := by
            rwa [show 2 ^ 5 = 32 by norm_num]
          exact (hQ q hq).dvd_of_dvd_pow hpow
        have hqeq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq (hQ q hq) Nat.prime_two).mp hq2
        exact hodd q hq hqeq2
      · -- Case C: `3 ∉ Q`, choose `d = n - 4`.
        have hd : n - 4 ∈ Finset.range (n - 1) := by
          rw [Finset.mem_range]
          omega
        have hpar : (n - 4) % 2 = n % 2 := by omega
        obtain ⟨q, hq, hqeq⟩ := hcover (n - 4) hd hpar
        have hnq : (n : ZMod q) = 0 := hnq_of q hq
        have hdn : ((n - 4 : ℕ) : ZMod q) = -(4 : ZMod q) := by
          rw [Nat.cast_sub (by omega : 4 ≤ n), hnq, zero_sub]
          norm_num
        have h12 : (12 : ZMod q) = 0 := by
          have h := hqeq
          rw [hdn, hnq] at h
          have hsub : (-4 : ZMod q) ^ 2 - ((0 : ZMod q) ^ 2 + 4) = 0 :=
            sub_eq_zero.mpr h
          have heq : (-4 : ZMod q) ^ 2 - ((0 : ZMod q) ^ 2 + 4) = 12 := by ring
          rwa [heq] at hsub
        have hq12 : q ∣ 12 := zmod_zero_dvd h12
        have hq4or3 : q ∣ 4 ∨ q ∣ 3 := by
          have h' : q ∣ 4 * 3 := by simpa using hq12
          exact (hQ q hq).dvd_mul.mp h'
        rcases hq4or3 with hq4 | hq3
        · exact not_dvd_four hq hq4
        · have hqeq3 : q = 3 :=
            (Nat.prime_dvd_prime_iff_eq (hQ q hq) Nat.prime_three).mp hq3
          exact h3 (hqeq3 ▸ hq)
```

Notes: `n = 3, Q = {3}` shows `4 ≤ n` is necessary even with all `q` odd; the case split
(`2M ≤ n`, `M ≤ n - 1`, `M = n ∧ 3 ∉ Q`, `M = n ∧ 3 ∈ Q`) picks `d = n - 2M`, `2M - n`,
`n - 4`, `n - 6` respectively, turning the cover congruence into `4 = 0`, `12 = 0`, or
`32 = 0` in `ZMod q`. The earlier attempt integrated a *different* true statement in
`ProofGen/A109905/Covering.lean`, `prod_covering_gt` (`n / 2 < Q.prod id`); it is valid but
weaker in a different direction and is not a substitute for the lcm barrier.

## Item 4 (new, PROVED)

Shared core over any commutative domain of characteristic zero, then the two requested
statements (file `Item4.lean`, namespace `Item4`):

```lean
private lemma natDegree_eq_zero_of_sq_add_four {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {g q : Polynomial R} (h : g ^ 2 + 4 = q ^ 2) : g.natDegree = 0 := by
  have h4 : (q - g) * (q + g) = (4 : Polynomial R) := by linear_combination -h
  have h4ne : (4 : Polynomial R) ≠ 0 := by
    rw [← Polynomial.C_ofNat 4]
    exact Polynomial.C_ne_zero.mpr (by norm_num)
  have hqg : q - g ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h4; exact h4ne h4.symm
  have hqg' : q + g ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h4; exact h4ne h4.symm
  have hdeg : (q - g).natDegree + (q + g).natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hqg hqg'
    rw [h4, Polynomial.natDegree_ofNat] at hmul
    exact hmul.symm
  have h1 : (q - g).natDegree = 0 := by omega
  have h2 : (q + g).natDegree = 0 := by omega
  have hsub := Polynomial.natDegree_sub_le (q + g) (q - g)
  rw [h1, h2, max_self] at hsub
  have h2g : (2 : Polynomial R) * g = (q + g) - (q - g) := by ring
  rw [← h2g] at hsub
  rw [← Polynomial.C_ofNat 2] at hsub
  rw [Polynomial.natDegree_C_mul (by norm_num : (2 : R) ≠ 0)] at hsub
  omega

private lemma int_eq_zero_of_sq_add_four {c s : ℤ} (h : c ^ 2 + 4 = s ^ 2) : c = 0 := by
  have hfac : (s - c) * (s + c) = 4 := by nlinarith
  have hEvenProd : Even ((s - c) * (s + c)) := by rw [hfac]; exact ⟨2, by norm_num⟩
  have hEvenDiff : Even (s - c) := by
    by_contra hne
    rw [Int.not_even_iff_odd] at hne
    have hOddSum : Odd (s + c) := by
      have hsplit : s + c = (s - c) + 2 * c := by ring
      rw [hsplit]; exact hne.add_even (even_two_mul c)
    have hOddProd : Odd ((s - c) * (s + c)) := hne.mul hOddSum
    exact (Int.not_even_iff_odd.mpr hOddProd) hEvenProd
  obtain ⟨a, ha⟩ := even_iff_exists_two_mul.mp hEvenDiff
  have hspc : s + c = 2 * (a + c) := by omega
  have hab : a * (a + c) = 1 := by
    have h' := hfac; rw [ha, hspc] at h'; nlinarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem sq_add_four_poly_natDegree_zero (g q : Polynomial ℚ) (h : g ^ 2 + 4 = q ^ 2) :
    g.natDegree = 0 := natDegree_eq_zero_of_sq_add_four h

theorem sq_add_four_poly_int_eq_zero (g q : Polynomial ℤ) (h : g ^ 2 + 4 = q ^ 2) :
    g = 0 := by
  have hgdeg : g.natDegree = 0 := natDegree_eq_zero_of_sq_add_four h
  have hgC : g = C (g.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hgdeg
  have hcs : (g.coeff 0) ^ 2 + 4 = (Polynomial.eval (0 : ℤ) q) ^ 2 := by
    have h' : g * g + 4 = q * q := by simpa only [pow_two] using h
    have hev := congrArg (Polynomial.eval (0 : ℤ)) h'
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat,
      hgC, Polynomial.eval_C] at hev
    simpa only [pow_two] using hev
  have hc0 : g.coeff 0 = 0 := int_eq_zero_of_sq_add_four hcs
  rw [hgC, hc0, Polynomial.C_0]
```

## Item 1 edge cases `n = 0, 1, 2`

Machine-checked (`EdgeCases.lean`, exit 0): the shifted-factorization side is empty for
`n = 0` and `n = 1` (`u ≥ 1` with `u + v = n` contradicts `u ≤ v`), has the witness
`(p, u, v) = (2, 1, 1)` for `n = 2`, matching `a 0 = a 1 = 0`, `a 2 = 2`.

## Commands and exits (exact)

| Command | Exit |
|---|---|
| `lake build ProofGen.A109905.Main` | 0 (5915 jobs; only pre-existing copyright-header style warnings) |
| `lake env lean ...\Item1.lean` / `Item2.lean` / `Item5.lean` / `Item6.lean` | 0 each |
| `lake env lean ...\EdgeCases.lean` | 0 |
| `lake env lean ...\Counterexamples.lean` (three `decide` counterexample theorems) | 0 |
| `lake env lean ...\Item3.lean` (`lcm_covering_gt` corrected) | 0 |
| `lake env lean ...\Item4.lean` (two polynomial theorems) | 0 |
| `math_marker_scan ProofGen/A109905` | 2 hits, both prose comments; no code markers |

`#print axioms` (all: `[propext, Classical.choice, Quot.sound]`, nothing else):
`a_pos_iff_exists_shifted_prime_factorization`, `P_add_mul_sub_eq`,
`dvd_sub_or_add_of_dvd_two_P`, `not_dvd_two_P_of_ge_n`,
`a_pos_of_four_mul_sub_fifteen_prime`, `P_two_mul_three_pow_six_mul`,
`five_not_dvd_P_two_mul_three_pow_of_even_b`,
`a_eq_zero_iff_forall_exists_prime_dvd_le`, `prod_covering_gt`,
`lcm_covering_gt`, `sq_add_four_poly_natDegree_zero`, `sq_add_four_poly_int_eq_zero`.

## Honest labelling

Nothing in this report resolves the OEIS A109905 conjecture or asserts infinitude of zeros;
all results are reusable lemmas, exact characterizations, or covering barriers, with their
hypotheses explicit. The item-3 counterexamples were first found computationally, then
*kernel-checked* in Lean, so they are proofs, not merely evidence.

---
Summary (3 lines):
1. Assignments 1, 2, 5, 6a/6b/6c were already integrated in the working tree and are independently re-verified: A109905 subtree builds (exit 0) with only standard axioms.
2. Assignment 3 as stated is false (`n = 4, Q = {2}` etc., kernel-checked counterexamples); the corrected `lcm_covering_gt` (all `q` odd, `n ≥ 4`) is newly proved.
3. Assignment 4 is newly proved: both polynomial degree/zero theorems, via a shared domain/char-zero lemma plus a parity argument over ℤ.
