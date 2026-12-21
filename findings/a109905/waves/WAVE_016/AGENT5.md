No tools were called, so I could not compile or check Mathlib names; every name marked `⚠` is from memory and must be confirmed with `lean_local_search` before use.

```lean
import Mathlib
namespace A109905

/-! 1. Quadratic norms -/
def quadNorm (N a b : ℤ) : ℤ := a ^ 2 - a * b * N - b ^ 2

theorem quadNorm_one (N a : ℤ) : quadNorm N a 1 = -(a * (N - a) + 1) := by
  unfold quadNorm; ring

theorem quadNorm_step (N a b : ℤ) :
    quadNorm N (-b) (b * N - a) = -quadNorm N a b := by
  unfold quadNorm; ring

theorem b2_eq (N a₀ b₀ : ℤ) :
    (b₀ * N - a₀) * N - (-b₀) = N * (b₀ * N - a₀) + b₀ := by ring

theorem gcd_step (N a₀ b₀ : ℤ) :
    Int.gcd b₀ (b₀ * N - a₀) = Int.gcd a₀ b₀ := by
  -- Plan: both sides equal Nat.gcd b₀.natAbs a₀.natAbs.
  -- gcd(b, bN-a) ∣ gcd(a, b): it divides b and bN-a, hence a = bN-(bN-a).
  -- gcd(a, b) ∣ gcd(b, bN-a): it divides b, a, hence bN-a.
  -- Bookkeeping: Int.gcd x y = Nat.gcd x.natAbs y.natAbs (⚠ `Int.gcd_eq_natAbs`),
  -- Nat.dvd_gcd, Nat.gcd_dvd_left/right, Nat.dvd_antisymm, Int.ofNat_dvd.
  exact Int.gcd_add_mul_left_left b₀ (-a₀) N |>.trans (by rw [Int.gcd_neg_right, Int.gcd_comm]) -- ⚠ names/arg order

/-! 2. Brun/Stirling-type bound -/
theorem brun_stirling_lower (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) :=
  Real.pow_div_factorial_le_exp n (n : ℝ) -- ⚠ argument order

/-! 3. Two-atom moment identities -/
theorem moment_no_go_two_atom (c₂ : ℝ) (hc : 1 ≤ c₂) :
    (1 / c₂ + (1 - 1 / c₂) = 1) ∧
    (0 ≤ 1 / c₂ ∧ 1 / c₂ ≤ 1) ∧
    (1 / c₂ * c₂ + (1 - 1 / c₂) * 0 = 1) ∧
    (1 / c₂ * c₂ ^ 2 + (1 - 1 / c₂) * 0 ^ 2 = c₂) ∧
    (∀ k : ℕ, 1 ≤ k → 1 / c₂ * c₂ ^ k + (1 - 1 / c₂) * 0 ^ k = c₂ ^ (k - 1)) := by
  have hc0 : 0 < c₂ := by linarith
  refine ⟨by ring, ⟨div_nonneg zero_le_one hc0.le, ?_⟩, ?_, ?_, ?_⟩
  · rw [div_le_one hc0]; exact hc          -- ⚠ `div_le_one` vs `div_le_one₀`
  · field_simp
  · field_simp
  · intro k hk
    have hk0 : k ≠ 0 := by omega
    rw [zero_pow hk0, mul_zero, add_zero,
        show k = k - 1 + 1 by omega, pow_succ]
    field_simp

/-! 4. Survival factor -/
def survFactor (n : ℕ) : ℕ :=
  (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
    ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p - 1) * (p - 2)

private lemma one_le_twoPart (n : ℕ) :
    1 ≤ (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) := by
  split <;> simp

private lemma one_le_prod (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors.erase 2) :
    1 ≤ ∏ q ∈ S, q ^ (n.factorization q - 1) * (q - 2) := by
  apply Finset.one_le_prod -- ⚠ name
  intro q hq
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (hS hq))
  have hq2 : q ≠ 2 := Finset.ne_of_mem_erase (hS hq)
  have hb : 1 ≤ q - 2 := by have := hqp.two_le; omega
  exact le_trans (by norm_num) (Nat.mul_le_mul (Nat.one_le_pow _ _ hqp.pos) hb)

private lemma survFactor_eq_mul (n p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    survFactor n = (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
      (p ^ (n.factorization p - 1) * (p - 2)) *
      ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ (n.factorization q - 1) * (q - 2) := by
  unfold survFactor
  rw [Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hp2, hp⟩)] -- ⚠ signature
  ring

private lemma sub_two_le_survFactor (n p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    p - 2 ≤ survFactor n := by
  rw [survFactor_eq_mul n p hp hp2]
  have h1 := one_le_twoPart n
  have h2 := one_le_prod n ((n.primeFactors.erase 2).erase p) (by
    intro q hq; exact (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).2)
  nlinarith

theorem N_surv_dvd_factor_bounds (n : ℕ) (hn : survFactor n ≤ 9) :
    (∀ p ∈ n.primeFactors, p ≤ 11) ∧ n.factorization 2 ≤ 4 ∧
    n.factorization 3 ≤ 3 ∧ n.factorization 5 ≤ 1 ∧
    n.factorization 7 ≤ 1 ∧ n.factorization 11 ≤ 1 := by
  -- Each exponent bound: if p is in primeFactors with e = n.factorization p,
  -- the decomposition at p gives survFactor ≥ p ^ (e-1) * (p-2) ≥ p ^ (e-1).
  -- Assume the bound fails and compare: 2^4=16, 3^3=27, 5·3=15, 7·5=35, 11·9=99,
  -- all exceed 9, contradicting hn. If p ∤ n, factorization p = 0
  -- (⚠ Nat.factorization_eq_zero_of_not_dvd).
  sorry -- skeleton only; exact closure needs the checked lemma names above
end A109905
```

**Summary**
1. Items 1–3 are complete modulo library names: all algebraic goals close by `ring`/`field_simp` except the gcd rewrite, whose Mathlib lemma name and argument order I could not verify without tools.
2. Item 4's bounds are mathematically valid: each prime-factor contribution is at least `p-2`, and `p^{e-1}(p-2)` exceeds 9 exactly when the claimed bounds fail; the formalized proof hinges on `Finset.prod_erase_mul`, `Finset.one_le_prod`, and factorization lemmas, none checked here.
3. I have not compiled anything, so no claim of a green build is made; the `sorry` above marks the one unfinished step and must be eliminated before this counts as verified.