module

public import ProofGen.Erdos479.Phase237OrbitWithin
public import ProofGen.Erdos479.Phase228Discover2
public import ProofGen.Erdos479.Phase221DyadicCS
public import ProofGen.Erdos479.Phase169AvgCheb

/-!
# Erdős Problem 479: Phase 259 --- the sharp orbit-only interface at `(log X)³`

Implementation of rank-1 item **I1** of `research/wave16/WALL_kummer_R2.md` §2.

The orbit machinery of Phases 235/237 splits the per-level signed deviation
`kummerSignedDev220` into an `a = k` piece and an `a = 4` piece
(`signedDev221SC`), each bounded by the square root of its orbit aggregate
(`kSignedPiece_le_sqrt_orbitWeighted237`,
`fourSignedPiece_le_sqrt_orbitWeightedFour237`).  This file introduces the
summed **orbit pair** `orbitPairSum237` and the ε-form of its bound exactly at
the `(log X)³` boundary,

`OrbitPairLittleOThree237 k : ∀ ε > 0, eventually ∑_ℓ (OW_k + OW_4) ≤ ε·X√X/(log X)³`,

which is the weakest orbit-only interface that still implies the geometric
little-o signed remainder `KummerSignedRemainderGeo228 k`.

* §1: `orbitPairSum237`, `OrbitPairLittleOThree237`, `OrbitPairLogFour237`.
* §2: `sqrt_add_sqrt_le_sqrt_two_mul_add259` (`√a + √b ≤ √(2(a+b))`) and
  `orbit_arith_littleOThree237` (`√(card·sum) ≤ √(2ε)·X/logX` from
  `card ≤ 2√X·logX` and `sum ≤ ε·X√X/(logX)³`).
* §3: `sum_kummerSignedDev220_le_of_orbitPair259` --- the per-`X` chain
  (split, orbit-within bounds, Cauchy–Schwarz over levels).
* §4: `kummerSignedRemainderGeo228_of_orbitPairLittleOThree237` (alias
  `geo228_of_orbitPairLittleOThree259`) --- the interface implies `Geo228`.
* §5: the correct implication directions between the log-power pairs and
  the ε-form: `OrbitPairLogFour237` and the in-tree log⁵ pair imply
  `OrbitPairLittleOThree237` (the converse is false: the ε-form at `log³`
  is strictly weaker than a fixed constant at `log⁵`).

Erdős 479 remains **OPEN**: no infinitude of `A k` is claimed, and the orbit
interface itself is a named open input (not proved here).
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. The orbit pair and the sharp interface -/

/-- The summed orbit pair used by the sharp interface: over the prime levels
`3 ≤ ℓ ≤ √X·log X`, the sum of the `a = k` orbit aggregate
(`orbitWeighted237` at `powResidueVal169`, exceptions `Ek'`) and the `a = 4`
orbit aggregate (`orbitWeightedFour237`). -/
noncomputable def orbitPairSum237 (X : ℕ) (k : ℤ) : ℝ :=
  ∑ ℓ ∈ levelRange169 X,
    (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) + orbitWeightedFour237 X ℓ k)

/-- **Sharp orbit-only interface:** the orbit pair is `o(X√X/(log X)³)` in
ε-form.  Implied by the wave-15 pair at `(log X)^4`
(`orbitPairLittleOThree237_of_orbitPairLogFour237`); still implies
`KummerSignedRemainderGeo228` (`kummerSignedRemainderGeo228_of_orbitPairLittleOThree237`). -/
def OrbitPairLittleOThree237 (k : ℤ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
    orbitPairSum237 X k ≤
      ε * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3

/-- Wave-15 pair at exponent 4: a fixed constant bound at `(log X)^4`
(the `ψ = log X` member of the general `log³·ψ` family). -/
def OrbitPairLogFour237 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    orbitPairSum237 X k ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 4

/-- `orbitPairSum237` is a sum of nonnegative summands. -/
theorem orbitPairSum237_nonneg (X : ℕ) (k : ℤ) : 0 ≤ orbitPairSum237 X k := by
  unfold orbitPairSum237
  exact Finset.sum_nonneg fun ℓ _ =>
    add_nonneg (orbitWeighted237_nonneg _ _ _ _ _) (orbitWeightedFour237_nonneg _ _ _)

/-! ## 2. The square-root arithmetic -/

/-- **Sum of square roots:** `√a + √b ≤ √(2(a+b))` for `a, b ≥ 0`
(from `(√a + √b)² = a + b + 2√a√b` and `2√a√b ≤ a + b`). -/
theorem sqrt_add_sqrt_le_sqrt_two_mul_add259 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt a + Real.sqrt b ≤ Real.sqrt (2 * (a + b)) := by
  have ha' : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hb' : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have h2ab : 2 * (Real.sqrt a * Real.sqrt b) ≤ a + b := by
    nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b)]
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 ≤ 2 * (a + b) := by
    rw [add_sq, ha', hb']
    linarith
  calc Real.sqrt a + Real.sqrt b
      = Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (2 * (a + b)) := Real.sqrt_le_sqrt hsq

/-- **ε-form at exponent 3 (the arithmetic core of the interface).**  With
`cardR ≤ 2√X·logX` and `sumO ≤ ε·X√X/(logX)³`, the square-root product is
`√(2ε)·X/logX`, since `(2√X·logX)·(ε·X√X/(logX)³) = 2ε·X²/(logX)²`. -/
theorem orbit_arith_littleOThree237 {X ε cardR sumO : ℝ}
    (hε : 0 < ε) (hX : 0 ≤ X) (hlog1 : 1 ≤ Real.log X)
    (hcard : cardR ≤ 2 * (Real.sqrt X * Real.log X))
    (hsumnn : 0 ≤ sumO)
    (hsum : sumO ≤ ε * X * Real.sqrt X / (Real.log X) ^ 3) :
    Real.sqrt (cardR * sumO) ≤ Real.sqrt (2 * ε) * X / Real.log X := by
  have hLpos : (0 : ℝ) < Real.log X := by linarith
  have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX
  have hboundnn : (0 : ℝ) ≤ 2 * (Real.sqrt X * Real.log X) := by positivity
  have hprod : cardR * sumO ≤
      (2 * (Real.sqrt X * Real.log X)) * (ε * X * Real.sqrt X / (Real.log X) ^ 3) :=
    mul_le_mul hcard hsum hsumnn hboundnn
  have heq1 : (2 * (Real.sqrt X * Real.log X)) *
        (ε * X * Real.sqrt X / (Real.log X) ^ 3) =
      2 * ε * X ^ 2 / (Real.log X) ^ 2 := by
    calc (2 * (Real.sqrt X * Real.log X)) *
          (ε * X * Real.sqrt X / (Real.log X) ^ 3)
        = 2 * ε * X * (Real.sqrt X * Real.sqrt X) * Real.log X /
            (Real.log X) ^ 3 := by ring
      _ = 2 * ε * X * X * Real.log X / (Real.log X) ^ 3 := by rw [hsX]
      _ = 2 * ε * X ^ 2 / (Real.log X) ^ 2 := by
          rw [show (Real.log X) ^ 3 = (Real.log X) ^ 2 * Real.log X by ring,
            show 2 * ε * X * X * Real.log X = (2 * ε * X ^ 2) * Real.log X by ring]
          exact mul_div_mul_right _ _ hLpos.ne'
  have hsqrt_eq : Real.sqrt (2 * ε * X ^ 2 / (Real.log X) ^ 2) =
      Real.sqrt (2 * ε) * X / Real.log X := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hX,
      Real.sqrt_sq hLpos.le]
  calc Real.sqrt (cardR * sumO)
      ≤ Real.sqrt ((2 * (Real.sqrt X * Real.log X)) *
          (ε * X * Real.sqrt X / (Real.log X) ^ 3)) := Real.sqrt_le_sqrt hprod
    _ = Real.sqrt (2 * ε * X ^ 2 / (Real.log X) ^ 2) := by rw [heq1]
    _ = Real.sqrt (2 * ε) * X / Real.log X := hsqrt_eq

/-! ## 3. The per-`X` chain from the pair bound to the signed remainder -/

/-- **Per-`X` orbit chain (Phase 259):** if the orbit pair at `X` is at most
`ε·X√X/(log X)³` and `16 ≤ X`, then the summed canonical signed deviation over
`levelRange169 X` is at most `2√ε·X/log X`.

Per level: `signedDev221SC = fourSignedPiece + kSignedPiece` and each piece is
at most the square root of its orbit aggregate; `√a + √b ≤ √(2(a+b))`;
Cauchy–Schwarz over levels with `#levels ≤ 2√X·logX`; then
`orbit_arith_littleOThree237`. -/
theorem sum_kummerSignedDev220_le_of_orbitPair259 {k : ℤ} (hk : k ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {X : ℕ} (hX16 : 16 ≤ X)
    (hpair : orbitPairSum237 X k ≤
      ε * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) :
    (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k) ≤
      2 * Real.sqrt ε * ((X : ℝ) / Real.log (X : ℝ)) := by
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hcard : ((levelRange169 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) := card_levelRange169_le X hX16
  have hpairlevels : ∀ ℓ ∈ levelRange169 X,
      0 ≤ orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
        orbitWeightedFour237 X ℓ k := fun ℓ _ =>
    add_nonneg (orbitWeighted237_nonneg _ _ _ _ _) (orbitWeightedFour237_nonneg _ _ _)
  have hpairnn : 0 ≤ orbitPairSum237 X k := orbitPairSum237_nonneg X k
  -- Step 1: the canonical deviation is the split deviation.
  have hsum_eq : (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k) =
      ∑ ℓ ∈ levelRange169 X, signedDev221SC X ℓ k := by
    apply Finset.sum_congr rfl
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
    exact (signedDev221SC_eq_kummerSignedDev220 hℓp h3 hk X).symm
  -- Step 2: each split piece is bounded by the square root of its aggregate.
  have hstep1 : (∑ ℓ ∈ levelRange169 X, signedDev221SC X ℓ k) ≤
      ∑ ℓ ∈ levelRange169 X,
        (Real.sqrt (orbitWeightedFour237 X ℓ k) +
          Real.sqrt (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k))) := by
    apply Finset.sum_le_sum
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
    have h4 := fourSignedPiece_le_sqrt_orbitWeightedFour237 hℓp h3 hk X
    have hk' := kSignedPiece_le_sqrt_orbitWeighted237 hℓp h3 hk X
    simp only [signedDev221SC]
    linarith
  -- Step 3: `√a + √b ≤ √2·√(a+b)`.
  have hstep2 : (∑ ℓ ∈ levelRange169 X,
        (Real.sqrt (orbitWeightedFour237 X ℓ k) +
          Real.sqrt (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)))) ≤
      ∑ ℓ ∈ levelRange169 X, Real.sqrt 2 *
        Real.sqrt (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
          orbitWeightedFour237 X ℓ k) := by
    apply Finset.sum_le_sum
    intro ℓ _
    have h := sqrt_add_sqrt_le_sqrt_two_mul_add259
      (orbitWeightedFour237_nonneg X ℓ k)
      (orbitWeighted237_nonneg powResidueVal169 X ℓ k (Ek' ℓ k))
    calc Real.sqrt (orbitWeightedFour237 X ℓ k) +
          Real.sqrt (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k))
        ≤ Real.sqrt (2 * (orbitWeightedFour237 X ℓ k +
            orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k))) := h
      _ = Real.sqrt 2 *
            Real.sqrt (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
              orbitWeightedFour237 X ℓ k) := by
          rw [show 2 * (orbitWeightedFour237 X ℓ k +
                orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)) =
              2 * (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
                orbitWeightedFour237 X ℓ k) by ring,
            Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  -- Step 4: Cauchy–Schwarz over the level range.
  have hstep4 : (∑ ℓ ∈ levelRange169 X, Real.sqrt 2 *
        Real.sqrt (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
          orbitWeightedFour237 X ℓ k)) ≤
      Real.sqrt 2 * Real.sqrt (((levelRange169 X).card : ℝ) * orbitPairSum237 X k) := by
    have hcs := sum_sqrt_le_sqrt_card_mul221 (s := levelRange169 X)
      (f := fun ℓ => orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
        orbitWeightedFour237 X ℓ k) hpairlevels
    have hcs' : (∑ ℓ ∈ levelRange169 X,
          Real.sqrt (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
            orbitWeightedFour237 X ℓ k)) ≤
        Real.sqrt (((levelRange169 X).card : ℝ) * orbitPairSum237 X k) := by
      simpa only [orbitPairSum237] using hcs
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hcs' (Real.sqrt_nonneg 2)
  -- Step 5: the arithmetic lemma.
  have harith : Real.sqrt (((levelRange169 X).card : ℝ) * orbitPairSum237 X k) ≤
      Real.sqrt (2 * ε) * (X : ℝ) / Real.log (X : ℝ) :=
    orbit_arith_littleOThree237 hε (Nat.cast_nonneg X) hlog1 hcard hpairnn hpair
  have htwo : Real.sqrt 2 * Real.sqrt (2 * ε) = 2 * Real.sqrt ε := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : 2 * (2 * ε) = (2 * Real.sqrt ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hε.le]
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  calc (∑ ℓ ∈ levelRange169 X, kummerSignedDev220 X ℓ k)
      = ∑ ℓ ∈ levelRange169 X, signedDev221SC X ℓ k := hsum_eq
    _ ≤ ∑ ℓ ∈ levelRange169 X,
        (Real.sqrt (orbitWeightedFour237 X ℓ k) +
          Real.sqrt (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k))) := hstep1
    _ ≤ ∑ ℓ ∈ levelRange169 X, Real.sqrt 2 *
        Real.sqrt (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
          orbitWeightedFour237 X ℓ k) := hstep2
    _ ≤ Real.sqrt 2 * Real.sqrt (((levelRange169 X).card : ℝ) * orbitPairSum237 X k) :=
        hstep4
    _ ≤ Real.sqrt 2 * (Real.sqrt (2 * ε) * (X : ℝ) / Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left harith (Real.sqrt_nonneg 2)
    _ = 2 * Real.sqrt ε * ((X : ℝ) / Real.log (X : ℝ)) := by
        rw [← htwo]
        ring

/-! ## 4. The interface implies the geometric little-o remainder -/

/-- **I1: the sharp orbit interface implies `Geo228`.**  Take the interface's
`ε` as `(ε_Geo/2)²`, so that `2√ε = ε_Geo`; no geometric subsequence is needed
because the bound holds for all large `X` (choose `Y = max X₀ 16`, `R = 2`,
`j₀ = 0`). -/
theorem kummerSignedRemainderGeo228_of_orbitPairLittleOThree237 {k : ℤ} (hk : k ≠ 0)
    (h : OrbitPairLittleOThree237 k) :
    KummerSignedRemainderGeo228 k := by
  intro εg hεg
  have hε : (0 : ℝ) < (εg / 2) ^ 2 := by positivity
  obtain ⟨X₀, hb⟩ := h ((εg / 2) ^ 2) hε
  refine ⟨max X₀ 16, 2, 0,
    le_trans (by norm_num : 1 ≤ 16) (le_max_right _ _), le_refl 2, ?_⟩
  intro j _
  have hpow1 : 1 ≤ 2 ^ j := one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)
  have hX0 : X₀ ≤ max X₀ 16 * 2 ^ j := by
    calc X₀ ≤ max X₀ 16 := le_max_left _ _
      _ = max X₀ 16 * 1 := (mul_one _).symm
      _ ≤ max X₀ 16 * 2 ^ j := Nat.mul_le_mul_left _ hpow1
  have hX16 : 16 ≤ max X₀ 16 * 2 ^ j := by
    calc 16 ≤ max X₀ 16 := le_max_right _ _
      _ = max X₀ 16 * 1 := (mul_one _).symm
      _ ≤ max X₀ 16 * 2 ^ j := Nat.mul_le_mul_left _ hpow1
  have hbound := sum_kummerSignedDev220_le_of_orbitPair259 hk hε hX16 (hb _ hX0)
  have htwo : 2 * Real.sqrt ((εg / 2) ^ 2) = εg := by
    rw [Real.sqrt_sq (by positivity)]
    ring
  rwa [htwo] at hbound

/-- Alias of `kummerSignedRemainderGeo228_of_orbitPairLittleOThree237`
(the Phase 259 name used in the subagent brief). -/
theorem geo228_of_orbitPairLittleOThree259 {k : ℤ} (hk : k ≠ 0)
    (h : OrbitPairLittleOThree237 k) :
    KummerSignedRemainderGeo228 k :=
  kummerSignedRemainderGeo228_of_orbitPairLittleOThree237 hk h

/-! ## 5. The correct implication directions in the log-power family -/

/-- The wave-15 log⁴ pair is a special case of the sharp interface: for
`ε > 0` choose `X` with `log X ≥ C/ε`; then `C/(log X)⁴ ≤ ε/(log X)³`.
(The converse is false: the ε-form at `log³` is strictly weaker than a fixed
constant at `log⁵`, so no implication in that direction can be proved.) -/
theorem orbitPairLittleOThree237_of_orbitPairLogFour237 {k : ℤ}
    (h : OrbitPairLogFour237 k) : OrbitPairLittleOThree237 k := by
  obtain ⟨C, hC, X₀, hb⟩ := h
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := exists_forall_log_ge (max 1 (C / ε))
  refine ⟨max X₀ (max X₁ 16), fun X hX => ?_⟩
  have hX₀ : X₀ ≤ X := le_trans (le_max_left _ _) hX
  have hX₁' : X₁ ≤ X := by
    have h1 : X₁ ≤ max X₁ 16 := le_max_left _ _
    have h2 : max X₁ 16 ≤ max X₀ (max X₁ 16) := le_max_right _ _
    exact le_trans h1 (le_trans h2 hX)
  have hX16 : 16 ≤ X := by
    have h1 : 16 ≤ max X₁ 16 := le_max_right _ _
    have h2 : max X₁ 16 ≤ max X₀ (max X₁ 16) := le_max_right _ _
    exact le_trans h1 (le_trans h2 hX)
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hlogge : C / ε ≤ Real.log (X : ℝ) :=
    le_trans (le_max_right 1 (C / ε)) (hX₁ X hX₁')
  have hCX : C ≤ ε * Real.log (X : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlogge hε.le
    rwa [mul_comm ε (C / ε), div_mul_cancel₀ C hε.ne'] at hm
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hCL : C / (Real.log (X : ℝ)) ^ 4 ≤ ε / (Real.log (X : ℝ)) ^ 3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C * (Real.log (X : ℝ)) ^ 3
        ≤ (ε * Real.log (X : ℝ)) * (Real.log (X : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_right hCX (by positivity)
      _ = ε * (Real.log (X : ℝ)) ^ 4 := by ring
  calc orbitPairSum237 X k
      ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 4 := hb X hX₀
    _ = ((X : ℝ) * Real.sqrt (X : ℝ)) *
          (C / (Real.log (X : ℝ)) ^ 4) := by ring
    _ ≤ ((X : ℝ) * Real.sqrt (X : ℝ)) *
          (ε / (Real.log (X : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left hCL (by positivity)
    _ = ε * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by ring

/-- The in-tree log⁵ pair implies the sharp interface (this is the exact
relation between `OrbitKLogFive237`/`OrbitFourLogFive237` and
`OrbitPairLittleOThree237`; the direction in the brief is reversed, since a
fixed constant at `log⁵` is strictly stronger than the ε-form at `log³`). -/
theorem orbitPairLittleOThree237_of_orbitFive237 {k : ℤ}
    (hK : OrbitKLogFive237 k) (hF : OrbitFourLogFive237 k) :
    OrbitPairLittleOThree237 k := by
  obtain ⟨CK, hCK, XK, hbK⟩ := hK
  obtain ⟨CF, hCF, XF, hbF⟩ := hF
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := exists_forall_log_ge (max 1 ((CK + CF) / ε))
  refine ⟨max (max XK XF) (max X₁ 16), fun X hX => ?_⟩
  have hXK : XK ≤ X := by
    have h1 : XK ≤ max XK XF := le_max_left _ _
    have h2 : max XK XF ≤ max (max XK XF) (max X₁ 16) := le_max_left _ _
    exact le_trans h1 (le_trans h2 hX)
  have hXF : XF ≤ X := by
    have h1 : XF ≤ max XK XF := le_max_right _ _
    have h2 : max XK XF ≤ max (max XK XF) (max X₁ 16) := le_max_left _ _
    exact le_trans h1 (le_trans h2 hX)
  have hX₁' : X₁ ≤ X := by
    have h1 : X₁ ≤ max X₁ 16 := le_max_left _ _
    have h2 : max X₁ 16 ≤ max (max XK XF) (max X₁ 16) := le_max_right _ _
    exact le_trans h1 (le_trans h2 hX)
  have hX16 : 16 ≤ X := by
    have h1 : 16 ≤ max X₁ 16 := le_max_right _ _
    have h2 : max X₁ 16 ≤ max (max XK XF) (max X₁ 16) := le_max_right _ _
    exact le_trans h1 (le_trans h2 hX)
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hlogge : (CK + CF) / ε ≤ Real.log (X : ℝ) :=
    le_trans (le_max_right 1 ((CK + CF) / ε)) (hX₁ X hX₁')
  have hCsum : CK + CF ≤ ε * Real.log (X : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlogge hε.le
    rwa [mul_comm ε ((CK + CF) / ε), div_mul_cancel₀ (CK + CF) hε.ne'] at hm
  have hpair : orbitPairSum237 X k ≤
      (CK + CF) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by
    unfold orbitPairSum237
    calc (∑ ℓ ∈ levelRange169 X,
          (orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k) +
            orbitWeightedFour237 X ℓ k))
        = (∑ ℓ ∈ levelRange169 X,
              orbitWeighted237 powResidueVal169 X ℓ k (Ek' ℓ k)) +
            ∑ ℓ ∈ levelRange169 X, orbitWeightedFour237 X ℓ k :=
          Finset.sum_add_distrib
      _ ≤ CK * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 +
            CF * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 :=
          add_le_add (hbK X hXK) (hbF X hXF)
      _ = (CK + CF) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := by ring
  have hCL : (CK + CF) / (Real.log (X : ℝ)) ^ 2 ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hCsum, hlog1]
  calc orbitPairSum237 X k
      ≤ (CK + CF) * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 5 := hpair
    _ = ((CK + CF) / (Real.log (X : ℝ)) ^ 2) *
          ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) := by
        field_simp
    _ ≤ ε * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_right hCL (by positivity)
    _ = ε * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by ring

end ProofGen.Erdos479
