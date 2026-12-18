module

public import ProofGen.Erdos479.Phase252SignedThreshold
public import ProofGen.Erdos479.Phase129TailCount
public import ProofGen.Erdos479.Phase95SubfieldBridge

/-!
# Erdős Problem 479: Phase 267 — the dyadic layer cake for the signed wall at `k = 4`

Implementation of ideas 1 and 2 of `research/wave13/WALL_SIGNED4.md` §2.

The signed wall at `k = 4` is `WeakSignedEquidFour168 4 c` for some `c > 0`
(`SignedEquidPositive237 4`); it is reduced (Phase 251) to the per-prime
threshold `m_p = ω_p / φ(ord_p(4)) < 1`.  Both wave-13 ideas replace the
pointwise threshold by an *average* statement `main ≤ C · #adm`, which is
weaker than the tail and is what sieve-shaped inputs actually give.

## The dyadic layer cake (§1, idea 1)

For every `m ≥ 0` and `J` with `m < 2^J`,

`m ≤ 1 + ∑_{j<J} 2^j · 1_{m ≥ 2^j}`

(if `2^J ≤ m` every indicator below `J` is `1` and the sum is `2^J − 1 ≥ m`;
otherwise induct).  Since `m_p ≤ log_{p+1}(4^p + 4) ≤ 2p + 1 ≤ 2X + 1 < 2^(log₂X + 3)`
for `p ∈ admLeFour 4 X`, summing over admissible `p ≤ X` and exchanging the
finite sums gives the exact layer-cake inequality

`mainFour 4 X ≤ #adm + ∑_{j < log₂X + 3} 2^j · B_j(X)`,
`B_j(X) = #{p adm₄, p ≤ X : m_p ≥ 2^j}`

(`mainFour_four_le_card_add_dyadic267`).  No uniform cap on `m_p` is used:
the only pointwise cap in the tree diverges (`Phase252:1407–1468`).

## Summable per-scale densities (§2, exact reduction of idea 1)

If `B_j(X) ≤ δ_j · #adm X` for all `j` with `∑ 2^j δ_j < ∞`, then the layer
cake gives `main ≤ (1 + ∑' 2^j δ_j) · #adm`, i.e. the average condition `A`
(`mainFour_four_le_mul_card_of_sumDensity267`), and `A` gives the wall
because every admissible prime has a hit `ν_p ≥ 1` (`nuFour_four_pos251`):

`SignedEquidPositive237 4` (`signedEquidPositive237_four_of_sumDensity267`).

## What is *not* obtained (the exact gap)

The density hypothesis is an **average** bound and does not give the
**pointwise** tail `SignedFourTail252 P₀` (`m_p < 1` for every admissible
`p ≥ P₀`): a single prime may carry an arbitrarily large `m_p` and be paid for
at its own scale `j` as long as `δ_j · #adm ≥ 1` there.  The tail is stronger
than the wall and needs strictly more than the average.

The same gap separates `AvgOmega267` (average `ω`) from the tail: `AvgOmega267`
is only shown to give the average condition (`mainFour_four_le_mul_card_of_avgOmega267`)
and hence `SignedEquidPositive237 4` (`signedEquidPositive237_four_of_avgOmega267`).
The reduction `AvgOmega267 → SignedFourTail252` is **NOT reachable**: an
average bound `∑ ω_p ≤ C · #adm · log X` cannot exclude a single admissible
prime with `m_p ≥ 1`, which is precisely what the pointwise tail asserts.  The
delivered reduction is to `SignedEquidPositive237 4` only.  Erdős 479 remains
**OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. The dyadic layer cake -/

/-- The bad-set layer `B_j(X)`: admissible primes `p ≤ X` with `m_p ≥ 2^j`. -/
noncomputable def badCountFour267 (X j : ℕ) : ℕ :=
  ((admLeFour (4 : ℤ) X).filter fun p => (2 : ℝ) ^ j ≤ mainTermFour (4 : ℤ) p).card

/-- The finite geometric sum `∑_{j<J} 2^j = 2^J - 1` over `ℝ`. -/
theorem sum_range_two_pow (J : ℕ) :
    ∑ j ∈ Finset.range J, (2 : ℝ) ^ j = 2 ^ J - 1 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

/-- **Per-point dyadic layer cake.**  For `m < 2^J`:
`m ≤ 1 + ∑_{j<J} 2^j · 1_{m ≥ 2^j}`. -/
theorem self_le_one_add_sum_dyadic {m : ℝ} {J : ℕ}
    (hmJ : m < 2 ^ J) :
    m ≤ 1 + ∑ j ∈ Finset.range J,
      (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ m then 1 else 0) := by
  induction J with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    exact hmJ.le
  | succ J ih =>
    by_cases hlt : m < 2 ^ J
    · have h1 := ih hlt
      have h2 : ∑ j ∈ Finset.range J,
            (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ m then 1 else 0) ≤
          ∑ j ∈ Finset.range (J + 1),
            (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ m then 1 else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          exact Finset.mem_range.mpr
            (lt_trans (Finset.mem_range.mp hj) (Nat.lt_succ_self J))
        · intro j _ _
          exact mul_nonneg (by positivity) (by split <;> norm_num)
      linarith
    · have hge : (2 : ℝ) ^ J ≤ m := not_lt.mp hlt
      have hcongr : ∑ j ∈ Finset.range (J + 1),
            (2 : ℝ) ^ j * (if (2 : ℝ) ^ j ≤ m then 1 else 0) =
          ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j ≤ J := by
          have := Finset.mem_range.mp hj
          omega
        have hle : (2 : ℝ) ^ j ≤ m :=
          (pow_le_pow_right₀ (by norm_num) (by exact_mod_cast hj')).trans hge
        rw [ite_eq_left hle, mul_one]
      rw [hcongr, sum_range_two_pow]
      have h2 : (2 : ℝ) ^ (J + 1) = 2 ^ J * 2 := pow_succ _ _
      have hm : m < 2 ^ J * 2 := by rw [← h2]; exact hmJ
      linarith

/-- `log_{p+1}(4^p + 4) ≤ 2p + 1` for `p ≥ 1`: a crude size bound for the
Phase-168 log bound, `(p+1)^(2p+2) > 4^p + 4`. -/
theorem nat_log_four_pow_add_four_le267 {p : ℕ} (hp : 1 ≤ p) :
    Nat.log (p + 1) (4 ^ p + 4) ≤ 2 * p + 1 := by
  have hpos : 0 < 4 ^ p + 4 := by positivity
  have hlt : 4 ^ p + 4 < (p + 1) ^ (2 * p + 2) := by
    have h2le : (2 : ℕ) ≤ p + 1 := by omega
    have hmono : (2 : ℕ) ^ (2 * p + 2) ≤ (p + 1) ^ (2 * p + 2) :=
      Nat.pow_le_pow_left h2le _
    have hfour : (2 : ℕ) ^ (2 * p + 2) = 4 ^ (p + 1) := by
      rw [show 2 * p + 2 = 2 * (p + 1) by ring, pow_mul]
      norm_num
    have hsmall : (4 : ℕ) ^ p + 4 < 4 ^ (p + 1) := by
      have h1 : (4 : ℕ) ≤ 4 ^ p := by
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 4) hp
        simpa using this
      rw [pow_succ]
      nlinarith
    calc 4 ^ p + 4 < 4 ^ (p + 1) := hsmall
      _ = (2 : ℕ) ^ (2 * p + 2) := hfour.symm
      _ ≤ (p + 1) ^ (2 * p + 2) := hmono
  have h2 : Nat.log (p + 1) (4 ^ p + 4) < 2 * p + 2 :=
    Nat.log_lt_of_lt_pow hpos.ne' hlt
  omega

/-- **Uniform dyadic bound on `m_p`:** for `p ∈ admLeFour 4 X`,
`m_p < 2^(log₂X + 3)` (since `m_p ≤ 2p + 1 ≤ 2X + 1 < 2·(X+1) ≤ 2^(log₂X + 2) < 2^(log₂X + 3)`). -/
theorem mainTermFour_lt_dyadic267 {X p : ℕ} (hp : p ∈ admLeFour (4 : ℤ) X) :
    mainTermFour (4 : ℤ) p < (2 : ℝ) ^ (Nat.log 2 X + 3) := by
  have hpX : p ≤ X := (mem_admLeFour_iff.mp hp).1
  have hpadm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hp).2
  obtain ⟨hpprime, hp2⟩ := mem_admissibleFourPrimes_four237.mp hpadm
  have hp3 : 3 ≤ p := by have := hpprime.two_le; omega
  have hmle : mainTermFour (4 : ℤ) p ≤ (Nat.log (p + 1) (4 ^ p + 4) : ℝ) :=
    mainTermFour_four_le_log252 hpadm
  have hlog : Nat.log (p + 1) (4 ^ p + 4) ≤ 2 * p + 1 :=
    nat_log_four_pow_add_four_le267 (by omega)
  have hlt : 2 * X + 1 < 2 ^ (Nat.log 2 X + 3) := by
    have hX : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
    have hX1 : X + 1 ≤ 2 ^ (Nat.log 2 X + 1) := by omega
    have h1 : 2 * X + 1 ≤ 2 * (X + 1) := by omega
    have h2 : 2 * (X + 1) ≤ 2 * 2 ^ (Nat.log 2 X + 1) := Nat.mul_le_mul_left 2 hX1
    have h3 : 2 * 2 ^ (Nat.log 2 X + 1) = 2 ^ (Nat.log 2 X + 2) := by
      rw [show Nat.log 2 X + 2 = (Nat.log 2 X + 1) + 1 by ring, pow_succ]
      ring
    have h4 : 2 ^ (Nat.log 2 X + 2) < 2 ^ (Nat.log 2 X + 3) :=
      Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  calc mainTermFour (4 : ℤ) p ≤ (Nat.log (p + 1) (4 ^ p + 4) : ℝ) := hmle
    _ ≤ (2 * p + 1 : ℕ) := by exact_mod_cast hlog
    _ ≤ (2 * X + 1 : ℕ) := by exact_mod_cast (by omega : 2 * p + 1 ≤ 2 * X + 1)
    _ < (2 : ℝ) ^ (Nat.log 2 X + 3) := by exact_mod_cast hlt

/-- **The dyadic layer cake at `k = 4`:**
`mainFour 4 X ≤ #adm X + ∑_{j < log₂X + 3} 2^j · B_j(X)`. -/
theorem mainFour_four_le_card_add_dyadic267 (X : ℕ) :
    mainFour (4 : ℤ) X ≤
      ((admLeFour (4 : ℤ) X).card : ℝ) +
        ∑ j ∈ Finset.range (Nat.log 2 X + 3),
          (2 : ℝ) ^ j * (badCountFour267 X j : ℝ) := by
  have hpt : ∀ p ∈ admLeFour (4 : ℤ) X,
      mainTermFour (4 : ℤ) p ≤ 1 + ∑ j ∈ Finset.range (Nat.log 2 X + 3),
        (2 : ℝ) ^ j *
          (if (2 : ℝ) ^ j ≤ mainTermFour (4 : ℤ) p then 1 else 0) := by
    intro p hp
    exact self_le_one_add_sum_dyadic (mainTermFour_lt_dyadic267 hp)
  calc mainFour (4 : ℤ) X
      = ∑ p ∈ admLeFour (4 : ℤ) X, mainTermFour (4 : ℤ) p := rfl
    _ ≤ ∑ p ∈ admLeFour (4 : ℤ) X,
          (1 + ∑ j ∈ Finset.range (Nat.log 2 X + 3),
            (2 : ℝ) ^ j *
              (if (2 : ℝ) ^ j ≤ mainTermFour (4 : ℤ) p then 1 else 0)) :=
        Finset.sum_le_sum hpt
    _ = ((admLeFour (4 : ℤ) X).card : ℝ) +
          ∑ j ∈ Finset.range (Nat.log 2 X + 3),
            (2 : ℝ) ^ j * (badCountFour267 X j : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        · simp
        · apply Finset.sum_congr rfl
          intro j _
          rw [← Finset.mul_sum]
          congr 1
          unfold badCountFour267
          have hh : ((∑ i ∈ admLeFour (4 : ℤ) X,
                if (2 : ℝ) ^ j ≤ mainTermFour (4 : ℤ) i then (1 : ℕ) else 0 : ℕ) : ℝ) =
              ∑ i ∈ admLeFour (4 : ℤ) X,
                if (2 : ℝ) ^ j ≤ mainTermFour (4 : ℤ) i then (1 : ℝ) else 0 := by
            rw [Nat.cast_sum]
            exact Finset.sum_congr rfl fun i _ => by split <;> norm_num
          rw [← hh, Finset.card_filter]

/-! ## 2. Summable per-scale densities ⟹ the average condition ⟹ the wall -/

/-- **The dyadic density hypothesis** (wave-13 idea 1): at every scale `j` the
bad-set layer is at most `δ_j · #adm`, and `∑ 2^j δ_j` is summable.  The
uniform cap of wave 12 is the finite-support special case. -/
def SumDensity267 (δ : ℕ → ℝ) : Prop :=
  (∀ j, 0 ≤ δ j) ∧ Summable (fun j => (2 : ℝ) ^ j * δ j) ∧
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ j : ℕ,
      (badCountFour267 X j : ℝ) ≤ δ j * ((admLeFour (4 : ℤ) X).card : ℝ)

/-- **Summable density gives the average condition `A`:** if `B_j ≤ δ_j · #adm`
with `∑ 2^j δ_j < ∞`, then `main ≤ (1 + ∑' 2^j δ_j) · #adm` eventually. -/
theorem mainFour_four_le_mul_card_of_sumDensity267 {δ : ℕ → ℝ}
    (h : SumDensity267 δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      mainFour (4 : ℤ) X ≤ C * ((admLeFour (4 : ℤ) X).card : ℝ) := by
  obtain ⟨hδ, hsum, X₀, hX₀⟩ := h
  refine ⟨1 + ∑' j, (2 : ℝ) ^ j * δ j, ?_, X₀, fun X hX => ?_⟩
  · have h0 : 0 ≤ ∑' j, (2 : ℝ) ^ j * δ j :=
      tsum_nonneg fun j => mul_nonneg (by positivity) (hδ j)
    linarith
  · have hcard : (0 : ℝ) ≤ ((admLeFour (4 : ℤ) X).card : ℝ) := by positivity
    have hlayer := mainFour_four_le_card_add_dyadic267 X
    have hb : ∑ j ∈ Finset.range (Nat.log 2 X + 3),
          (2 : ℝ) ^ j * (badCountFour267 X j : ℝ) ≤
        ∑ j ∈ Finset.range (Nat.log 2 X + 3),
          (2 : ℝ) ^ j * (δ j * ((admLeFour (4 : ℤ) X).card : ℝ)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (hX₀ X hX j) (by positivity)
    have hb2 : ∑ j ∈ Finset.range (Nat.log 2 X + 3),
          (2 : ℝ) ^ j * (δ j * ((admLeFour (4 : ℤ) X).card : ℝ)) =
        (∑ j ∈ Finset.range (Nat.log 2 X + 3), (2 : ℝ) ^ j * δ j) *
          ((admLeFour (4 : ℤ) X).card : ℝ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hpart : ∑ j ∈ Finset.range (Nat.log 2 X + 3), (2 : ℝ) ^ j * δ j ≤
        ∑' j, (2 : ℝ) ^ j * δ j :=
      hsum.sum_le_tsum _ fun j _ => mul_nonneg (by positivity) (hδ j)
    have hstep : (∑ j ∈ Finset.range (Nat.log 2 X + 3), (2 : ℝ) ^ j * δ j) *
          ((admLeFour (4 : ℤ) X).card : ℝ) ≤
        (∑' j, (2 : ℝ) ^ j * δ j) * ((admLeFour (4 : ℤ) X).card : ℝ) :=
      mul_le_mul_of_nonneg_right hpart hcard
    have hmid : ((admLeFour (4 : ℤ) X).card : ℝ) +
          ∑ j ∈ Finset.range (Nat.log 2 X + 3),
            (2 : ℝ) ^ j * (badCountFour267 X j : ℝ) ≤
        ((admLeFour (4 : ℤ) X).card : ℝ) +
          (∑' j, (2 : ℝ) ^ j * δ j) * ((admLeFour (4 : ℤ) X).card : ℝ) :=
      add_le_add (le_refl _) (hb.trans (hb2.le.trans hstep))
    have : mainFour (4 : ℤ) X ≤
        ((admLeFour (4 : ℤ) X).card : ℝ) +
          (∑' j, (2 : ℝ) ^ j * δ j) * ((admLeFour (4 : ℤ) X).card : ℝ) :=
      hlayer.trans hmid
    calc mainFour (4 : ℤ) X
        ≤ ((admLeFour (4 : ℤ) X).card : ℝ) +
            (∑' j, (2 : ℝ) ^ j * δ j) * ((admLeFour (4 : ℤ) X).card : ℝ) := this
      _ = (1 + ∑' j, (2 : ℝ) ^ j * δ j) * ((admLeFour (4 : ℤ) X).card : ℝ) := by ring

/-- The admissible count is at most the hit mass: every admissible prime has
`ν_p ≥ 1` (Bang, `nuFour_four_pos251`). -/
theorem card_admLeFour_le_nuSumFour267 (X : ℕ) :
    ((admLeFour (4 : ℤ) X).card : ℝ) ≤ nuSumFour (4 : ℤ) X := by
  have hcard : ((admLeFour (4 : ℤ) X).card : ℝ) =
      ∑ p ∈ admLeFour (4 : ℤ) X, (1 : ℝ) := by simp
  rw [hcard]
  unfold nuSumFour
  refine Finset.sum_le_sum fun p hp => ?_
  have hadm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hp).2
  exact_mod_cast Nat.succ_le_of_lt (nuFour_four_pos251 hadm)

/-- **The average condition gives the wall:** if `main ≤ C · #adm` eventually
with `C > 0`, then `WeakSignedEquidFour168 4 C⁻¹` (since `#adm ≤ νSum`). -/
theorem weakSignedFour168_four_of_main_le_mul_card267 {C : ℝ} (hC : 0 < C)
    (h : ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      mainFour (4 : ℤ) X ≤ C * ((admLeFour (4 : ℤ) X).card : ℝ)) :
    WeakSignedEquidFour168 (4 : ℤ) C⁻¹ := by
  obtain ⟨X₀, hX⟩ := h
  refine ⟨X₀, fun X hX0 => ?_⟩
  have h1 : C⁻¹ * mainFour (4 : ℤ) X ≤
      C⁻¹ * (C * ((admLeFour (4 : ℤ) X).card : ℝ)) :=
    mul_le_mul_of_nonneg_left (hX X hX0) (by positivity)
  have h2 : C⁻¹ * (C * ((admLeFour (4 : ℤ) X).card : ℝ)) =
      ((admLeFour (4 : ℤ) X).card : ℝ) := by
    field_simp
  have h3 := card_admLeFour_le_nuSumFour267 X
  linarith

/-- **Summable dyadic density implies the positive-constant signed wall at
`k = 4`** (`SignedEquidPositive237 4`).  This is the exact reduction of
wave-13 idea 1: density is an average statement and yields the wall, not the
pointwise tail. -/
theorem signedEquidPositive237_four_of_sumDensity267 {δ : ℕ → ℝ}
    (h : SumDensity267 δ) : SignedEquidPositive237 (4 : ℤ) := by
  obtain ⟨C, hC, hbound⟩ := mainFour_four_le_mul_card_of_sumDensity267 h
  exact signedEquidPositive237_of_weak (inv_pos.mpr hC)
    (weakSignedFour168_four_of_main_le_mul_card267 hC hbound)

/-! ## 3. The order dichotomy: `φ(ord_p(4)) ≤ Y ⟹ p ≤ 5^Y`

`p ∣ Φ_d(4)` with `d = ord_p(4)` (Phase 129 A1), `|Φ_d(4)| ≤ 5^{φ(d)}` (A2),
`Φ_d(4) ≠ 0` (A2′).  Hence `φ(d) ≤ Y` bounds `p` by `5^Y` *absolutely*, not just
in density: small-`φ` primes are a bounded set. -/

/-- **Order dichotomy**: for admissible `p`, `φ(ord_p(4)) ≤ Y` forces `p ≤ 5^Y`. -/
theorem le_five_pow_of_totient_ordFour_le267 {p Y : ℕ}
    (hp : p ∈ admissibleFourPrimes (4 : ℤ)) (h : Nat.totient (ordFour p) ≤ Y) :
    p ≤ 5 ^ Y := by
  have hpprime : p.Prime := (mem_admissibleFourPrimes_four237.mp hp).1
  have hd : 0 < ordFour p := ordFour_pos_of_mem_admFour hp
  have hord : orderOf ((4 : ℤ) : ZMod p) = ordFour p := by
    rw [ordFour]
    congr 1
    norm_num
  have hdvd : p ∣ ((Polynomial.cyclotomic (ordFour p) ℤ).eval (4 : ℤ)).natAbs :=
    prime_dvd_natAbs_cyclotomic_eval_of_orderOf_eq hpprime hd hord
  have hle : ((Polynomial.cyclotomic (ordFour p) ℤ).eval (4 : ℤ)).natAbs ≤
      5 ^ Nat.totient (ordFour p) := by
    have h2 := natAbs_cyclotomic_eval_le_of_two_le (a := (4 : ℤ)) (by norm_num) (ordFour p)
    simpa using h2
  have hne : ((Polynomial.cyclotomic (ordFour p) ℤ).eval (4 : ℤ)).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (cyclotomic_eval_ne_zero_of_two_le (a := (4 : ℤ)) (by norm_num) hd)
  calc p ≤ ((Polynomial.cyclotomic (ordFour p) ℤ).eval (4 : ℤ)).natAbs :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
    _ ≤ 5 ^ Nat.totient (ordFour p) := hle
    _ ≤ 5 ^ Y := Nat.pow_le_pow_right (by norm_num) h

/-- **`AvgOmega`** (wave-13 idea 2): the average of `ω_p` over admissible
`p ≤ X` is at most `C · #adm · log X`.  This is the classic average-`ω` form a
sieve is expected to give; it is an open input, not proved here. -/
def AvgOmega267 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    (∑ p ∈ admLeFour (4 : ℤ) X, (omegaFour (4 : ℤ) p : ℝ)) ≤
      C * ((admLeFour (4 : ℤ) X).card : ℝ) * Real.log X

/-- **Split at scale `Y`** (`Y ≥ 1`): the main term is at most the small-`φ`
mass plus `1/Y` times the total `ω`-mass.

Small part: `φ_p ≤ Y` forces `p ≤ 5^Y` (dichotomy), there are at most `5^Y+1`
such primes, and each has `m_p ≤ 2p+1 ≤ 2·5^Y+1`.  Large part:
`m_p = ω_p/φ_p ≤ ω_p/Y`. -/
theorem mainFour_four_le_small_add_omega267 {Y X : ℕ} (hY : 1 ≤ Y) :
    mainFour (4 : ℤ) X ≤
      ((5 : ℝ) ^ Y + 1) * (2 * (5 : ℝ) ^ Y + 1) +
        (1 / (Y : ℝ)) * ∑ p ∈ admLeFour (4 : ℤ) X, (omegaFour (4 : ℤ) p : ℝ) := by
  have hsplit : mainFour (4 : ℤ) X =
      ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => Nat.totient (ordFour p) ≤ Y),
          mainTermFour (4 : ℤ) p +
        ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => ¬ Nat.totient (ordFour p) ≤ Y),
          mainTermFour (4 : ℤ) p := by
    rw [Finset.sum_filter_add_sum_filter_not]
    rfl
  have hS : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => Nat.totient (ordFour p) ≤ Y),
        mainTermFour (4 : ℤ) p ≤
      ((5 : ℝ) ^ Y + 1) * (2 * (5 : ℝ) ^ Y + 1) := by
    have hle1 : ∀ p ∈ (admLeFour (4 : ℤ) X).filter
          (fun p => Nat.totient (ordFour p) ≤ Y),
        mainTermFour (4 : ℤ) p ≤ 2 * (5 : ℝ) ^ Y + 1 := by
      intro p hp
      obtain ⟨hpX, hpφ⟩ := Finset.mem_filter.mp hp
      have hadm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hpX).2
      have hp5 : p ≤ 5 ^ Y := le_five_pow_of_totient_ordFour_le267 hadm hpφ
      have h1 : mainTermFour (4 : ℤ) p ≤ (Nat.log (p + 1) (4 ^ p + 4) : ℝ) :=
        mainTermFour_four_le_log252 hadm
      have hp1 : 1 ≤ p := by
        have := (mem_admissibleFourPrimes_four237.mp hadm).1.two_le
        omega
      have h2 : Nat.log (p + 1) (4 ^ p + 4) ≤ 2 * p + 1 :=
        nat_log_four_pow_add_four_le267 hp1
      have h3 : (2 * p + 1 : ℕ) ≤ 2 * 5 ^ Y + 1 := by omega
      calc mainTermFour (4 : ℤ) p ≤ (Nat.log (p + 1) (4 ^ p + 4) : ℝ) := h1
        _ ≤ (2 * p + 1 : ℕ) := by exact_mod_cast h2
        _ ≤ (2 * 5 ^ Y + 1 : ℕ) := by exact_mod_cast h3
        _ = 2 * (5 : ℝ) ^ Y + 1 := by push_cast; ring
    have hcard : (((admLeFour (4 : ℤ) X).filter
          (fun p => Nat.totient (ordFour p) ≤ Y)).card : ℝ) ≤ (5 : ℝ) ^ Y + 1 := by
      have hsub : (admLeFour (4 : ℤ) X).filter
            (fun p => Nat.totient (ordFour p) ≤ Y) ⊆ Finset.range (5 ^ Y + 1) := by
        intro p hp
        obtain ⟨hpX, hpφ⟩ := Finset.mem_filter.mp hp
        rw [Finset.mem_range]
        have := le_five_pow_of_totient_ordFour_le267 (mem_admLeFour_iff.mp hpX).2 hpφ
        omega
      calc (((admLeFour (4 : ℤ) X).filter
              (fun p => Nat.totient (ordFour p) ≤ Y)).card : ℝ)
          ≤ ((Finset.range (5 ^ Y + 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        _ = (5 : ℝ) ^ Y + 1 := by rw [Finset.card_range]; push_cast; ring
    calc ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => Nat.totient (ordFour p) ≤ Y),
          mainTermFour (4 : ℤ) p
        ≤ ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => Nat.totient (ordFour p) ≤ Y),
            (2 * (5 : ℝ) ^ Y + 1) := Finset.sum_le_sum hle1
      _ = (((admLeFour (4 : ℤ) X).filter
              (fun p => Nat.totient (ordFour p) ≤ Y)).card : ℝ) * (2 * (5 : ℝ) ^ Y + 1) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((5 : ℝ) ^ Y + 1) * (2 * (5 : ℝ) ^ Y + 1) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
  have hL : ∑ p ∈ (admLeFour (4 : ℤ) X).filter (fun p => ¬ Nat.totient (ordFour p) ≤ Y),
        mainTermFour (4 : ℤ) p ≤
      (1 / (Y : ℝ)) * ∑ p ∈ admLeFour (4 : ℤ) X, (omegaFour (4 : ℤ) p : ℝ) := by
    have hle2 : ∀ p ∈ (admLeFour (4 : ℤ) X).filter
          (fun p => ¬ Nat.totient (ordFour p) ≤ Y),
        mainTermFour (4 : ℤ) p ≤ (1 / (Y : ℝ)) * (omegaFour (4 : ℤ) p : ℝ) := by
      intro p hp
      obtain ⟨hpX, hpφ⟩ := Finset.mem_filter.mp hp
      have hadm : p ∈ admissibleFourPrimes (4 : ℤ) := (mem_admLeFour_iff.mp hpX).2
      have hφpos : 0 < Nat.totient (ordFour p) :=
        Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hadm)
      have hYφ : Y ≤ Nat.totient (ordFour p) := by omega
      have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
      have hrec : (1 : ℝ) / (Nat.totient (ordFour p) : ℝ) ≤ 1 / (Y : ℝ) :=
        one_div_le_one_div_of_le hYpos (by exact_mod_cast hYφ)
      have hω : (0 : ℝ) ≤ (omegaFour (4 : ℤ) p : ℝ) := by positivity
      calc mainTermFour (4 : ℤ) p
          = (omegaFour (4 : ℤ) p : ℝ) * (1 / (Nat.totient (ordFour p) : ℝ)) := by
            unfold mainTermFour; rw [div_eq_mul_one_div]
        _ ≤ (omegaFour (4 : ℤ) p : ℝ) * (1 / (Y : ℝ)) :=
            mul_le_mul_of_nonneg_left hrec hω
        _ = (1 / (Y : ℝ)) * (omegaFour (4 : ℤ) p : ℝ) := by ring
    calc ∑ p ∈ (admLeFour (4 : ℤ) X).filter
            (fun p => ¬ Nat.totient (ordFour p) ≤ Y), mainTermFour (4 : ℤ) p
        ≤ ∑ p ∈ (admLeFour (4 : ℤ) X).filter
            (fun p => ¬ Nat.totient (ordFour p) ≤ Y), (1 / (Y : ℝ)) * (omegaFour (4 : ℤ) p : ℝ) :=
          Finset.sum_le_sum hle2
      _ = (1 / (Y : ℝ)) * ∑ p ∈ (admLeFour (4 : ℤ) X).filter
            (fun p => ¬ Nat.totient (ordFour p) ≤ Y), (omegaFour (4 : ℤ) p : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ (1 / (Y : ℝ)) * ∑ p ∈ admLeFour (4 : ℤ) X, (omegaFour (4 : ℤ) p : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
  linarith [hsplit, hS, hL]

/-! ## 4. The prime supply and the `25^Y` domination

`π X ≥ X/(2 log X)` (`exists_forall_primeCounting_ge`, Phase 95) and every odd
prime is admissible at `k = 4`, so `#adm X ≥ π X − 1 ≫ X/log X`.  Combined with
`log^3 X ≤ X/64` (`eventually_log_cube_le`) this dominates `25^Y` at
`Y = log₅X/3`, since `(25^Y)^3 = (5^{3Y})^2 ≤ X^2`. -/

/-- `π X ≤ #adm X + 1`: every prime `≤ X` except `2` is admissible at `k = 4`. -/
theorem primeCounting_le_card_adm_add_one267 (X : ℕ) :
    Nat.primeCounting X ≤ (admLeFour (4 : ℤ) X).card + 1 := by
  have hsub : Nat.primesLE X ⊆ insert 2 (admLeFour (4 : ℤ) X) := by
    intro p hp
    rw [Nat.mem_primesLE] at hp
    obtain ⟨hpX, hpprime⟩ := hp
    rcases eq_or_ne p 2 with rfl | hne
    · exact Finset.mem_insert_self _ _
    · have hp2 : 2 < p := by have := hpprime.two_le; omega
      exact Finset.mem_insert_of_mem (mem_admLeFour_iff.mpr
        ⟨hpX, mem_admissibleFourPrimes_four237.mpr ⟨hpprime, hp2⟩⟩)
  calc Nat.primeCounting X = (Nat.primesLE X).card :=
        (Nat.primesLE_card_eq_primeCounting X).symm
    _ ≤ (insert 2 (admLeFour (4 : ℤ) X)).card := Finset.card_le_card hsub
    _ ≤ (admLeFour (4 : ℤ) X).card + 1 := Finset.card_insert_le _ _

/-- `1 ≤ log X` and `64·log³X ≤ X` eventually (`eventually_log_cube_le`,
`sqrt X ≤ X`). -/
theorem eventually_log_cube_le_sixty_four267 :
    ∀ᶠ X : ℕ in Filter.atTop, 1 ≤ Real.log X ∧ 64 * (Real.log X) ^ 3 ≤ (X : ℝ) := by
  obtain ⟨X₂, hX₂⟩ := eventually_log_cube_le (show (0 : ℝ) < 1 / 64 by norm_num)
  filter_upwards [Filter.eventually_ge_atTop (max X₂ 1)] with X hX
  have hX2 : X₂ ≤ X := le_trans (le_max_left _ _) hX
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  obtain ⟨hlog1, hlog3⟩ := hX₂ X hX2
  have hsqrtX : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
    have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    calc Real.sqrt (X : ℝ) = Real.sqrt (X : ℝ) * 1 := (mul_one _).symm
      _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hXR) (Real.sqrt_nonneg _)
      _ = (X : ℝ) := Real.mul_self_sqrt (by positivity)
  have h := mul_le_mul_of_nonneg_left hlog3 (by norm_num : (0 : ℝ) ≤ 64)
  have h2 : 64 * ((1 / 64 : ℝ) * Real.sqrt (X : ℝ)) = Real.sqrt (X : ℝ) := by ring
  exact ⟨hlog1, by linarith [hsqrtX]⟩

/-- **`#adm X ≫ X/log X`** eventually: `π X ≥ X/(2 log X)` (`exists_forall_primeCounting_ge`)
and `π X ≤ #adm X + 1`, with `X/(4 log X) ≥ 1`. -/
theorem eventually_card_adm_ge267 :
    ∀ᶠ X : ℕ in Filter.atTop,
      (X : ℝ) / (4 * Real.log X) ≤ ((admLeFour (4 : ℤ) X).card : ℝ) := by
  obtain ⟨X₂, hX₂⟩ := exists_forall_primeCounting_ge
  filter_upwards [eventually_log_cube_le_sixty_four267,
    Filter.eventually_ge_atTop X₂] with X hlog hX2
  obtain ⟨hlog1, hlog3⟩ := hlog
  obtain ⟨hX16, hπX⟩ := hX₂ X hX2
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log X := by linarith
  have hLx : 4 * Real.log X ≤ (X : ℝ) := by
    have hL2 : Real.log X ≤ (Real.log X) ^ 3 := by
      nlinarith [sq_nonneg (Real.log X), hlog1]
    nlinarith
  have h1 : (1 : ℝ) ≤ (X : ℝ) / (4 * Real.log X) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcard : (Nat.primeCounting X : ℝ) ≤ ((admLeFour (4 : ℤ) X).card : ℝ) + 1 := by
    have := Nat.cast_le (α := ℝ).mpr (primeCounting_le_card_adm_add_one267 X)
    push_cast at this
    linarith
  have h2 : (X : ℝ) / (4 * Real.log X) ≤ (X : ℝ) / (2 * Real.log X) - 1 := by
    have h3 : (X : ℝ) / (2 * Real.log X) = 2 * ((X : ℝ) / (4 * Real.log X)) := by
      field_simp
      ring
    rw [h3]
    linarith
  linarith

/-- `5^(3·(log₅X/3)) ≤ X`. -/
theorem five_pow_three_mul_log_div267 (X : ℕ) (hX : 0 < X) :
    5 ^ (3 * (Nat.log 5 X / 3)) ≤ X := by
  have h1 : 3 * (Nat.log 5 X / 3) ≤ Nat.log 5 X := by
    have := Nat.div_mul_le_self (Nat.log 5 X) 3
    omega
  exact le_trans (Nat.pow_le_pow_right (by norm_num) h1) (Nat.pow_log_le_self 5 hX.ne')

/-- **The `25^Y` domination:** `25^(log₅X/3) ≤ #adm X` eventually. -/
theorem eventually_pow_twentyFive_le_card267 :
    ∀ᶠ X : ℕ in Filter.atTop,
      (25 : ℝ) ^ (Nat.log 5 X / 3) ≤ ((admLeFour (4 : ℤ) X).card : ℝ) := by
  filter_upwards [eventually_card_adm_ge267, eventually_log_cube_le_sixty_four267,
    Filter.eventually_ge_atTop 3] with X hN hlog hX3
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log X := by linarith [hlog.1]
  have h5 : (5 : ℝ) ^ (3 * (Nat.log 5 X / 3)) ≤ (X : ℝ) := by
    exact_mod_cast five_pow_three_mul_log_div267 X (by omega)
  have hZ : ((25 : ℝ) ^ (Nat.log 5 X / 3)) ^ 3 =
      ((5 : ℝ) ^ (3 * (Nat.log 5 X / 3))) ^ 2 := by
    rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num]
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have hZ3 : ((25 : ℝ) ^ (Nat.log 5 X / 3)) ^ 3 ≤ (X : ℝ) ^ 2 := by
    rw [hZ]
    exact pow_le_pow_left₀ (by positivity) h5 2
  have hX2N3 : (X : ℝ) ^ 2 ≤ ((admLeFour (4 : ℤ) X).card : ℝ) ^ 3 := by
    have hcube : (X : ℝ) ^ 2 ≤ ((X : ℝ) / (4 * Real.log X)) ^ 3 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      have h1 : (X : ℝ) ^ 2 * (64 * (Real.log X) ^ 3) ≤ (X : ℝ) ^ 2 * (X : ℝ) :=
        mul_le_mul_of_nonneg_left hlog.2 (sq_nonneg _)
      have h2 : (4 * Real.log X) ^ 3 = 64 * (Real.log X) ^ 3 := by ring
      nlinarith [h1]
    exact hcube.trans (pow_le_pow_left₀ (by positivity) hN 3)
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp
    (hZ3.trans hX2N3)

/-- `log X / Y ≤ 6 log 5` for `Y = log₅X/3 ≥ 1` and `125 ≤ X`:
`X < 5^(log₅X+1) ≤ 5^(3Y+3) = 125·5^(3Y)`, so
`log X < 3 log 5 + 3Y log 5` and `3 log 5 / Y ≤ 3 log 5`. -/
theorem log_div_three_log_le267 {X : ℕ} (hX : 125 ≤ X) :
    Real.log X / ((Nat.log 5 X / 3 : ℕ) : ℝ) ≤ 6 * Real.log 5 := by
  have hX3 : 3 ≤ Nat.log 5 X := Nat.le_log_of_pow_le (by norm_num) (by
    have : (5 : ℕ) ^ 3 = 125 := by norm_num
    omega)
  have hY : 1 ≤ Nat.log 5 X / 3 := by omega
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h5log : X < 5 ^ (Nat.log 5 X + 1) := Nat.lt_pow_succ_log_self (by norm_num) X
  have hX5 : (X : ℝ) < 125 * (5 : ℝ) ^ (3 * (Nat.log 5 X / 3)) := by
    have h1 : Nat.log 5 X + 1 ≤ 3 * (Nat.log 5 X / 3) + 3 := by
      have := Nat.div_mul_le_self (Nat.log 5 X) 3
      omega
    have h2 : 5 ^ (Nat.log 5 X + 1) ≤ 5 ^ (3 * (Nat.log 5 X / 3) + 3) :=
      Nat.pow_le_pow_right (by norm_num) h1
    have h3 : (5 : ℝ) ^ (3 * (Nat.log 5 X / 3) + 3) =
        125 * (5 : ℝ) ^ (3 * (Nat.log 5 X / 3)) := by
      rw [pow_add]
      norm_num
      ring
    calc (X : ℝ) < (5 : ℝ) ^ (Nat.log 5 X + 1) := by exact_mod_cast h5log
      _ ≤ (5 : ℝ) ^ (3 * (Nat.log 5 X / 3) + 3) := by exact_mod_cast h2
      _ = 125 * (5 : ℝ) ^ (3 * (Nat.log 5 X / 3)) := h3
  have hloglt : Real.log X <
      Real.log (125 * (5 : ℝ) ^ (3 * (Nat.log 5 X / 3))) := by
    apply Real.log_lt_log hXpos
    simpa using hX5
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hloglt
  have h125 : Real.log 125 = 3 * Real.log 5 := by
    have : (125 : ℝ) = 5 ^ 3 := by norm_num
    rw [this, Real.log_pow]
    norm_num
  rw [h125] at hloglt
  have hYpos : (0 : ℝ) < ((Nat.log 5 X / 3 : ℕ) : ℝ) := by exact_mod_cast hY
  have hY1 : (1 : ℝ) ≤ ((Nat.log 5 X / 3 : ℕ) : ℝ) := by exact_mod_cast hY
  have h3Y : ((3 * (Nat.log 5 X / 3) : ℕ) : ℝ) = 3 * ((Nat.log 5 X / 3 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [div_le_iff₀ hYpos]
  have hlog5 : (0 : ℝ) < Real.log 5 := Real.log_pos (by norm_num)
  have hmul : Real.log 5 ≤ ((Nat.log 5 X / 3 : ℕ) : ℝ) * Real.log 5 := by
    simpa using mul_le_mul_of_nonneg_right hY1 hlog5.le
  have hloglt' : Real.log X < 3 * (((Nat.log 5 X / 3 : ℕ) : ℝ) * Real.log 5) +
      3 * Real.log 5 := by
    have h := hloglt
    rw [h3Y] at h
    linarith
  linarith [hloglt', hmul]

/-- **`AvgOmega` gives the average condition `A`:** `main ≤ C · #adm` eventually.

Split at `Y = log₅X/3`: the small-`φ` part is `≤ 12·25^Y ≤ 12·#adm`
(`eventually_pow_twentyFive_le_card267`) and the large-`φ` part is
`≤ (log X/Y)·C₀·#adm ≤ 6 log 5·C₀·#adm` (`log_div_three_log_le267`). -/
theorem mainFour_four_le_mul_card_of_avgOmega267 (h : AvgOmega267) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in Filter.atTop,
      mainFour (4 : ℤ) X ≤ C * ((admLeFour (4 : ℤ) X).card : ℝ) := by
  obtain ⟨C₀, hC₀, X₁, hAvg⟩ := h
  refine ⟨12 + 6 * Real.log 5 * C₀, by positivity, ?_⟩
  filter_upwards [eventually_pow_twentyFive_le_card267,
    Filter.eventually_ge_atTop (max X₁ 125)] with X h25 hX
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX125 : 125 ≤ X := le_trans (le_max_right _ _) hX
  have hY1 : 1 ≤ Nat.log 5 X / 3 := by
    have h3 : 3 ≤ Nat.log 5 X := Nat.le_log_of_pow_le (by norm_num) (by
      have : (5 : ℕ) ^ 3 = 125 := by norm_num
      omega)
    omega
  have hN : (0 : ℝ) ≤ ((admLeFour (4 : ℤ) X).card : ℝ) := by positivity
  have hsplit := mainFour_four_le_small_add_omega267 (Y := Nat.log 5 X / 3) (X := X) hY1
  have hAvgX := hAvg X hX1
  have hE : ((5 : ℝ) ^ (Nat.log 5 X / 3) + 1) *
        (2 * (5 : ℝ) ^ (Nat.log 5 X / 3) + 1) ≤
      12 * ((admLeFour (4 : ℤ) X).card : ℝ) := by
    have h5Y1 : (1 : ℝ) ≤ (5 : ℝ) ^ (Nat.log 5 X / 3) := one_le_pow₀ (by norm_num)
    have hE1 : ((5 : ℝ) ^ (Nat.log 5 X / 3) + 1) *
          (2 * (5 : ℝ) ^ (Nat.log 5 X / 3) + 1) ≤
        12 * (25 : ℝ) ^ (Nat.log 5 X / 3) := by
      have h25 : (25 : ℝ) ^ (Nat.log 5 X / 3) =
          ((5 : ℝ) ^ (Nat.log 5 X / 3)) ^ 2 := by
        rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
        congr 1
        ring
      rw [h25]
      nlinarith [h5Y1]
    have hE2 : 12 * (25 : ℝ) ^ (Nat.log 5 X / 3) ≤
        12 * ((admLeFour (4 : ℤ) X).card : ℝ) := by linarith
    linarith
  have hS : (1 / ((Nat.log 5 X / 3 : ℕ) : ℝ)) *
        (∑ p ∈ admLeFour (4 : ℤ) X, (omegaFour (4 : ℤ) p : ℝ)) ≤
      (6 * Real.log 5 * C₀) * ((admLeFour (4 : ℤ) X).card : ℝ) := by
    have h1 : (1 / ((Nat.log 5 X / 3 : ℕ) : ℝ)) *
          (∑ p ∈ admLeFour (4 : ℤ) X, (omegaFour (4 : ℤ) p : ℝ)) ≤
        (1 / ((Nat.log 5 X / 3 : ℕ) : ℝ)) *
          (C₀ * ((admLeFour (4 : ℤ) X).card : ℝ) * Real.log X) :=
      mul_le_mul_of_nonneg_left hAvgX (by positivity)
    have h2 : (1 / ((Nat.log 5 X / 3 : ℕ) : ℝ)) *
          (C₀ * ((admLeFour (4 : ℤ) X).card : ℝ) * Real.log X) =
        C₀ * ((admLeFour (4 : ℤ) X).card : ℝ) *
          (Real.log X / ((Nat.log 5 X / 3 : ℕ) : ℝ)) := by
      field_simp
    have h3 : C₀ * ((admLeFour (4 : ℤ) X).card : ℝ) *
          (Real.log X / ((Nat.log 5 X / 3 : ℕ) : ℝ)) ≤
        C₀ * ((admLeFour (4 : ℤ) X).card : ℝ) * (6 * Real.log 5) :=
      mul_le_mul_of_nonneg_left (log_div_three_log_le267 hX125) (by positivity)
    linarith
  have hmain : mainFour (4 : ℤ) X ≤
      12 * ((admLeFour (4 : ℤ) X).card : ℝ) +
        (6 * Real.log 5 * C₀) * ((admLeFour (4 : ℤ) X).card : ℝ) := by
    linarith [hsplit, hE, hS]
  calc mainFour (4 : ℤ) X
      ≤ 12 * ((admLeFour (4 : ℤ) X).card : ℝ) +
          (6 * Real.log 5 * C₀) * ((admLeFour (4 : ℤ) X).card : ℝ) := hmain
    _ = (12 + 6 * Real.log 5 * C₀) * ((admLeFour (4 : ℤ) X).card : ℝ) := by ring

/-- **`AvgOmega` implies the positive-constant signed wall at `k = 4`.** -/
theorem signedEquidPositive237_four_of_avgOmega267 (h : AvgOmega267) :
    SignedEquidPositive237 (4 : ℤ) := by
  obtain ⟨C, hC, hbound⟩ := mainFour_four_le_mul_card_of_avgOmega267 h
  exact signedEquidPositive237_of_weak (inv_pos.mpr hC)
    (weakSignedFour168_four_of_main_le_mul_card267 hC (Filter.eventually_atTop.mp hbound))

end ProofGen.Erdos479
