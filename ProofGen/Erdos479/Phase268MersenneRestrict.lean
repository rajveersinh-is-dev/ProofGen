module

public import ProofGen.Erdos479.Phase256MersenneThinning

/-!
# Erdős Problem 479: Phase 268 — the Mersenne barrier restricted to `m ≡ 4 (mod 8)`

Implements moves V1, V3(a), V3(b) and V5 of `research/wave21/MERSENNE_NEXT.md`:

* **V1 (half-level Bang kills `m ≡ 2 (mod 8)`).**  At a residual `m ≡ 2 (mod 8)`
  (`MersenneResidual m`: `m` even, `m + 1` prime, `2` primitive mod `m + 1`), the
  Bang prime of level `m / 2` is a prime `q₀ ≡ 1 (mod m / 2)` with
  `q₀ < 2m = 4(m/2)` under any barrier failure; since `m / 2` is odd, the only
  candidate `q₀ = k·(m/2) + 1` with `k ∈ {1, 2, 3}` that is not even is
  `k = 2`, i.e. `q₀ = m + 1`, whose order is `m`, not `m / 2`.  Hence there is
  no failure at all on that class
  (`add_lt_maxPrimeFac_of_mersenneResidual_mod_eight_two`), and the barrier is
  equivalent to its restriction to `m ≡ 4 (mod 8)`
  (`mersenneMaxPrimeFacHyp_iff_restricted268`).

* **V5 (admissible wall form).**  The same restriction at the level of the
  admissible primes: `MersenneAdmHyp i` is equivalent to its restriction to
  `p - i ≡ 4 (mod 8)` (`mersenneAdmHyp_iff_mod_eight268`).

* **V3(a) (exponential size bound on the surviving class).**  On
  `m ≡ 4 (mod 8)`, `m = 4s` with `s` odd, and the expand identity gives
  `Φ_m(2) = Φ_{2s}(4)`, so the general lower bound `(b-1)^{φ(d)} < Φ_d(b)` at
  `b = 4` gives `3^{φ(m)/2} < Φ_m(2)`
  (`three_pow_half_totient_lt_cycloBNatAbs_two_of_mod_eight_four`).

* **V3(b) (polynomial gain on the surviving class).**  Since `m ≤ 2 φ(m)^2`
  (`le_two_mul_totient_sq`), V3(a) beats every fixed polynomial in `m` once
  `φ(m)` is large: `m (m + 1)^A < Φ_m(2)` beyond an explicit threshold
  (`mul_pow_lt_cycloBNatAbs_two_of_mod_eight_four`).  The elementary input
  `x ^ c ≤ 3 ^ (x / s)` eventually (every `c`, every `s ≥ 1`) is proved from
  scratch (`exists_pow_le_three_pow_div`).

Erdős 479 remains **OPEN**: `MersenneMaxPrimeFacHyp` is not proved here (it is
only shown equivalent to a restricted form), and nothing here claims
infinitude of any solution set.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-! ## 1. V1: half-level Bang kills `m ≡ 2 (mod 8)` -/

/-- **No barrier failure at a residual `m ≡ 2 (mod 8)`** (wave-21 V1).

Let `n = m / 2` (odd, `n ≥ 5`, `n ≠ 6` since `m ≡ 2 (mod 8)` and `m ≥ 10`).
Bang at level `n` gives a prime `q₀` with `orderOf (2 : ZMod q₀) = n`,
`n ∣ q₀ - 1` and `n + 1 ≤ q₀`; also `q₀ ∣ 2 ^ n - 1 ∣ 2 ^ m - 1`.  If the
barrier failed (`P(2 ^ m - 1) ≤ m + i` with `i < m`), then `q₀ < 2m = 4n`,
so `q₀ = k n + 1` with `1 ≤ k ≤ 3`.  As `n` is odd, `k = 1` and `k = 3`
make `q₀` an even prime `> 2`, impossible; `k = 2` gives `q₀ = m + 1`,
contradicting `orderOf (2 : ZMod (m + 1)) = m ≠ n`. -/
theorem add_lt_maxPrimeFac_of_mersenneResidual_mod_eight_two {m i : ℕ}
    (hm : 10 ≤ m) (hres : MersenneResidual m) (h8 : m % 8 = 2) (hi : i < m) :
    m + i < Nat.maxPrimeFac (2 ^ m - 1) := by
  obtain ⟨hEven, hq, hord⟩ := hres
  -- `n = m / 2` is odd and at least 5.
  set n := m / 2 with hn_def
  have hnm : n * 2 = m := by
    rw [hn_def]
    exact Nat.div_mul_cancel (even_iff_two_dvd.mp hEven)
  have hmdecomp : m = 8 * (m / 8) + 2 := by
    have h := Nat.div_add_mod m 8
    omega
  have hn_eq : n = 4 * (m / 8) + 1 := by
    rw [hn_def, hmdecomp]
    omega
  have hnodd : Odd n := by
    rw [hn_eq]
    exact ⟨2 * (m / 8), by ring⟩
  have hn5 : 5 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hn6 : n ≠ 6 := by
    obtain ⟨t, ht⟩ := hnodd
    omega
  -- Bang at level `n`.
  obtain ⟨q₀, hq₀, hq₀dvd, hord₀, hndvd, hq₀ge⟩ :=
    exists_primitive_prime_dvd_two_pow_sub_one_and_dvd_sub_one hn3 hn6
  -- `q₀` divides `2 ^ m - 1` because `n ∣ m`.
  have hndvdm : n ∣ m := ⟨2, hnm.symm⟩
  have hdvd_pow : 2 ^ n - 1 ∣ 2 ^ m - 1 := Nat.pow_sub_one_dvd_pow_sub_one 2 hndvdm
  have hq₀m : q₀ ∣ 2 ^ m - 1 := hq₀dvd.trans hdvd_pow
  have hmne : 2 ^ m - 1 ≠ 0 := mersenne_two_pow_sub_one_ne_zero (by omega)
  have hq₀le : q₀ ≤ Nat.maxPrimeFac (2 ^ m - 1) := Nat.le_maxPrimeFac hmne hq₀ hq₀m
  -- Suppose the barrier fails: `P ≤ m + i`.
  by_contra hcon
  push Not at hcon
  have hq₀lt : q₀ < 4 * n := by
    have h1 : q₀ ≤ m + i := le_trans hq₀le hcon
    have h2 : m + i < 2 * m := by omega
    have h3 : 2 * m = 4 * n := by rw [← hnm]; ring
    omega
  -- Write `q₀ = k n + 1` with `1 ≤ k ≤ 3`.
  obtain ⟨k, hk⟩ := hndvd
  have hq₀eq : q₀ = n * k + 1 := by omega
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h
    · rw [h0, mul_zero] at hk
      omega
    · exact h
  have hk4 : k < 4 := by
    have hnpos : 0 < n := by omega
    have h4 : n * k < n * 4 := by omega
    exact (Nat.mul_lt_mul_left hnpos).mp h4
  -- The three candidates are all impossible.
  interval_cases k
  · -- `k = 1`: `q₀ = n + 1` is an even prime.
    have hq1 : q₀ = n + 1 := by omega
    have heven : Even q₀ := by
      obtain ⟨t, ht⟩ := hnodd
      exact ⟨t + 1, by omega⟩
    rcases hq₀.eq_two_or_odd with h2 | hodd
    · omega
    · exact absurd heven (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr hodd))
  · -- `k = 2`: `q₀ = m + 1`, but its order is `m`, not `n`.
    have hq2 : q₀ = 2 * n + 1 := by omega
    have hqm : q₀ = m + 1 := by omega
    have h1 : orderOf (2 : ZMod (m + 1)) = n := by
      rw [← hqm]
      exact hord₀
    have h2 : n = m := h1.symm.trans hord
    omega
  · -- `k = 3`: `q₀ = 3n + 1` is an even prime.
    have hq3 : q₀ = 3 * n + 1 := by omega
    have heven : Even q₀ := by
      obtain ⟨t, ht⟩ := hnodd
      exact ⟨3 * t + 2, by omega⟩
    rcases hq₀.eq_two_or_odd with h2 | hodd
    · omega
    · exact absurd heven (Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr hodd))

/-- **The Mersenne barrier is equivalent to its restriction to `m ≡ 4 (mod 8)`**
(wave-21 V1).  Forward is monotonicity.  Backward: off `MersenneResidual` Bang
already gives `2m + 1 ≤ P(2 ^ m - 1)` (`two_mul_add_one_le_maxPrimeFac_of_not_residual`,
`m ≥ 14` avoids `m = 6`); on the residual set `m ≡ 2, 4 (mod 8)`
(`mersenneResidual_mod_eight`), the class `m ≡ 2 (mod 8)` is discharged by
`add_lt_maxPrimeFac_of_mersenneResidual_mod_eight_two` and the class
`m ≡ 4 (mod 8)` is the hypothesis. -/
theorem mersenneMaxPrimeFacHyp_iff_restricted268 :
    MersenneMaxPrimeFacHyp ↔
      ∀ i : ℕ, ∃ B : ℕ, ∀ m : ℕ, B ≤ m → 3 ≤ m → MersenneResidual m → m % 8 = 4 →
        m + i < Nat.maxPrimeFac (2 ^ m - 1) := by
  constructor
  · intro h i
    obtain ⟨B, hB⟩ := h i
    exact ⟨B, fun m hm hm3 _ _ => hB m hm hm3⟩
  · intro h i
    obtain ⟨B, hB⟩ := h i
    refine ⟨max (max B (i + 1)) 14, fun m hm hm3 => ?_⟩
    have hmB : B ≤ m := by omega
    have hmi : i < m := by omega
    have hm14 : 14 ≤ m := by omega
    by_cases hres : MersenneResidual m
    · rcases mersenneResidual_mod_eight hres with h2 | h4
      · exact add_lt_maxPrimeFac_of_mersenneResidual_mod_eight_two (by omega) hres h2 hmi
      · exact hB m hmB hm3 hres h4
    · have h2m := two_mul_add_one_le_maxPrimeFac_of_not_residual hm3 (by omega) hres
      omega

/-! ## 2. V5: the admissible wall on one residue class -/

/-- **The admissible form restricted to `p - i ≡ 4 (mod 8)`** (wave-21 V5).

`MersenneAdmHyp i` (the wall `PPowHypTwo (2 ^ i)` in admissible form) is
equivalent to its restriction to the single residue class `p ≡ i + 4 (mod 8)`.
Backward: for admissible `p`, put `m = p - i`; with `p ≥ 2i + 3` we have
`i < m` and `m ≥ 14`.  Off `MersenneResidual`, Bang gives `2m + 1 ≤ P` and
`p = m + i < 2m + 1`; on `MersenneResidual`, `m ≡ 2, 4 (mod 8)`, where the class
`m ≡ 2 (mod 8)` is V1 and the class `m ≡ 4 (mod 8)` is the hypothesis. -/
theorem mersenneAdmHyp_iff_mod_eight268 (i : ℕ) :
    MersenneAdmHyp i ↔
      ∃ B : ℕ, ∀ p : ℕ, B ≤ p → p ∈ admissibleTwoPrimes ((2 : ℤ) ^ i) →
        (p - i) % 8 = 4 → p < Nat.maxPrimeFac (2 ^ (p - i) - 1) := by
  constructor
  · rintro ⟨B, hB⟩
    exact ⟨B, fun p hp hpa _ => hB p hp hpa⟩
  · rintro ⟨B, hB⟩
    refine ⟨max (max B (i + 14)) (2 * i + 3), fun p hp hpa => ?_⟩
    have hpB : B ≤ p := by omega
    have hpi : i + 14 ≤ p := by omega
    have hpi3 : 2 * i + 3 ≤ p := by omega
    have hip : i ≤ p := by omega
    have hm14 : 14 ≤ p - i := by omega
    have hmi : i < p - i := by omega
    have hmp : p - i + i = p := Nat.sub_add_cancel hip
    by_cases hres : MersenneResidual (p - i)
    · rcases mersenneResidual_mod_eight hres with h2 | h4
      · have hlt := add_lt_maxPrimeFac_of_mersenneResidual_mod_eight_two
          (m := p - i) (i := i) (by omega) hres h2 hmi
        omega
      · exact hB p hpB hpa h4
    · have h2m := two_mul_add_one_le_maxPrimeFac_of_not_residual
        (m := p - i) (by omega) (by omega) hres
      omega

/-! ## 3. V3(a): exponential size bound on the surviving class -/

/-- **Exponential size bound on the surviving class** (wave-21 V3a).

For `m ≡ 4 (mod 8)` write `m = 4s` with `s` odd, so `m / 2 = 2s`.  The expand
identity at `p = 2`, `m = m / 2` gives `Φ_m(2) = Φ_{m/2}(4)`, and the general
lower bound `(b - 1)^{φ(d)} < Φ_d(b)` at `b = 4`, `d = m / 2` gives
`3^{φ(m/2)} < Φ_m(2)`.  Since `s` is odd, `φ(m) = φ(4) φ(s) = 2 φ(s)` and
`φ(m/2) = φ(2) φ(s) = φ(s)`, so `φ(m/2) = φ(m)/2`. -/
theorem three_pow_half_totient_lt_cycloBNatAbs_two_of_mod_eight_four {m : ℕ}
    (hm : m % 8 = 4) : 3 ^ (Nat.totient m / 2) < cycloBNatAbs 2 m := by
  -- `4 ∣ m`, and `s = m / 4` is odd.
  have h4 : 4 ∣ m := by
    have h : m % 4 = (m % 8) % 4 := by
      rw [Nat.mod_mod_of_dvd m (by norm_num : 4 ∣ 8)]
    have h0 : m % 4 = 0 := by rw [h, hm]
    exact Nat.dvd_of_mod_eq_zero h0
  set s := m / 4 with hs
  have hsm : s * 4 = m := Nat.div_mul_cancel h4
  have hm8 : m = 8 * (m / 8) + 4 := by
    have h := Nat.div_add_mod m 8
    omega
  have hsodd : Odd s := by
    have hs2 : s = 2 * (m / 8) + 1 := by
      have h2 : s * 4 = (2 * (m / 8) + 1) * 4 := by omega
      exact mul_right_cancel₀ (by norm_num : (4 : ℕ) ≠ 0) h2
    exact ⟨m / 8, hs2⟩
  -- Reduce to `Φ_{m/2}(4) = Φ_m(2)` and `φ(m/2) = φ(m)/2`.
  have hm4s : m = 4 * s := by rw [← hsm, mul_comm]
  have hm2s : m / 2 = 2 * s := by omega
  have hdiv2 : 2 ∣ m / 2 := ⟨s, hm2s⟩
  have hexp : cycloBNatAbs 4 (m / 2) = cycloBNatAbs 2 m := by
    have h := cycloBNatAbs_expand_dvd (b := 2) (p := 2) (m := m / 2) Nat.prime_two hdiv2
    have h2 : (2 : ℕ) ^ 2 = 4 := by norm_num
    rw [h2] at h
    rw [h]
    have hm2m : m / 2 * 2 = m :=
      Nat.div_mul_cancel (dvd_trans (by norm_num : 2 ∣ 4) h4)
    rw [hm2m]
  have hcop2 : Nat.Coprime 2 s := hsodd.coprime_two_left
  have hcop4 : Nat.Coprime 4 s := by
    have h := hcop2.mul_left hcop2
    simpa using h
  have htot : Nat.totient m / 2 = Nat.totient (m / 2) := by
    have h1 : Nat.totient m = Nat.totient 4 * Nat.totient s := by
      rw [hm4s, Nat.totient_mul hcop4]
    have h2 : Nat.totient (m / 2) = Nat.totient 2 * Nat.totient s := by
      rw [hm2s, Nat.totient_mul hcop2]
    have ht4 : Nat.totient 4 = 2 := by decide
    have ht2 : Nat.totient 2 = 1 := Nat.totient_two
    rw [h1, h2, ht4, ht2]
    omega
  have hlt := sub_one_pow_totient_lt_cycloBNatAbs (b := 4) (d := m / 2)
    (by norm_num) (by omega : 1 < m / 2)
  rw [hexp] at hlt
  have h3 : (4 - 1 : ℕ) = 3 := by norm_num
  rw [h3, ← htot] at hlt
  exact hlt

/-! ## 4. V3(b): polynomial gain on the surviving class

The size input `m (m + 1) ^ A < Φ_m(2)` on `m ≡ 4 (mod 8)` follows from V3(a)
plus `m ≤ 2 φ(m) ^ 2` (`le_two_mul_totient_sq`), which reduces it to the
elementary comparison `poly(φ) ≤ 3 ^ (φ / 2)` for `φ` large.  That comparison
is proved from scratch below: `x ^ c ≤ 3 ^ (x / s)` eventually for every
`c` and every `s ≥ 1`, by induction on `c` with step `x ↦ x + 2c` for `c = 1`. -/

/-- `s ^ 2 + s ≤ 3 ^ s` for `s ≥ 1` (base region of `exists_le_three_pow_div`). -/
theorem sq_add_le_three_pow {s : ℕ} (hs : 1 ≤ s) : s ^ 2 + s ≤ 3 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ s hs ih =>
      have hstep : (s + 1) ^ 2 + (s + 1) ≤ 3 * (s ^ 2 + s) := by nlinarith
      have hmul : 3 * (s ^ 2 + s) ≤ 3 * 3 ^ s := Nat.mul_le_mul_left 3 ih
      have hpow : 3 * 3 ^ s = 3 ^ (s + 1) := by
        rw [pow_succ]
        ring
      omega

/-- `x ≤ 3 ^ (x / s)` for `x ≥ s ^ 2`, `s ≥ 1`.

Strong induction with step `x ↦ x + s`: if `x ≥ s ^ 2 + s` then
`x ≤ 2 (x - s) ≤ 2 · 3 ^ ((x-s)/s) ≤ 3 · 3 ^ ((x-s)/s) = 3 ^ (x/s)`; the base
region `[s ^ 2, s ^ 2 + s)` uses `x ≤ s ^ 2 + s ≤ 3 ^ s ≤ 3 ^ (x/s)`. -/
theorem exists_le_three_pow_div (s : ℕ) (hs : 1 ≤ s) :
    ∃ K : ℕ, ∀ x : ℕ, K ≤ x → x ≤ 3 ^ (x / s) := by
  refine ⟨s ^ 2, ?_⟩
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx
    rcases Nat.lt_or_ge x (s ^ 2 + s) with hlt | hge
    · -- base region
      have hxs : x ≤ s ^ 2 + s := by omega
      have hsq : s ^ 2 + s ≤ 3 ^ s := sq_add_le_three_pow hs
      have hdiv : s ≤ x / s := by
        refine (Nat.le_div_iff_mul_le (by omega : 0 < s)).mpr ?_
        rw [pow_two] at hx
        exact hx
      have hmono : 3 ^ s ≤ 3 ^ (x / s) := Nat.pow_le_pow_right (by norm_num) hdiv
      omega
    · -- step
      have hs2 : s ≤ s ^ 2 := by
        rw [pow_two]
        exact Nat.le_mul_of_pos_right s hs
      have hy : s ^ 2 ≤ x - s := by omega
      have hih := ih (x - s) (by omega) hy
      have h2s : 2 * s ≤ x := by omega
      have hxs : x ≤ 2 * (x - s) := by omega
      have hmul : 2 * (x - s) ≤ 2 * 3 ^ ((x - s) / s) := Nat.mul_le_mul_left 2 hih
      have hthree : 2 * 3 ^ ((x - s) / s) ≤ 3 * 3 ^ ((x - s) / s) :=
        Nat.mul_le_mul_right _ (by norm_num)
      have hpow : 3 * 3 ^ ((x - s) / s) = 3 ^ ((x - s) / s + 1) := by
        rw [pow_succ]
        ring
      have hdiv2 : (x - s) / s + 1 = x / s := by
        rw [← Nat.add_mul_div_right (x - s) 1 (by omega : 0 < s), one_mul,
          Nat.sub_add_cancel (by omega : s ≤ x)]
      calc x ≤ 2 * (x - s) := hxs
        _ ≤ 2 * 3 ^ ((x - s) / s) := hmul
        _ ≤ 3 * 3 ^ ((x - s) / s) := hthree
        _ = 3 ^ ((x - s) / s + 1) := hpow
        _ = 3 ^ (x / s) := by rw [hdiv2]

/-- `x ^ c ≤ 3 ^ (x / s)` eventually, for every exponent `c` and every
`s ≥ 1`.

Induction on `c`: for `c + 1`, use the claim for `c` with the halved budget
`2s` together with `exists_le_three_pow_div` at `2s` (i.e. `x ≤ 3 ^ (x/(2s))`);
the product is `3 ^ (x/(2s) + x/(2s)) ≤ 3 ^ (x/s)` since
`2 ⌊x/2s⌋ ≤ ⌊x/s⌋`. -/
theorem exists_pow_le_three_pow_div (c : ℕ) :
    ∀ s : ℕ, 1 ≤ s → ∃ K : ℕ, ∀ x : ℕ, K ≤ x → x ^ c ≤ 3 ^ (x / s) := by
  induction c with
  | zero =>
      intro s hs
      exact ⟨0, fun x _ => by
        rw [pow_zero]
        exact Nat.one_le_pow (x / s) 3 (by norm_num)⟩
  | succ c ih =>
      intro s hs
      obtain ⟨K, hK⟩ := ih (2 * s) (by omega)
      obtain ⟨K1, hK1⟩ := exists_le_three_pow_div (2 * s) (by omega)
      refine ⟨max K K1, fun x hx => ?_⟩
      have h1 : x ^ c ≤ 3 ^ (x / (2 * s)) := hK x (le_trans (le_max_left _ _) hx)
      have h2 : x ≤ 3 ^ (x / (2 * s)) := hK1 x (le_trans (le_max_right _ _) hx)
      have hsum : x / (2 * s) + x / (2 * s) ≤ x / s := by
        have hdiv : x / (2 * s) = x / s / 2 := by
          rw [Nat.div_div_eq_div_mul]
          congr 1
          omega
        rw [hdiv, ← two_mul]
        simpa [mul_comm] using Nat.div_mul_le_self (x / s) 2
      calc x ^ (c + 1) = x ^ c * x := pow_succ x c
        _ ≤ 3 ^ (x / (2 * s)) * 3 ^ (x / (2 * s)) := Nat.mul_le_mul h1 h2
        _ = 3 ^ (x / (2 * s) + x / (2 * s)) := (pow_add _ _ _).symm
        _ ≤ 3 ^ (x / s) := Nat.pow_le_pow_right (by norm_num) hsum

/-- **Polynomial gain on the surviving class** (wave-21 V3b): on
`m ≡ 4 (mod 8)` the cyclotomic value `Φ_m(2)` eventually beats `m (m + 1) ^ A`
for every fixed `A`.

With `φ = φ(m)`: `m ≤ 2φ²` and `m + 1 ≤ 3φ²`, so
`m (m+1)^A ≤ 2·3^A·φ^(2A+2) ≤ φ^(2A+4) ≤ 3^(φ/2) < Φ_m(2)` once `φ` exceeds
the threshold of `exists_pow_le_three_pow_div (2A+4) 2` and `2·3^A`, i.e. for
`m ≥ 2 (max K (2·3^A))^2`.  The threshold is explicit but not optimized. -/
theorem mul_pow_lt_cycloBNatAbs_two_of_mod_eight_four (A : ℕ) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → m % 8 = 4 → m * (m + 1) ^ A < cycloBNatAbs 2 m := by
  obtain ⟨K, hK⟩ := exists_pow_le_three_pow_div (2 * A + 4) 2 (by norm_num)
  refine ⟨2 * max K (2 * 3 ^ A) ^ 2, fun m hm h8 => ?_⟩
  have hm0 : 0 < m := by omega
  set φ := Nat.totient m with hφ
  -- `φ` is at least the threshold.
  have hK' : max K (2 * 3 ^ A) ≤ φ := by
    have hle : m ≤ 2 * φ ^ 2 := le_two_mul_totient_sq hm0
    have hmul : 2 * max K (2 * 3 ^ A) ^ 2 ≤ 2 * φ ^ 2 := le_trans hm hle
    have hsq : max K (2 * 3 ^ A) ^ 2 ≤ φ ^ 2 :=
      Nat.le_of_mul_le_mul_left hmul (by norm_num)
    by_contra hcon
    push Not at hcon
    have h1 : φ + 1 ≤ max K (2 * 3 ^ A) := by omega
    have h2 : (φ + 1) * (φ + 1) ≤ max K (2 * 3 ^ A) * max K (2 * 3 ^ A) :=
      Nat.mul_le_mul h1 h1
    have h3 : φ * φ < (φ + 1) * (φ + 1) := by nlinarith
    rw [pow_two, pow_two] at hsq
    omega
  have hφ1 : 1 ≤ φ := by
    have h3 : 1 ≤ 3 ^ A := Nat.one_le_pow A 3 (by norm_num)
    have h := le_trans (le_max_right _ _) hK'
    omega
  -- `m` and `m + 1` in terms of `φ`.
  have h1 : m ≤ 2 * φ ^ 2 := le_two_mul_totient_sq hm0
  have h2 : m + 1 ≤ 3 * φ ^ 2 := by
    have h3 : 1 ≤ φ ^ 2 := Nat.one_le_pow 2 φ hφ1
    calc m + 1 ≤ 2 * φ ^ 2 + 1 := Nat.add_le_add_right h1 1
      _ ≤ 2 * φ ^ 2 + φ ^ 2 := Nat.add_le_add_left h3 _
      _ = 3 * φ ^ 2 := by ring
  have hmain : m * (m + 1) ^ A ≤ 3 ^ (φ / 2) := by
    calc m * (m + 1) ^ A ≤ (2 * φ ^ 2) * (3 * φ ^ 2) ^ A :=
          Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 A)
      _ = 2 * 3 ^ A * φ ^ (2 * A + 2) := by
          have h2A : 2 * A + 2 = 2 * (A + 1) := by ring
          rw [h2A, pow_mul, mul_pow, pow_succ]
          ring
      _ ≤ φ ^ 2 * φ ^ (2 * A + 2) := by
          apply Nat.mul_le_mul_right
          calc 2 * 3 ^ A ≤ φ := le_trans (le_max_right _ _) hK'
            _ = φ ^ 1 := (pow_one φ).symm
            _ ≤ φ ^ 2 := Nat.pow_le_pow_right hφ1 (by norm_num)
      _ = φ ^ (2 * A + 4) := by
          rw [← pow_add]
          congr 1
          ring
      _ ≤ 3 ^ (φ / 2) := hK φ (le_trans (le_max_left _ _) hK')
  exact lt_of_le_of_lt hmain
    (three_pow_half_totient_lt_cycloBNatAbs_two_of_mod_eight_four h8)

end ProofGen.Erdos479
