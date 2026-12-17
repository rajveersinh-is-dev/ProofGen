module

public import ProofGen.Erdos479.Phase74SectorDensity
public import ProofGen.Erdos479.Phase73ArithComplete
public import ProofGen.Erdos479.Phase43Split

/-!
# Erdős Problem 479: Phase 75 — the δ-positivity clause

The δ-clause of `SectorSplitHypFour` (Phase 43, lines 368–376) is,
verbatim (with `c` the density function of clauses 1–2):

```
  (∃ δ : ℝ, 0 < δ ∧ ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, δ ≤
    ∑ S4 ∈ ((Finset.Icc 2 y₁).filter Nat.Prime).powerset,
    ∑ Sk ∈ ((Finset.Icc 2 y₁).filter Nat.Prime).powerset,
      (-1 : ℝ) ^ (S4.card + Sk.card) * c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ))
```

i.e. the alternating sum ranges over *all* prime-subset products
(unboundedly large as `y₁` grows), products being automatically
nonzero squarefree.

Plan (Phase 43 §5): on squarefree pairs the Phase 74 density
`c(m,n) = 1/[K_{m,n}:ℚ]` has the fully arithmetic Phase 73 form
`1/(φ(2l)·l_odd·gcd_odd·d2arith m n k)` (under `hr`). For an odd
prime `r` not dividing `k`, `d2arith` is invariant under multiplying
`m` and/or `n` by `r` (Phase 75, §d2-invariance below), so each such
prime contributes the local factor
`L_r = 1 - 2/((r-1)r) + 1/((r-1)r²) ∈ (0,1)`, the finite partial sums
factor as `δ(y) = δ(y_B)·∏_{y_B<r≤y} L_r`, and
`∏ L_r ≥ 1 - Σ (1-L_r) ≥ 1 - Σ_{n>y_B} 3/n²`-type tail control gives
a uniform `δ > 0`. The one input not proved here is positivity of a
finite base sum `δ(y_B)` for some `y_B ≥ max 2 k.natAbs`; it is named
exactly as `DeltaBasePosFour` below (no silent assumption). The
`d2`-invariance for primes `q ∤ k` is proved in this file
(`d2InvAtPrime_of_not_dvd`), so the headline
`sectorSplitHypFour_of_deltaBasePosFour` needs only that finite-base
positivity beyond `∀`-PIT and `hr`.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-- Odd part of a natural number: `t` with all factors of 2 removed,
as it appears in the Phase 73 degree formula. -/
def oddPartN (t : ℕ) : ℕ := t / 2 ^ (t.factorization 2)

/-- Arithmetic density: the Phase 73 form of `1/[K_{m,n}:ℚ]`,
`1/(φ(2l)·l_odd·gcd_odd·d2arith m n k)`, zero on the axes. Agrees
with `finC` on positive squarefree pairs under `hr` (below). -/
noncomputable def arithC (k : ℤ) (m n : ℕ) : ℝ :=
  if m = 0 ∨ n = 0 then 0
  else 1 / (((2 * Nat.lcm m n).totient *
      (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) *
      d2arith m n k : ℕ) : ℝ)

/-- Field density: Phase 74's `c(m,n) = 1/[K_{m,n}:ℚ]` for
`m, n ≠ 0`, zero on the axes. -/
noncomputable def finC (k : ℤ) (m n : ℕ) : ℝ :=
  if m = 0 ∨ n = 0 then 0
  else 1 / (Module.finrank ℚ (KMN m n k) : ℝ)

/-- **Universal `hr` control.** For every odd prime `q` there is an
odd prime `r₀` whose `r₀`-adic valuation of `k` is not divisible by
`q`. This is exactly Phase 73's hypothesis `hr` made independent of
the pair `(m, n)`. -/
def HrAll (k : ℤ) : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 →
    ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ ((q : ℤ) ∣ padicValRat r₀ (k : ℚ))

/-- **One-prime `hr` control (sufficient form).** Some odd prime
`r₀ ∣ k.natAbs` has `padicValRat r₀ k = 1`; then `q ∤ 1` for every
prime `q`, giving `HrAll`. This is the headline hypothesis form:
it is uniform over all pairs `(m, n)` in the δ-sum. -/
def HrOne (k : ℤ) : Prop :=
  ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ r₀ ∣ k.natAbs ∧ padicValRat r₀ (k : ℚ) = 1

theorem hr_of_HrAll {k : ℤ} (h : HrAll k) (m n : ℕ) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ Nat.lcm m n →
      ∃ r₀ : ℕ, r₀.Prime ∧ r₀ ≠ 2 ∧ ¬ ((q : ℤ) ∣ padicValRat r₀ (k : ℚ)) :=
  fun q hq hq2 _ => h q hq hq2

theorem HrAll_of_HrOne {k : ℤ} (h : HrOne k) : HrAll k := by
  obtain ⟨r₀, hr₀, hr₀2, -, hval⟩ := h
  refine fun q hq _ => ⟨r₀, hr₀, hr₀2, ?_⟩
  rw [hval]
  intro hdvd
  have hq1 : q ∣ 1 := by exact_mod_cast hdvd
  have hqeq := Nat.dvd_one.mp hq1
  have hq2le := hq.two_le
  omega

/-- The second factor of `d2arith` is positive (values 1, 2 or 4). -/
theorem d2SecondArith_pos (m n : ℕ) (k : ℤ) : 0 < d2SecondArith m n k := by
  unfold d2SecondArith
  split_ifs <;> norm_num

/-- `d2arith` is positive: in the `s = 2` branch it is a product of
positive factors; in the `s = 1` branch it is 1 or 2. -/
theorem d2arith_pos (m n : ℕ) (k : ℤ) : 0 < d2arith m n k := by
  have h := d2SecondArith_pos m n k
  unfold d2arith
  split_ifs <;> omega

theorem oddPartN_pos {t : ℕ} (ht : t ≠ 0) : 0 < oddPartN t := by
  unfold oddPartN
  exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero ht) (Nat.ordProj_dvd t 2))
    (Nat.pow_pos (by norm_num))

theorem finC_apply_of_ne_zero {k : ℤ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    finC k m n = 1 / (Module.finrank ℚ (KMN m n k) : ℝ) := by
  unfold finC
  rw [ite_eq_right (by simp [hm, hn])]

theorem arithC_apply_of_ne_zero {k : ℤ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    arithC k m n = 1 / (((2 * Nat.lcm m n).totient *
      (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) *
      d2arith m n k : ℕ) : ℝ) := by
  unfold arithC
  rw [ite_eq_right (by simp [hm, hn])]

theorem arithC_pos_of_ne_zero {k : ℤ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    0 < arithC k m n := by
  rw [arithC_apply_of_ne_zero hm hn]
  have hlcm : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hgcd : Nat.gcd m n ≠ 0 := by simp [Nat.gcd_eq_zero_iff, hm, hn]
  have htot : 0 < (2 * Nat.lcm m n).totient :=
    Nat.totient_pos.mpr (by positivity)
  have hden : 0 < (2 * Nat.lcm m n).totient *
      (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) * d2arith m n k :=
    Nat.mul_pos (Nat.mul_pos htot (Nat.mul_pos (oddPartN_pos hlcm)
      (oddPartN_pos hgcd))) (d2arith_pos m n k)
  positivity

/-- Majorant: since `d2arith ≥ 1`,
`arithC k m n ≤ 1/(φ(2l)·l_odd·gcd_odd)`. -/
theorem arithC_le_inv_base {k : ℤ} {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    arithC k m n ≤ 1 / (((2 * Nat.lcm m n).totient *
      (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) : ℕ) : ℝ) := by
  rw [arithC_apply_of_ne_zero hm hn]
  have hlcm : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hgcd : Nat.gcd m n ≠ 0 := by simp [Nat.gcd_eq_zero_iff, hm, hn]
  have hbase : 0 < (2 * Nat.lcm m n).totient *
      (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) :=
    Nat.mul_pos (Nat.totient_pos.mpr (by positivity))
      (Nat.mul_pos (oddPartN_pos hlcm) (oddPartN_pos hgcd))
  have hle : (2 * Nat.lcm m n).totient *
        (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) ≤
      (2 * Nat.lcm m n).totient *
        (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) * d2arith m n k :=
    Nat.le_mul_of_pos_right _ (d2arith_pos m n k)
  have hleR : (((2 * Nat.lcm m n).totient *
        (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) : ℕ) : ℝ) ≤
      (((2 * Nat.lcm m n).totient *
        (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) *
        d2arith m n k : ℕ) : ℝ) := by exact_mod_cast hle
  exact one_div_le_one_div_of_le (by exact_mod_cast hbase) hleR

/-- At `s = 1` (lcm odd) `d2arith` is the (T-sq) test on `k`:
1 if `|disc(sqfInt k)| ∣ 2·lcm m n`, else 2. -/
theorem d2arith_of_odd {m n : ℕ} (hm : Odd m) (hn : Odd n) (k : ℤ) :
    d2arith m n k =
      (if (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n then 1 else 2) := by
  have hm0 : m ≠ 0 := by obtain ⟨j, hj⟩ := hm; omega
  have hn0 : n ≠ 0 := by obtain ⟨j, hj⟩ := hn; omega
  have hlcm_ne : Nat.lcm m n ≠ 0 := by
    simp [Nat.lcm_eq_zero_iff, hm0, hn0]
  have h2not : ¬ (2 ∣ Nat.lcm m n) := by
    intro hdvd
    have hmul : 2 ∣ m * n := hdvd.trans (Nat.lcm_dvd_mul m n)
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hmul with h | h
    · exact (Nat.not_even_iff_odd.mpr hm) (even_iff_two_dvd.mpr h)
    · exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h)
  have hfact : (2 * Nat.lcm m n).factorization 2 = 1 := by
    rw [Nat.factorization_mul (by norm_num) hlcm_ne]
    simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
    rw [Nat.factorization_eq_zero_of_not_dvd h2not, add_zero]
  unfold d2arith
  rw [ite_eq_left hfact]

/-- Prime-pair specialization of the odd-lcm formula: for odd
primes `p, q`, `d2arith p q k` is 1 iff `|disc(sqfInt k)| ∣ 2·pq`
(when `p ≠ q`; for `p = q` read `2p`). -/
theorem d2arith_prime_prime_of_odd {p q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : q.Prime) (hq2 : q ≠ 2) (k : ℤ) :
    d2arith p q k =
      (if (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm p q then 1 else 2) :=
  d2arith_of_odd (hp.odd_of_ne_two hp2) (hq.odd_of_ne_two hq2) k

/-- `arithC` at `(1,1)`: `φ(2) = 1`, odd parts 1, so it is the
test value `1` or `1/2`. -/
theorem arithC_one_one (k : ℤ) :
    arithC k 1 1 =
      (if (quadDisc (sqfInt k)).natAbs ∣ 2 then (1 : ℝ) else 1 / 2) := by
  rw [arithC_apply_of_ne_zero one_ne_zero one_ne_zero,
    d2arith_of_odd odd_one odd_one]
  by_cases h : (quadDisc (sqfInt k)).natAbs ∣ 2 <;> simp [oddPartN, h]

set_option linter.style.haveILetI false in
/-- **`finC = arithC` on positive squarefree pairs** under `hk ≠ 0`
and universal `hr`: Phase 73's `finrank_KMN_eq_arithComplete`
transported to reals. -/
theorem finC_eq_arithC_of_sqf {k : ℤ} (hk : k ≠ 0) (hrk : HrAll k)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hm_sq : Squarefree m) (hn_sq : Squarefree n) :
    finC k m n = arithC k m n := by
  rw [finC_apply_of_ne_zero hm hn, arithC_apply_of_ne_zero hm hn]
  letI : NumberField (Fcyc m n k) := numberField_fcyc hm hn k
  letI : NumberField (KMN m n k) := numberField_KMN hm hn hk
  have hfr := finrank_KMN_eq_arithComplete hm hn hm_sq hn_sq hk
    (hr_of_HrAll hrk m n)
  rw [hfr]
  rfl

/-- Phase 74's density clauses (1–2), with the explicit density
`finC` (axes give level count 0, as in Phase 74). Stated as
components for the named witness `finC` so the δ-clause (Phase 75)
can be assembled for the same density function. -/
theorem finC_density_components {k : ℤ} (hk : k ≠ 0)
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk)) :
    (∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ finC k m n) ∧
    (∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ≤ M, ∀ n ≤ M,
      |(levelCountFour k X m n : ℝ) - finC k m n * (Nat.primeCounting X : ℝ)| ≤
        ε * (Nat.primeCounting X : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro m n hm1 hn1
    rw [finC_apply_of_ne_zero (by omega) (by omega)]
    positivity
  · intro M ε hε
    obtain ⟨X₀, hX₀⟩ :=
      sectorDensityUniform_ratio_of_forall_primeIdealTheoremHyp_KMN hk hPIT M hε
    refine ⟨max X₀ 2, fun X hX m hmM n hnM => ?_⟩
    have hX₀le : X₀ ≤ X := le_trans (le_max_left X₀ 2) hX
    have hX2 : 2 ≤ X := le_trans (le_max_right X₀ 2) hX
    have hπpos : (0 : ℝ) < (Nat.primeCounting X : ℝ) := by
      have h1 : 0 < Nat.primeCounting X := by
        have h2 : Nat.primeCounting 2 = 1 := by decide
        have h3 := Nat.monotone_primeCounting hX2
        omega
      exact_mod_cast h1
    have hπne : (Nat.primeCounting X : ℝ) ≠ 0 := ne_of_gt hπpos
    by_cases hz : m = 0 ∨ n = 0
    · have hlevel : levelCountFour k X m n = 0 := by
        rcases hz with rfl | rfl
        · exact levelCountFour_eq_zero_of_m_eq_zero
        · exact levelCountFour_eq_zero_of_n_eq_zero
      have hfin0 : finC k m n = 0 := by
        unfold finC
        rw [ite_eq_left hz]
      simp [hlevel, hfin0, mul_nonneg hε.le hπpos.le]
    · have hm0 : m ≠ 0 := fun h => hz (Or.inl h)
      have hn0 : n ≠ 0 := fun h => hz (Or.inr h)
      have hratio := hX₀ X hX₀le m hmM n hnM hm0 hn0
      rw [finC_apply_of_ne_zero hm0 hn0]
      have hfac : (levelCountFour k X m n : ℝ) -
            (1 / (Module.finrank ℚ (KMN m n k) : ℝ)) *
              (Nat.primeCounting X : ℝ) =
          (Nat.primeCounting X : ℝ) *
            ((levelCountFour k X m n : ℝ) / (Nat.primeCounting X : ℝ) -
              1 / (Module.finrank ℚ (KMN m n k) : ℝ)) := by
        field_simp
      rw [hfac, abs_mul, abs_of_pos hπpos]
      have hle := mul_le_mul_of_nonneg_left hratio hπpos.le
      rwa [mul_comm (Nat.primeCounting X : ℝ) ε] at hle

/-- Phase 74's density clauses packaged as `SectorSplitDensityFour`. -/
theorem sectorSplitDensityFour_finC {k : ℤ} (hk : k ≠ 0)
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk)) :
    SectorSplitDensityFour k :=
  ⟨finC k, finC_density_components hk hPIT⟩

/-- Primes up to `y`, exactly the index finset of the δ-clause. -/
def primeSetUpTo (y : ℕ) : Finset ℕ := (Finset.Icc 2 y).filter Nat.Prime

/-- The alternating sum over a finite set `P` of primes, with the
arithmetic density `arithC` (on prime-subset products this agrees
with `finC`: products are squarefree). -/
noncomputable def deltaSumOver (k : ℤ) (P : Finset ℕ) : ℝ :=
  ∑ S4 ∈ P.powerset, ∑ Sk ∈ P.powerset,
    (-1 : ℝ) ^ (S4.card + Sk.card) *
      arithC k (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ)

theorem prod_ne_zero_of_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)

theorem squarefree_prod_of_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    have hprim : ∀ p ∈ S, p.Prime :=
      fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hap : a.Prime := hS a (Finset.mem_insert_self a S)
    have hcop : Nat.Coprime a (∏ p ∈ S, p) := by
      rw [Nat.coprime_prod_right_iff]
      intro p hp
      have hpp : p.Prime := hprim p hp
      exact (Nat.coprime_primes hap hpp).mpr (fun h => ha (h ▸ hp))
    rw [Finset.prod_insert ha]
    exact (Nat.squarefree_mul hcop).mpr ⟨hap.squarefree, ih hprim⟩

/-- An odd-or-even prime not dividing `m` or `n` does not divide
their lcm. -/
theorem prime_not_dvd_lcm_of_not_dvd {r m n : ℕ} (hr : r.Prime)
    (hm : ¬ r ∣ m) (hn : ¬ r ∣ n) : ¬ r ∣ Nat.lcm m n := by
  intro hd
  have hmul : r ∣ m * n := hd.trans (Nat.lcm_dvd_mul m n)
  rcases (Nat.Prime.dvd_mul hr).mp hmul with h | h
  · exact hm h
  · exact hn h

/-- A prime distinct from every (prime) factor does not divide
their product. -/
theorem prime_not_dvd_prod_of_forall_ne {r : ℕ} {S : Finset ℕ} (hr : r.Prime)
    (hprime : ∀ p ∈ S, p.Prime) (h : ∀ p ∈ S, p ≠ r) :
    ¬ r ∣ ∏ p ∈ S, p := by
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty]
    intro hd
    have heq := Nat.dvd_one.mp hd
    have h2le := hr.two_le
    omega
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    intro hd
    rcases (Nat.Prime.dvd_mul hr).mp hd with h1 | h1
    · have hap : a.Prime := hprime a (Finset.mem_insert_self a S)
      have heq := (Nat.prime_dvd_prime_iff_eq hr hap).mp h1
      exact (h a (Finset.mem_insert_self a S)) heq.symm
    · exact ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => h p (Finset.mem_insert_of_mem hp)) h1

/-- `lcm (r·m) n = r·lcm m n` for a prime `r` dividing neither. -/
theorem lcm_prime_mul_left_eq {r m n : ℕ} (hr : r.Prime)
    (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n) :
    Nat.lcm (r * m) n = r * Nat.lcm m n := by
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd_iff.mpr
    exact ⟨mul_dvd_mul_left r (Nat.dvd_lcm_left m n),
      dvd_trans (Nat.dvd_lcm_right m n) (dvd_mul_left _ _)⟩
  · have hcop : Nat.Coprime r (Nat.lcm m n) :=
      (Nat.Prime.coprime_iff_not_dvd hr).mpr (prime_not_dvd_lcm_of_not_dvd hr h1 h2)
    apply hcop.mul_dvd_of_dvd_of_dvd
    · exact dvd_trans (dvd_mul_right r m) (Nat.dvd_lcm_left (r * m) n)
    · apply Nat.lcm_dvd_iff.mpr
      exact ⟨dvd_trans (dvd_mul_left m r) (Nat.dvd_lcm_left (r * m) n),
        Nat.dvd_lcm_right _ _⟩

/-- `lcm m (r·n) = r·lcm m n` for a prime `r` dividing neither. -/
theorem lcm_prime_mul_right_eq {r m n : ℕ} (hr : r.Prime)
    (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n) :
    Nat.lcm m (r * n) = r * Nat.lcm m n := by
  rw [Nat.lcm_comm m (r * n), lcm_prime_mul_left_eq hr h2 h1, Nat.lcm_comm n m]

/-- `lcm (r·m) (r·n) = r·lcm m n` for a prime `r` dividing neither. -/
theorem lcm_prime_mul_both_eq {r m n : ℕ} (hr : r.Prime)
    (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n) :
    Nat.lcm (r * m) (r * n) = r * Nat.lcm m n := by
  apply Nat.dvd_antisymm
  · apply Nat.lcm_dvd_iff.mpr
    exact ⟨mul_dvd_mul_left r (Nat.dvd_lcm_left m n),
      mul_dvd_mul_left r (Nat.dvd_lcm_right m n)⟩
  · have hcop : Nat.Coprime r (Nat.lcm m n) :=
      (Nat.Prime.coprime_iff_not_dvd hr).mpr (prime_not_dvd_lcm_of_not_dvd hr h1 h2)
    apply hcop.mul_dvd_of_dvd_of_dvd
    · exact dvd_trans (dvd_mul_right r m) (Nat.dvd_lcm_left (r * m) (r * n))
    · apply Nat.lcm_dvd_iff.mpr
      exact ⟨dvd_trans (dvd_mul_left m r) (Nat.dvd_lcm_left (r * m) (r * n)),
        dvd_trans (dvd_mul_left n r) (Nat.dvd_lcm_right (r * m) (r * n))⟩

/-- `gcd (r·m) n = gcd m n` for a prime `r ∤ n`. -/
theorem gcd_prime_mul_left_cancel {r m n : ℕ} (hr : r.Prime)
    (h2 : ¬ r ∣ n) : Nat.gcd (r * m) n = Nat.gcd m n := by
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · have hcop_rn : Nat.Coprime r n :=
        (Nat.Prime.coprime_iff_not_dvd hr).mpr h2
      have hcop_dr : Nat.Coprime (Nat.gcd (r * m) n) r :=
        (hcop_rn.coprime_dvd_right (Nat.gcd_dvd_right (r * m) n)).symm
      exact (hcop_dr.dvd_mul_left).mp (Nat.gcd_dvd_left (r * m) n)
    · exact Nat.gcd_dvd_right _ _
  · apply Nat.dvd_gcd
    · exact dvd_trans (Nat.gcd_dvd_left m n) (dvd_mul_left m r)
    · exact Nat.gcd_dvd_right _ _

/-- `gcd m (r·n) = gcd m n` for a prime `r ∤ m`. -/
theorem gcd_prime_mul_right_cancel {r m n : ℕ} (hr : r.Prime)
    (h1 : ¬ r ∣ m) : Nat.gcd m (r * n) = Nat.gcd m n := by
  rw [Nat.gcd_comm m (r * n), gcd_prime_mul_left_cancel hr h1, Nat.gcd_comm n m]

/-- Odd part of `r·t` for an odd prime `r`: `r` times the odd part of `t`. -/
theorem oddPartN_mul_prime {r t : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (ht : t ≠ 0) :
    oddPartN (r * t) = r * oddPartN t := by
  have hfact : (r * t).factorization 2 = t.factorization 2 := by
    rw [Nat.factorization_mul hr.ne_zero ht]
    simp only [Finsupp.add_apply]
    have h0 : r.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hd
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd
      exact hr2 heq.symm)
    rw [h0, zero_add]
  have ht_eq : t = 2 ^ (t.factorization 2) * (t / 2 ^ (t.factorization 2)) :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd t 2)).symm
  unfold oddPartN
  rw [hfact]
  have hshow : r * t = 2 ^ (t.factorization 2) *
      (r * (t / 2 ^ (t.factorization 2))) := by
    nth_rewrite 1 [ht_eq]
    ring
  conv_lhs => rw [hshow]
  rw [Nat.mul_div_cancel_left _ (Nat.pow_pos (by norm_num : (0 : ℕ) < 2))]

/-- `φ(2·r·l) = φ(2·l)·(r-1)` for an odd prime `r ∤ l`. -/
theorem totient_two_mul_prime {r l : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hrl : ¬ r ∣ l) : (2 * (r * l)).totient = (2 * l).totient * (r - 1) := by
  have hnot : ¬ r ∣ 2 * l := by
    intro hd
    rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
    · have heq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
      exact hr2 heq
    · exact hrl h
  have hcop : Nat.Coprime r (2 * l) :=
    (Nat.Prime.coprime_iff_not_dvd hr).mpr hnot
  have heq : 2 * (r * l) = r * (2 * l) := by ring
  rw [heq, Nat.totient_mul hcop, Nat.totient_prime hr, mul_comm]

/-- **`d2`-invariance at a prime.** `d2arith` does not change when
`m` and/or `n` is multiplied by `r` (for all positive `m, n` prime
to `r`). Proved in §d2-invariance below from `¬ r ∣ k.natAbs`;
stated here as the exact interface the ratio/insertion lemmas use. -/
def D2InvAtPrime (k : ℤ) (r : ℕ) : Prop :=
  ∀ {m n : ℕ}, m ≠ 0 → n ≠ 0 → ¬ r ∣ m → ¬ r ∣ n →
    d2arith (r * m) n k = d2arith m n k ∧
    d2arith m (r * n) k = d2arith m n k ∧
    d2arith (r * m) (r * n) k = d2arith m n k

theorem arithDenom_mul_left_prime {k : ℤ} {r m n : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n)
    (hd2 : d2arith (r * m) n k = d2arith m n k) :
    (2 * Nat.lcm (r * m) n).totient *
        (oddPartN (Nat.lcm (r * m) n) * oddPartN (Nat.gcd (r * m) n)) *
        d2arith (r * m) n k =
      ((2 * Nat.lcm m n).totient *
        (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) *
        d2arith m n k) * ((r - 1) * r) := by
  have hlcm0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  rw [lcm_prime_mul_left_eq hr h1 h2, gcd_prime_mul_left_cancel hr h2, hd2,
    totient_two_mul_prime hr hr2 (prime_not_dvd_lcm_of_not_dvd hr h1 h2),
    oddPartN_mul_prime hr hr2 hlcm0]
  ring

theorem arithDenom_mul_right_prime {k : ℤ} {r m n : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n)
    (hd2 : d2arith m (r * n) k = d2arith m n k) :
    (2 * Nat.lcm m (r * n)).totient *
        (oddPartN (Nat.lcm m (r * n)) * oddPartN (Nat.gcd m (r * n))) *
        d2arith m (r * n) k =
      ((2 * Nat.lcm m n).totient *
        (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) *
        d2arith m n k) * ((r - 1) * r) := by
  have hlcm0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  rw [lcm_prime_mul_right_eq hr h1 h2, gcd_prime_mul_right_cancel hr h1, hd2,
    totient_two_mul_prime hr hr2 (prime_not_dvd_lcm_of_not_dvd hr h1 h2),
    oddPartN_mul_prime hr hr2 hlcm0]
  ring

theorem arithDenom_mul_both_prime {k : ℤ} {r m n : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n)
    (hd2 : d2arith (r * m) (r * n) k = d2arith m n k) :
    (2 * Nat.lcm (r * m) (r * n)).totient *
        (oddPartN (Nat.lcm (r * m) (r * n)) *
          oddPartN (Nat.gcd (r * m) (r * n))) *
        d2arith (r * m) (r * n) k =
      ((2 * Nat.lcm m n).totient *
        (oddPartN (Nat.lcm m n) * oddPartN (Nat.gcd m n)) *
        d2arith m n k) * ((r - 1) * r * r) := by
  have hlcm0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hgcd0 : Nat.gcd m n ≠ 0 := by simp [Nat.gcd_eq_zero_iff, hm, hn]
  rw [lcm_prime_mul_both_eq hr h1 h2, Nat.gcd_mul_left, hd2,
    totient_two_mul_prime hr hr2 (prime_not_dvd_lcm_of_not_dvd hr h1 h2),
    oddPartN_mul_prime hr hr2 hlcm0, oddPartN_mul_prime hr hr2 hgcd0]
  ring

theorem arithC_mul_left_prime {k : ℤ} {r m n : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n)
    (hd2 : d2arith (r * m) n k = d2arith m n k) :
    arithC k (r * m) n =
      arithC k m n * (1 / (((r : ℝ) - 1) * (r : ℝ))) := by
  have hr1 : 1 ≤ r := hr.one_lt.le
  have e1 := arithC_apply_of_ne_zero (k := k) (m := r * m) (n := n)
    (mul_ne_zero hr.ne_zero hm) hn
  have e2 := arithC_apply_of_ne_zero (k := k) (m := m) (n := n) hm hn
  rw [e1, e2, arithDenom_mul_left_prime hr hr2 hm hn h1 h2 hd2]
  simp only [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one, one_div, mul_inv]

theorem arithC_mul_right_prime {k : ℤ} {r m n : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n)
    (hd2 : d2arith m (r * n) k = d2arith m n k) :
    arithC k m (r * n) =
      arithC k m n * (1 / (((r : ℝ) - 1) * (r : ℝ))) := by
  have hr1 : 1 ≤ r := hr.one_lt.le
  rw [arithC_apply_of_ne_zero hm (mul_ne_zero hr.ne_zero hn),
    arithC_apply_of_ne_zero hm hn,
    arithDenom_mul_right_prime hr hr2 hm hn h1 h2 hd2]
  simp only [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one, one_div, mul_inv]

theorem arithC_mul_both_prime {k : ℤ} {r m n : ℕ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n)
    (hd2 : d2arith (r * m) (r * n) k = d2arith m n k) :
    arithC k (r * m) (r * n) =
      arithC k m n * (1 / (((r : ℝ) - 1) * (r : ℝ) ^ 2)) := by
  have hr1 : 1 ≤ r := hr.one_lt.le
  have hcast : (((r - 1) * r * r : ℕ) : ℝ) = ((r : ℝ) - 1) * (r : ℝ) ^ 2 := by
    simp only [Nat.cast_mul, Nat.cast_sub hr1, Nat.cast_one]
    ring
  rw [arithC_apply_of_ne_zero (mul_ne_zero hr.ne_zero hm)
      (mul_ne_zero hr.ne_zero hn), arithC_apply_of_ne_zero hm hn,
    arithDenom_mul_both_prime hr hr2 hm hn h1 h2 hd2]
  simp only [Nat.cast_mul, hcast, one_div, mul_inv]

/-- The local factor at an odd prime: `1 - 2/((r-1)r) + 1/((r-1)r²)`. -/
noncomputable def localFactor (r : ℕ) : ℝ :=
  1 - 2 / (((r : ℝ) - 1) * (r : ℝ)) + 1 / (((r : ℝ) - 1) * (r : ℝ) ^ 2)

/-- Local-factor estimates: `1 - L_r = (2r-1)/(r²(r-1)) ∈ [0, 3/r²]`
and `L_r > 0` (indeed `L_r ≥ 2/3` for `r ≥ 3`). -/
theorem localFactor_spec {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) :
    0 ≤ 1 - localFactor r ∧ 1 - localFactor r ≤ 3 / (r : ℝ) ^ 2 ∧
      0 < localFactor r := by
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hr3R : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
  have hrR : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1R : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hid' : 1 - localFactor r =
      (2 * (r : ℝ) - 1) / ((r : ℝ) ^ 2 * ((r : ℝ) - 1)) := by
    unfold localFactor
    field_simp [hrR.ne', hr1R.ne']
    ring
  have hnn : 0 ≤ 1 - localFactor r := by
    rw [hid']
    exact div_nonneg (by linarith) (mul_nonneg (pow_nonneg hrR.le 2) hr1R.le)
  have hle : 1 - localFactor r ≤ 3 / (r : ℝ) ^ 2 := by
    rw [hid', div_le_iff₀ (mul_pos (pow_pos hrR 2) hr1R)]
    have hcan : (3 / (r : ℝ) ^ 2) * ((r : ℝ) ^ 2 * ((r : ℝ) - 1)) =
        3 * ((r : ℝ) - 1) := by
      field_simp
    rw [hcan]
    linarith [hr3R]
  have hlt : (3 : ℝ) / (r : ℝ) ^ 2 ≤ 1 / 3 := by
    have h9 : (9 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith [hr3R]
    have hle39 : (3 : ℝ) / (r : ℝ) ^ 2 ≤ 3 / 9 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) h9
    have h39 : (3 : ℝ) / 9 = 1 / 3 := by norm_num
    linarith
  refine ⟨hnn, hle, ?_⟩
  linarith

/-- **Insertion step.** Adjoining one good odd prime `r` multiplies
the alternating sum by `L_r`: the four choices (in neither set, in
`S₄` only, in `S_k` only, in both) contribute factors
`1, -1/((r-1)r), -1/((r-1)r), +1/((r-1)r²)`. -/
theorem deltaSumOver_insert_prime {k : ℤ} {r : ℕ} {P : Finset ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hrP : r ∉ P)
    (hP : ∀ p ∈ P, p.Prime) (hD2 : D2InvAtPrime k r) :
    deltaSumOver k (insert r P) = localFactor r * deltaSumOver k P := by
  classical
  have hprod_ne : ∀ S ∈ P.powerset, (∏ ℓ ∈ S, ℓ) ≠ 0 :=
    fun S hS => prod_ne_zero_of_prime
      (fun p hp => hP p ((Finset.mem_powerset.mp hS) hp))
  have hprod_ndvd : ∀ S ∈ P.powerset, ¬ r ∣ ∏ ℓ ∈ S, ℓ := by
    intro S hS
    apply prime_not_dvd_prod_of_forall_ne hr
    · intro p hp
      exact hP p ((Finset.mem_powerset.mp hS) hp)
    · intro p hp hpr
      subst hpr
      exact hrP ((Finset.mem_powerset.mp hS) hp)
  have key : ∀ S4 ∈ P.powerset, ∀ Sk ∈ P.powerset,
      ((-1 : ℝ) ^ (S4.card + Sk.card) *
        arithC k (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) +
      (-1 : ℝ) ^ (S4.card + (insert r Sk).card) *
        arithC k (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ insert r Sk, ℓ)) +
      ((-1 : ℝ) ^ ((insert r S4).card + Sk.card) *
        arithC k (∏ ℓ ∈ insert r S4, ℓ) (∏ ℓ ∈ Sk, ℓ) +
      (-1 : ℝ) ^ ((insert r S4).card + (insert r Sk).card) *
        arithC k (∏ ℓ ∈ insert r S4, ℓ) (∏ ℓ ∈ insert r Sk, ℓ)) =
      localFactor r * ((-1 : ℝ) ^ (S4.card + Sk.card) *
        arithC k (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ)) := by
    intro S4 hS4 Sk hSk
    have hr4 : r ∉ S4 := fun h => hrP ((Finset.mem_powerset.mp hS4) h)
    have hrk : r ∉ Sk := fun h => hrP ((Finset.mem_powerset.mp hSk) h)
    have hm4 := hprod_ne S4 hS4
    have hmk := hprod_ne Sk hSk
    have hnd4 := hprod_ndvd S4 hS4
    have hndk := hprod_ndvd Sk hSk
    obtain ⟨e1, e2, e3⟩ := hD2 hm4 hmk hnd4 hndk
    rw [Finset.prod_insert hr4, Finset.prod_insert hrk,
      Finset.card_insert_of_notMem hr4, Finset.card_insert_of_notMem hrk,
      arithC_mul_left_prime hr hr2 hm4 hmk hnd4 hndk e1,
      arithC_mul_right_prime hr hr2 hm4 hmk hnd4 hndk e2,
      arithC_mul_both_prime hr hr2 hm4 hmk hnd4 hndk e3]
    have hs4 : (-1 : ℝ) ^ ((S4.card + 1) + Sk.card) =
        -(-1 : ℝ) ^ (S4.card + Sk.card) := by
      rw [show (S4.card + 1) + Sk.card = (S4.card + Sk.card) + 1 by ring,
        pow_succ]
      simp
    have hsk : (-1 : ℝ) ^ (S4.card + (Sk.card + 1)) =
        -(-1 : ℝ) ^ (S4.card + Sk.card) := by
      rw [show S4.card + (Sk.card + 1) = (S4.card + Sk.card) + 1 by ring,
        pow_succ]
      simp
    have hs2 : (-1 : ℝ) ^ ((S4.card + 1) + (Sk.card + 1)) =
        (-1 : ℝ) ^ (S4.card + Sk.card) := by
      rw [show (S4.card + 1) + (Sk.card + 1) = (S4.card + Sk.card) + 2 by ring,
        pow_add]
      norm_num
    rw [hs4, hsk, hs2]
    unfold localFactor
    ring
  unfold deltaSumOver
  simp only [Finset.sum_powerset_insert hrP]
  simp only [← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S4 hS4
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro Sk hSk
  exact key S4 hS4 Sk hSk

/-- **Product form over a finset of good primes.** Adjoining a
whole finset `T` of good odd primes (disjoint from `P`) multiplies
the sum by `∏_{r ∈ T} L_r`. -/
theorem deltaSumOver_union_prod {k : ℤ} {P T : Finset ℕ}
    (hdisj : Disjoint P T) (hP : ∀ p ∈ P, p.Prime)
    (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2) (hgood : ∀ q ∈ T, D2InvAtPrime k q) :
    deltaSumOver k (P ∪ T) =
      deltaSumOver k P * ∏ q ∈ T, localFactor q := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert q T hqT ih =>
    have hqP : q ∉ P := by
      intro hqmem
      exact Finset.disjoint_left.mp hdisj hqmem (Finset.mem_insert_self q T)
    have hdisjT : Disjoint P T :=
      hdisj.mono_right (Finset.subset_insert q T)
    have hTprime : ∀ p ∈ T, p.Prime :=
      fun p hp => (hT p (Finset.mem_insert_of_mem hp)).1
    have hT2 : ∀ p ∈ T, p.Prime ∧ p ≠ 2 :=
      fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hgoodT : ∀ p ∈ T, D2InvAtPrime k p :=
      fun p hp => hgood p (Finset.mem_insert_of_mem hp)
    have hqprime : q.Prime := (hT q (Finset.mem_insert_self q T)).1
    have hq2 : q ≠ 2 := (hT q (Finset.mem_insert_self q T)).2
    have hqgood : D2InvAtPrime k q := hgood q (Finset.mem_insert_self q T)
    have hunion : P ∪ insert q T = insert q (P ∪ T) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto
    have hprimeUT : ∀ p ∈ P ∪ T, p.Prime := by
      intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact hP p hp
      · exact hTprime p hp
    have hqUT : q ∉ P ∪ T := by
      simp only [Finset.mem_union, not_or]
      exact ⟨hqP, hqT⟩
    rw [hunion, deltaSumOver_insert_prime hqprime hq2 hqUT hprimeUT hqgood,
      ih hdisjT hT2 hgoodT, Finset.prod_insert hqT]
    ring

/-- Finite Weierstrass bound: `1 - Σ aᵢ ≤ ∏ (1 - aᵢ)` for
`aᵢ ∈ [0,1]`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} {s : Finset ι} {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i ∧ a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.prod_insert hb]
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hb0 : 0 ≤ a b := (ha b (Finset.mem_insert_self b s)).1
    have hb1 : a b ≤ 1 := (ha b (Finset.mem_insert_self b s)).2
    have hnn : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg (fun i hi => (ha i (Finset.mem_insert_of_mem hi)).1)
    have hmul := mul_le_mul_of_nonneg_left ih' (show (0 : ℝ) ≤ 1 - a b by linarith)
    have hid : (1 - a b) * (1 - ∑ i ∈ s, a i) =
        1 - (a b + ∑ i ∈ s, a i) + a b * ∑ i ∈ s, a i := by ring
    have hnn2 : 0 ≤ a b * ∑ i ∈ s, a i := mul_nonneg hb0 hnn
    linarith

/-- Telescoping bound: `Σ_{n=a+1}^{b} 3/n² ≤ 3/a - 3/b` (each term
`3/n² ≤ 3/(n(n-1)) = 3/(n-1) - 3/n`-type step, summed). -/
theorem sum_Icc_three_div_sq_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc (a + 1) b, (3 : ℝ) / (n : ℝ) ^ 2 ≤
      3 / (a : ℝ) - 3 / (b : ℝ) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hb1 : 1 ≤ b := le_trans ha hab
    rw [Finset.sum_Icc_succ_top (by omega : a + 1 ≤ b + 1)]
    have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hcast : (((b + 1 : ℕ)) : ℝ) = (b : ℝ) + 1 := by push_cast; ring
    have hterm : (3 : ℝ) / (((b + 1 : ℕ)) : ℝ) ^ 2 ≤
        3 / (b : ℝ) - 3 / (((b + 1 : ℕ)) : ℝ) := by
      rw [hcast]
      have hId : 3 / (b : ℝ) - 3 / ((b : ℝ) + 1) =
          3 / ((b : ℝ) * ((b : ℝ) + 1)) := by
        field_simp
        ring
      rw [hId]
      apply div_le_div_of_nonneg_left (by norm_num)
        (mul_pos hbR (by linarith))
      nlinarith [hbR]
    linarith [ih, hterm]

/-- Primes in `(a, b]`. -/
def primesBetween (a b : ℕ) : Finset ℕ :=
  (Finset.Icc (a + 1) b).filter Nat.Prime

theorem primeSetUpTo_eq_union {Y y : ℕ} (h : Y ≤ y) :
    primeSetUpTo y = primeSetUpTo Y ∪ primesBetween Y y := by
  ext p
  simp only [primeSetUpTo, primesBetween, Finset.mem_union, Finset.mem_filter,
    Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h2, hpy⟩, hp⟩
    by_cases hpY : p ≤ Y
    · exact Or.inl ⟨⟨h2, hpY⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, hpy⟩, hp⟩
  · rintro (⟨⟨h2, hpY⟩, hp⟩ | ⟨⟨h1, hpy⟩, hp⟩)
    · exact ⟨⟨h2, le_trans hpY h⟩, hp⟩
    · exact ⟨⟨hp.two_le, hpy⟩, hp⟩

theorem disjoint_primeSetUpTo_primesBetween {a b : ℕ} :
    Disjoint (primeSetUpTo a) (primesBetween a b) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hp1
  simp only [primesBetween, Finset.mem_filter, Finset.mem_Icc] at hp2
  omega

theorem mem_primesBetween_prime {a b q : ℕ} (hq : q ∈ primesBetween a b) :
    q.Prime ∧ a < q ∧ q ≤ b := by
  simp only [primesBetween, Finset.mem_filter, Finset.mem_Icc] at hq
  exact ⟨hq.2, hq.1.1, hq.1.2⟩

/-- Tail bound for the local-factor defects over primes in `(a, b]`. -/
theorem sum_one_sub_localFactor_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    ∑ q ∈ primesBetween a b, (1 - localFactor q) ≤ 3 / (a : ℝ) := by
  calc ∑ q ∈ primesBetween a b, (1 - localFactor q)
      ≤ ∑ q ∈ primesBetween a b, (3 : ℝ) / (q : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨hqprime, hqa, -⟩ := mem_primesBetween_prime hq
        have hq2 : q ≠ 2 := by
          intro h
          have hqa' := hqa
          omega
        exact (localFactor_spec hqprime hq2).2.1
    _ ≤ ∑ n ∈ Finset.Icc (a + 1) b, (3 : ℝ) / (n : ℝ) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [primesBetween, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
          exact hx.1
        · intro x _ _
          exact div_nonneg (by norm_num) (pow_nonneg (Nat.cast_nonneg x) 2)
    _ ≤ 3 / (a : ℝ) - 3 / (b : ℝ) := sum_Icc_three_div_sq_le (by omega) hab
    _ ≤ 3 / (a : ℝ) := by
        have : (0 : ℝ) ≤ 3 / (b : ℝ) :=
          div_nonneg (by norm_num) (Nat.cast_nonneg b)
        linarith

/-- Uniform lower bound `∏_{a<q≤b} L_q ≥ 1/2` for `a ≥ 6`. -/
theorem prod_localFactor_ge_half {a b : ℕ} (ha : 6 ≤ a) (hab : a ≤ b) :
    (1 : ℝ) / 2 ≤ ∏ q ∈ primesBetween a b, localFactor q := by
  have ha1 : 2 ≤ a := by omega
  have hsum : ∑ q ∈ primesBetween a b, (1 - localFactor q) ≤ 1 / 2 := by
    refine le_trans (sum_one_sub_localFactor_le ha1 hab) ?_
    have haR : (6 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have ha0 : (0 : ℝ) < (a : ℝ) := by linarith
    rw [div_le_iff₀ ha0]
    linarith
  have hge := one_sub_sum_le_prod_one_sub
    (s := primesBetween a b) (a := fun q => 1 - localFactor q) (by
      intro q hq
      obtain ⟨hqprime, hqa, -⟩ := mem_primesBetween_prime hq
      have hq2 : q ≠ 2 := by omega
      exact ⟨(localFactor_spec hqprime hq2).1, by
        have := (localFactor_spec hqprime hq2).2.2
        linarith⟩)
  have hprod_eq : ∏ q ∈ primesBetween a b, localFactor q =
      ∏ q ∈ primesBetween a b, (1 - (1 - localFactor q)) := by
    apply Finset.prod_congr rfl
    intro q _
    ring_nf
  rw [hprod_eq]
  linarith

/-- The δ-clause sum with `finC` equals the arithmetic alternating
sum: subset products of primes are positive squarefree, so Phase 73
applies termwise. -/
theorem finDeltaSum_eq_deltaSumOver {k : ℤ} (hk : k ≠ 0) (hrk : HrAll k)
    (y : ℕ) :
    (∑ S4 ∈ (primeSetUpTo y).powerset, ∑ Sk ∈ (primeSetUpTo y).powerset,
      (-1 : ℝ) ^ (S4.card + Sk.card) *
        finC k (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ)) =
      deltaSumOver k (primeSetUpTo y) := by
  unfold deltaSumOver
  apply Finset.sum_congr rfl
  intro S4 hS4
  apply Finset.sum_congr rfl
  intro Sk hSk
  have hprime4 : ∀ p ∈ S4, p.Prime := by
    intro p hp
    have hpP := (Finset.mem_powerset.mp hS4) hp
    simp only [primeSetUpTo, Finset.mem_filter] at hpP
    exact hpP.2
  have hprimek : ∀ p ∈ Sk, p.Prime := by
    intro p hp
    have hpP := (Finset.mem_powerset.mp hSk) hp
    simp only [primeSetUpTo, Finset.mem_filter] at hpP
    exact hpP.2
  rw [finC_eq_arithC_of_sqf hk hrk (prod_ne_zero_of_prime hprime4)
    (prod_ne_zero_of_prime hprimek) (squarefree_prod_of_prime hprime4)
    (squarefree_prod_of_prime hprimek)]

/-- **The δ-positivity clause** for the density `finC`: exactly the
third component of `SectorSplitHypFour`, with `primeSetUpTo`
unfolding to the clause's index finset. -/
def DeltaPosFour (k : ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, δ ≤
    ∑ S4 ∈ (primeSetUpTo y₁).powerset,
    ∑ Sk ∈ (primeSetUpTo y₁).powerset,
      (-1 : ℝ) ^ (S4.card + Sk.card) * finC k (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ)

/-- **Named tail/base hypothesis (Phase 75 residual).** Some finite
base sum at `yB ≥ 2` is positive, and every prime `q > yB` is
`d2`-invariant. The second part is proved below from `q ∤ k`
(`d2InvAtPrime_of_not_dvd`); the first part — positivity of one
finite alternating sum, in the `R_k`-enumeration sense of Phase 43
§5 — is the exact remaining input, named here with no silent
assumption. -/
def DeltaTailHypFour (k : ℤ) : Prop :=
  ∃ yB : ℕ, 2 ≤ yB ∧ 0 < deltaSumOver k (primeSetUpTo yB) ∧
    ∀ q : ℕ, q.Prime → yB < q → D2InvAtPrime k q

/-- **δ-positivity from the named tail hypothesis**: factor off
primes `> yB` (local factors `L_q ∈ (0,1)` with summable defects),
take the uniform constant `δ(Y)/2` at a threshold `Y ≥ max yB 6`. -/
theorem deltaPosFour_of_deltaTailHypFour {k : ℤ} (hk : k ≠ 0)
    (hrk : HrAll k) (hTail : DeltaTailHypFour k) :
    DeltaPosFour k := by
  classical
  obtain ⟨yB, hyB2, hbase, hgood⟩ := hTail
  set Y := max yB 6 with hYdef
  have hYb : yB ≤ Y := le_max_left yB 6
  have hY6 : 6 ≤ Y := le_max_right yB 6
  have hsplitY : deltaSumOver k (primeSetUpTo Y) =
      deltaSumOver k (primeSetUpTo yB) *
        ∏ q ∈ primesBetween yB Y, localFactor q := by
    rw [primeSetUpTo_eq_union hYb]
    apply deltaSumOver_union_prod disjoint_primeSetUpTo_primesBetween
    · intro p hp
      simp only [primeSetUpTo, Finset.mem_filter] at hp
      exact hp.2
    · intro q hq
      obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
      exact ⟨hqprime, by omega⟩
    · intro q hq
      obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
      exact hgood q hqprime hqgt
  have hYpos : 0 < deltaSumOver k (primeSetUpTo Y) := by
    rw [hsplitY]
    apply mul_pos hbase
    apply Finset.prod_pos
    intro q hq
    obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
    have hq2 : q ≠ 2 := by omega
    exact (localFactor_spec hqprime hq2).2.2
  refine ⟨deltaSumOver k (primeSetUpTo Y) / 2, div_pos hYpos (by norm_num),
    Y, by omega, fun y1 hy1 => ?_⟩
  rw [finDeltaSum_eq_deltaSumOver hk hrk y1]
  have hsplit : deltaSumOver k (primeSetUpTo y1) =
      deltaSumOver k (primeSetUpTo Y) *
        ∏ q ∈ primesBetween Y y1, localFactor q := by
    rw [primeSetUpTo_eq_union hy1]
    apply deltaSumOver_union_prod disjoint_primeSetUpTo_primesBetween
    · intro p hp
      simp only [primeSetUpTo, Finset.mem_filter] at hp
      exact hp.2
    · intro q hq
      obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
      exact ⟨hqprime, by omega⟩
    · intro q hq
      obtain ⟨hqprime, hqgt, -⟩ := mem_primesBetween_prime hq
      exact hgood q hqprime (by omega)
  have hprodge := prod_localFactor_ge_half hY6 hy1
  calc deltaSumOver k (primeSetUpTo Y) / 2
      = deltaSumOver k (primeSetUpTo Y) * (1 / 2) := by ring
    _ ≤ deltaSumOver k (primeSetUpTo Y) *
          ∏ q ∈ primesBetween Y y1, localFactor q :=
        mul_le_mul_of_nonneg_left hprodge hYpos.le
    _ = deltaSumOver k (primeSetUpTo y1) := hsplit.symm

/-- **Headline: `SectorSplitHypFour` assembled.** Under `k ≠ 0`,
universal `hr` (`HrAll`), `∀`-PIT for all fields `K_{m,n}`, and the
named finite-base/tail hypothesis `DeltaTailHypFour`, the density
`finC` satisfies all three clauses of `SectorSplitHypFour`:
density (Phase 74 components), uniformity (Phase 74), and
δ-positivity (this phase). -/
theorem sectorSplitHypFour_of_deltaTailHypFour {k : ℤ} (hk : k ≠ 0)
    (hrk : HrAll k)
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk))
    (hTail : DeltaTailHypFour k) :
    SectorSplitHypFour k := by
  obtain ⟨hpos, hlim⟩ := finC_density_components hk hPIT
  obtain ⟨δ, hδ, y₀s, hy₀s, hδsum⟩ :=
    deltaPosFour_of_deltaTailHypFour hk hrk hTail
  exact ⟨finC k, hpos, hlim, δ, hδ, y₀s, hy₀s, hδsum⟩

/-- Headline variant with the one-prime `hr` hypothesis `HrOne`
(some odd prime divisor of `k` has valuation 1). -/
theorem sectorSplitHypFour_of_hrOne_deltaTailHypFour {k : ℤ} (hk : k ≠ 0)
    (hrk : HrOne k)
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk))
    (hTail : DeltaTailHypFour k) :
    SectorSplitHypFour k :=
  sectorSplitHypFour_of_deltaTailHypFour hk (HrAll_of_HrOne hrk) hPIT hTail

/-- A prime dividing `sqfInt d` divides `d`. -/
theorem prime_dvd_natAbs_of_dvd_sqfInt_natAbs {q : ℕ} (hq : q.Prime)
    {d : ℤ} (hd : d ≠ 0) (h : q ∣ (sqfInt d).natAbs) : q ∣ d.natAbs := by
  rw [sqfInt_natAbs] at h
  by_contra hnd
  have hfact := hq.factorization_pos_of_dvd (sqfNat_ne_zero _) h
  have hnot : ¬ (q ∈ d.natAbs.primeFactors ∧ Odd (d.natAbs.factorization q)) :=
    fun hh => hnd (Nat.mem_primeFactors.mp hh.1).2.1
  rw [factorization_sqfNat (Int.natAbs_ne_zero.mpr hd), ite_eq_right hnot] at hfact
  simp at hfact

/-- For odd prime `r ∤ d`, `r` does not divide `|disc(sqfInt d)|`. -/
theorem not_prime_dvd_quadDisc_sqfInt {r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    {d : ℤ} (hd : d ≠ 0) (hrd : ¬ r ∣ d.natAbs) :
    ¬ r ∣ (quadDisc (sqfInt d)).natAbs := by
  intro hdvd
  have h1 := (prime_dvd_quadDisc_natAbs_iff hr hr2 (sqfInt d)).mp hdvd
  exact hrd (prime_dvd_natAbs_of_dvd_sqfInt_natAbs hr hd h1)

/-- For odd prime `r ∤ k`, `r` divides neither `k^e·2^f` (natAbs). -/
theorem not_prime_dvd_natAbs_pow_mul_pow_two {r : ℕ} {k : ℤ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hrk : ¬ r ∣ k.natAbs) (e f : ℕ) :
    ¬ r ∣ (k ^ e * (2 : ℤ) ^ f).natAbs := by
  intro hd
  simp only [Int.natAbs_mul, Int.natAbs_pow] at hd
  change r ∣ k.natAbs ^ e * 2 ^ f at hd
  rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
  · exact hrk (hr.prime.dvd_of_dvd_pow h)
  · have h2 := hr.prime.dvd_of_dvd_pow h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)

/-- `D ∣ 2·r·l ↔ D ∣ 2·l` when the prime `r ∤ D`. -/
theorem dvd_two_mul_prime_iff {r D l : ℕ} (hr : r.Prime) (hrD : ¬ r ∣ D) :
    D ∣ 2 * (r * l) ↔ D ∣ 2 * l := by
  have hcop : Nat.Coprime D r :=
    ((Nat.Prime.coprime_iff_not_dvd hr).mpr hrD).symm
  have heq : 2 * (r * l) = r * (2 * l) := by ring
  constructor
  · intro hd
    rw [heq] at hd
    exact (hcop.dvd_mul_left).mp hd
  · intro hd
    rw [heq]
    exact dvd_trans hd (dvd_mul_left (2 * l) r)

/-- Disc-divisibility transfer: if `sqfInt Y = sqfInt X` and
`r ∤ X`, then `disc(sqfInt Y) ∣ 2·r·l ↔ disc(sqfInt X) ∣ 2·l`. -/
theorem disc_dvd_two_mul_prime_iff {r : ℕ} {X Y : ℤ} {l : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hX : X ≠ 0) (hrX : ¬ r ∣ X.natAbs)
    (hsqf : sqfInt Y = sqfInt X) :
    (quadDisc (sqfInt Y)).natAbs ∣ 2 * (r * l) ↔
      (quadDisc (sqfInt X)).natAbs ∣ 2 * l := by
  rw [hsqf]
  exact dvd_two_mul_prime_iff hr
    (not_prime_dvd_quadDisc_sqfInt hr hr2 hX hrX)

/-- `sqfInt` is unchanged when an exponent of `k` is multiplied by
an odd number (the extra factor is a square). -/
theorem sqfInt_pow_mul_exp_prime {k : ℤ} (hk : k ≠ 0) {r e f : ℕ}
    (hr : Odd r) :
    sqfInt (k ^ (r * e) * (2 : ℤ) ^ f) = sqfInt (k ^ e * (2 : ℤ) ^ f) := by
  obtain ⟨s, rfl⟩ := hr
  have hform : k ^ ((2 * s + 1) * e) * (2 : ℤ) ^ f =
      (k ^ e * (2 : ℤ) ^ f) * (k ^ (s * e)) ^ 2 := by
    rw [show (2 * s + 1) * e = e + (s * e) * 2 by ring, pow_add, pow_mul]
    ring
  rw [hform, sqfInt_mul_sq (pow_ne_zero _ hk)]

/-- `sqfInt` is unchanged when the exponent of `2` is multiplied
by an odd number. -/
theorem sqfInt_mul_pow_two_exp_prime {k : ℤ} (_hk : k ≠ 0) {r e f : ℕ}
    (hr : Odd r) :
    sqfInt (k ^ e * (2 : ℤ) ^ (r * f)) = sqfInt (k ^ e * (2 : ℤ) ^ f) := by
  obtain ⟨s, rfl⟩ := hr
  have hform : k ^ e * (2 : ℤ) ^ ((2 * s + 1) * f) =
      (k ^ e * (2 : ℤ) ^ f) * ((2 : ℤ) ^ (s * f)) ^ 2 := by
    rw [show (2 * s + 1) * f = f + (s * f) * 2 by ring, pow_add, pow_mul]
    ring
  rw [hform, sqfInt_mul_sq (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))]

/-- `quarticArith (r·l) K ↔ quarticArith l K` for an odd prime
`r ∤ K`: every disc occurring is prime to `r`. -/
theorem quarticArith_prime_mul_iff {r l : ℕ} {K : ℤ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hK : K ≠ 0) (hrK : ¬ r ∣ K.natAbs) :
    quarticArith (r * l) K ↔ quarticArith l K := by
  have discIffs : ∀ t : ℤ, t ≠ 0 → K = sqfInt K * t ^ 2 →
      ((quadDisc (sqfInt t)).natAbs ∣ 2 * (r * l) ↔
        (quadDisc (sqfInt t)).natAbs ∣ 2 * l) ∧
      ((quadDisc (sqfInt (-t))).natAbs ∣ 2 * (r * l) ↔
        (quadDisc (sqfInt (-t))).natAbs ∣ 2 * l) ∧
      ((quadDisc (sqfInt (2 * ((t.natAbs : ℤ))))).natAbs ∣ 2 * (r * l) ↔
        (quadDisc (sqfInt (2 * ((t.natAbs : ℤ))))).natAbs ∣ 2 * l) := by
    intro t ht0 ht
    have hrt : ¬ r ∣ t.natAbs := by
      intro hd
      apply hrK
      rw [ht, Int.natAbs_mul, Int.natAbs_pow]
      exact dvd_trans (dvd_trans hd (dvd_pow_self t.natAbs (by norm_num : (2 : ℕ) ≠ 0)))
        (dvd_mul_left _ _)
    have hd1 := dvd_two_mul_prime_iff hr
      (not_prime_dvd_quadDisc_sqfInt hr hr2 ht0 hrt) (l := l)
      (D := (quadDisc (sqfInt t)).natAbs)
    have hd2 := dvd_two_mul_prime_iff hr
      (not_prime_dvd_quadDisc_sqfInt hr hr2 (neg_ne_zero.mpr ht0) (by
        rw [Int.natAbs_neg]; exact hrt)) (l := l)
      (D := (quadDisc (sqfInt (-t))).natAbs)
    have htAbs0 : t.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr ht0
    have hd3 : (quadDisc (sqfInt (2 * ((t.natAbs : ℤ))))).natAbs ∣ 2 * (r * l) ↔
        (quadDisc (sqfInt (2 * ((t.natAbs : ℤ))))).natAbs ∣ 2 * l := by
      apply dvd_two_mul_prime_iff hr
      apply not_prime_dvd_quadDisc_sqfInt hr hr2
      · exact mul_ne_zero (by norm_num) (by exact_mod_cast htAbs0)
      · intro hd
        rw [Int.natAbs_mul] at hd
        change r ∣ 2 * t.natAbs at hd
        rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
        · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
        · exact hrt h
    exact ⟨hd1, hd2, hd3⟩
  constructor
  · intro h
    obtain ⟨t, ht, hc⟩ := h
    have ht0 : t ≠ 0 := fun h0 => hK (by rw [ht, h0]; simp)
    obtain ⟨hd1, hd2, hd3⟩ := discIffs t ht0 ht
    refine ⟨t, ht, ?_⟩
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl (hd1.mp h2)
      · exact Or.inr (hd2.mp h2)
    · exact Or.inr ⟨h1, hd3.mp h2⟩
  · intro h
    obtain ⟨t, ht, hc⟩ := h
    have ht0 : t ≠ 0 := fun h0 => hK (by rw [ht, h0]; simp)
    obtain ⟨hd1, hd2, hd3⟩ := discIffs t ht0 ht
    refine ⟨t, ht, ?_⟩
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl (hd1.mpr h2)
      · exact Or.inr (hd2.mpr h2)
    · exact Or.inr ⟨h1, hd3.mpr h2⟩

/-- `(r·l)/(r·m) = l/m`. -/
theorem div_prime_mul_self {r l m : ℕ} (hr0 : 0 < r) :
    (r * l) / (r * m) = l / m :=
  Nat.mul_div_mul_left l m hr0

/-- `(r·l)/n = r·(l/n)` when `n ∣ l`. -/
theorem div_prime_mul_of_dvd {r l n : ℕ} (hn : n ∣ l) :
    (r * l) / n = r * (l / n) :=
  Nat.mul_div_assoc r hn

theorem not_prime_dvd_natAbs_pow {r : ℕ} {k : ℤ} (hr : r.Prime)
    (hr2 : r ≠ 2) (hrk : ¬ r ∣ k.natAbs) (e : ℕ) :
    ¬ r ∣ (k ^ e).natAbs := by
  simpa using not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk e 0

theorem disc_dvd_two_mul_prime_iff_self {r : ℕ} {X : ℤ} {l : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hX : X ≠ 0) (hrX : ¬ r ∣ X.natAbs) :
    (quadDisc (sqfInt X)).natAbs ∣ 2 * (r * l) ↔
      (quadDisc (sqfInt X)).natAbs ∣ 2 * l :=
  disc_dvd_two_mul_prime_iff hr hr2 hX hrX rfl

/-- **`d2arith` invariance under `m ↦ r·m`** for an odd prime
`r ∤ k`: the `s`-test, first factor, branch parities, quartic
tests and every disc test are unchanged (discs are prime to `r`,
and `sqfInt` exponents change only by the odd factor `r`). -/
theorem d2arith_prime_mul_left {r m n : ℕ} {k : ℤ} (hk : k ≠ 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrk : ¬ r ∣ k.natAbs)
    (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n) :
    d2arith (r * m) n k = d2arith m n k := by
  classical
  have hrodd : Odd r := hr.odd_of_ne_two hr2
  have hl' : Nat.lcm (r * m) n = r * Nat.lcm m n :=
    lcm_prime_mul_left_eq hr h1 h2
  have hl0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hfact : (2 * Nat.lcm (r * m) n).factorization 2 =
      (2 * Nat.lcm m n).factorization 2 := by
    rw [hl', show 2 * (r * Nat.lcm m n) = r * (2 * Nat.lcm m n) by ring,
      Nat.factorization_mul hr.ne_zero (by simp [hl0])]
    simp only [Finsupp.add_apply]
    have h0 : r.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hd
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd
      exact hr2 heq.symm)
    rw [h0, zero_add]
  have hq1 : Nat.lcm (r * m) n / (r * m) = Nat.lcm m n / m := by
    rw [hl']; exact div_prime_mul_self hr.pos
  have hq2 : Nat.lcm (r * m) n / n = r * (Nat.lcm m n / n) := by
    rw [hl']; exact div_prime_mul_of_dvd (Nat.dvd_lcm_right m n)
  have heven : Even (Nat.lcm (r * m) n / (r * m)) ↔ Even (Nat.lcm m n / m) := by
    rw [hq1]
  have hodd_m : Odd (Nat.lcm (r * m) n / (r * m)) ↔ Odd (Nat.lcm m n / m) := by
    rw [hq1]
  have hodd_n : Odd (Nat.lcm (r * m) n / n) ↔ Odd (Nat.lcm m n / n) := by
    rw [hq2, Nat.odd_mul]
    exact ⟨fun h => h.2, fun h => ⟨hrodd, h⟩⟩
  have heven_n : Even (Nat.lcm (r * m) n / n) ↔ Even (Nat.lcm m n / n) := by
    rw [hq2]
    constructor
    · intro h
      rw [Nat.even_mul] at h
      rcases h with h | h
      · exact absurd h (Nat.not_even_iff_odd.mpr hrodd)
      · exact h
    · intro h
      rw [Nat.even_mul]
      exact Or.inr h
  have h8 : (8 ∣ 2 * Nat.lcm (r * m) n) ↔ (8 ∣ 2 * Nat.lcm m n) := by
    rw [hl']
    apply dvd_two_mul_prime_iff hr
    intro hd
    have h23 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h23] at hd
    have h2dvd := hr.prime.dvd_of_dvd_pow hd
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2dvd)
  have hfirst : (Even (Nat.lcm (r * m) n / (r * m)) ∨ 8 ∣ 2 * Nat.lcm (r * m) n) ↔
      (Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n) :=
    or_congr heven h8
  have hr4k : ¬ r ∣ (4 * k).natAbs := by
    intro hd
    rw [Int.natAbs_mul] at hd
    change r ∣ 4 * k.natAbs at hd
    rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
    · have h22 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h22] at h
      have h2dvd := hr.prime.dvd_of_dvd_pow h
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2dvd)
    · exact hrk h
  have hsecond : d2SecondArith (r * m) n k = d2SecondArith m n k := by
    unfold d2SecondArith
    rw [hq1, hq2, hl']
    by_cases hB1 : Even (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n)
    · have hB1' : Even (Nat.lcm m n / m) ∧ Odd (r * (Nat.lcm m n / n)) :=
        ⟨hB1.1, Nat.odd_mul.mpr ⟨hrodd, hB1.2⟩⟩
      rw [ite_eq_left hB1', ite_eq_left hB1]
      have hqk := quarticArith_prime_mul_iff hr hr2 hk hrk (l := Nat.lcm m n)
        (K := k)
      have hd1 := disc_dvd_two_mul_prime_iff_self hr hr2 hk hrk
        (X := k) (l := Nat.lcm m n)
      have hd2 := disc_dvd_two_mul_prime_iff_self hr hr2 (neg_ne_zero.mpr hk)
        (by rw [Int.natAbs_neg]; exact hrk) (X := -k) (l := Nat.lcm m n)
      by_cases hq : quarticArith (r * Nat.lcm m n) k
      · rw [ite_eq_left hq, ite_eq_left (hqk.mp hq)]
      · rw [ite_eq_right hq, ite_eq_right (fun hh => hq (hqk.mpr hh))]
        by_cases hd : (quadDisc (sqfInt k)).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
            (quadDisc (sqfInt (-k))).natAbs ∣ 2 * (r * Nat.lcm m n)
        · have hd' : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n := by
            rcases hd with hd | hd
            · exact Or.inl (hd1.mp hd)
            · exact Or.inr (hd2.mp hd)
          rw [ite_eq_left hd, ite_eq_left hd']
        · have hd' : ¬ ((quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n) :=
            fun hh => hd (by
              rcases hh with hh | hh
              · exact Or.inl (hd1.mpr hh)
              · exact Or.inr (hd2.mpr hh))
          rw [ite_eq_right hd, ite_eq_right hd']
    · have hB1'' : ¬ (Even (Nat.lcm m n / m) ∧ Odd (r * (Nat.lcm m n / n))) :=
        fun hh => hB1 ⟨hh.1, (Nat.odd_mul.mp hh.2).2⟩
      rw [ite_eq_right hB1'', ite_eq_right hB1]
      by_cases hB2 : Odd (Nat.lcm m n / m) ∧ Even (Nat.lcm m n / n)
      · have hB2' : Odd (Nat.lcm m n / m) ∧ Even (r * (Nat.lcm m n / n)) :=
          ⟨hB2.1, Nat.even_mul.mpr (Or.inr hB2.2)⟩
        rw [ite_eq_left hB2', ite_eq_left hB2]
        obtain ⟨t, ht⟩ := hB2.2
        have hv : Nat.lcm m n / n = 2 * t := by omega
        have hv2 : (r * (Nat.lcm m n / n)) / 2 = r * ((Nat.lcm m n / n) / 2) := by
          nth_rewrite 1 [hv]
          rw [show r * (2 * t) = 2 * (r * t) by ring,
            Nat.mul_div_cancel_left _ (by norm_num : (0 : ℕ) < 2)]
          nth_rewrite 1 [hv]
          rw [Nat.mul_div_cancel_left _ (by norm_num : (0 : ℕ) < 2)]
        have hsqf1 : sqfInt (k ^ ((r * (Nat.lcm m n / n)) / 2)) =
            sqfInt (k ^ ((Nat.lcm m n / n) / 2)) := by
          rw [hv2]
          simpa using sqfInt_pow_mul_exp_prime hk (f := 0) hrodd
            (e := (Nat.lcm m n / n) / 2)
        have hsqf2 : sqfInt (k ^ ((r * (Nat.lcm m n / n)) / 2) *
              (2 : ℤ) ^ (Nat.lcm m n / m)) =
            sqfInt (k ^ ((Nat.lcm m n / n) / 2) * (2 : ℤ) ^ (Nat.lcm m n / m)) := by
          rw [hv2]
          exact sqfInt_pow_mul_exp_prime hk hrodd
        have hd1 := disc_dvd_two_mul_prime_iff hr hr2 (pow_ne_zero _ hk)
          (not_prime_dvd_natAbs_pow hr hr2 hrk ((Nat.lcm m n / n) / 2)) hsqf1
          (X := k ^ ((Nat.lcm m n / n) / 2))
          (Y := k ^ ((r * (Nat.lcm m n / n)) / 2)) (l := Nat.lcm m n)
        have hd2 := disc_dvd_two_mul_prime_iff hr hr2
          (neg_ne_zero.mpr (pow_ne_zero _ hk))
          (by rw [Int.natAbs_neg]; exact not_prime_dvd_natAbs_pow hr hr2 hrk ((Nat.lcm m n / n) / 2))
          (by rw [sqfInt_neg (pow_ne_zero _ hk), sqfInt_neg (pow_ne_zero _ hk),
            hsqf1])
          (X := -(k ^ ((Nat.lcm m n / n) / 2)))
          (Y := -(k ^ ((r * (Nat.lcm m n / n)) / 2))) (l := Nat.lcm m n)
        have hd3 := disc_dvd_two_mul_prime_iff hr hr2
          (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)))
          (not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk ((Nat.lcm m n / n) / 2)
            (Nat.lcm m n / m)) hsqf2
          (X := k ^ ((Nat.lcm m n / n) / 2) * (2 : ℤ) ^ (Nat.lcm m n / m))
          (Y := k ^ ((r * (Nat.lcm m n / n)) / 2) * (2 : ℤ) ^ (Nat.lcm m n / m))
          (l := Nat.lcm m n)
        have hd4 := disc_dvd_two_mul_prime_iff hr hr2
          (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hk)
            (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))))
          (by rw [Int.natAbs_neg]; exact not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk ((Nat.lcm m n / n) / 2) (Nat.lcm m n / m))
          (by rw [sqfInt_neg (mul_ne_zero (pow_ne_zero _ hk)
              (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))),
            sqfInt_neg (mul_ne_zero (pow_ne_zero _ hk)
              (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))), hsqf2])
          (X := -(k ^ ((Nat.lcm m n / n) / 2) * (2 : ℤ) ^ (Nat.lcm m n / m)))
          (Y := -(k ^ ((r * (Nat.lcm m n / n)) / 2) * (2 : ℤ) ^ (Nat.lcm m n / m)))
          (l := Nat.lcm m n)
        by_cases hd : (quadDisc (sqfInt (k ^ ((r * (Nat.lcm m n / n)) / 2)))).natAbs ∣
              2 * (r * Nat.lcm m n) ∨
            (quadDisc (sqfInt (-(k ^ ((r * (Nat.lcm m n / n)) / 2))))).natAbs ∣
              2 * (r * Nat.lcm m n) ∨
            (quadDisc (sqfInt (k ^ ((r * (Nat.lcm m n / n)) / 2) *
              (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
            (quadDisc (sqfInt (-(k ^ ((r * (Nat.lcm m n / n)) / 2) *
              (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * (r * Nat.lcm m n)
        · have hd' : (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2)))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2))))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n := by
            rcases hd with hd | hd | hd | hd
            · exact Or.inl (hd1.mp hd)
            · exact Or.inr (Or.inl (hd2.mp hd))
            · exact Or.inr (Or.inr (Or.inl (hd3.mp hd)))
            · exact Or.inr (Or.inr (Or.inr (hd4.mp hd)))
          rw [ite_eq_left hd, ite_eq_left hd']
        · have hd' : ¬ ((quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2)))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2))))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n) :=
            fun hh => hd (by
              rcases hh with hh | hh | hh | hh
              · exact Or.inl (hd1.mpr hh)
              · exact Or.inr (Or.inl (hd2.mpr hh))
              · exact Or.inr (Or.inr (Or.inl (hd3.mpr hh)))
              · exact Or.inr (Or.inr (Or.inr (hd4.mpr hh))))
          rw [ite_eq_right hd, ite_eq_right hd']
      · have hB2'' : ¬ (Odd (Nat.lcm m n / m) ∧ Even (r * (Nat.lcm m n / n))) :=
          fun hh => hB2 ⟨hh.1, by
            rw [Nat.even_mul] at hh
            rcases hh.2 with hh2 | hh2
            · exact absurd hh2 (Nat.not_even_iff_odd.mpr hrodd)
            · exact hh2⟩
        rw [ite_eq_right hB2'', ite_eq_right hB2]
        by_cases hB3 : Odd (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n)
        · have hB3' : Odd (Nat.lcm m n / m) ∧ Odd (r * (Nat.lcm m n / n)) :=
            ⟨hB3.1, Nat.odd_mul.mpr ⟨hrodd, hB3.2⟩⟩
          rw [ite_eq_left hB3', ite_eq_left hB3]
          have hqk := quarticArith_prime_mul_iff hr hr2 hk hrk
            (l := Nat.lcm m n) (K := k)
          have hqk4 := quarticArith_prime_mul_iff hr hr2
            (mul_ne_zero (by norm_num : (4 : ℤ) ≠ 0) hk) hr4k
            (l := Nat.lcm m n) (K := 4 * k)
          have hsqf3 : sqfInt (k ^ (r * (Nat.lcm m n / n)) *
                (2 : ℤ) ^ (Nat.lcm m n / m)) =
              sqfInt (k ^ (Nat.lcm m n / n) * (2 : ℤ) ^ (Nat.lcm m n / m)) :=
            sqfInt_pow_mul_exp_prime hk hrodd
          have hd1 := disc_dvd_two_mul_prime_iff_self hr hr2 hk hrk
            (X := k) (l := Nat.lcm m n)
          have hd2 := disc_dvd_two_mul_prime_iff_self hr hr2 (neg_ne_zero.mpr hk)
            (by rw [Int.natAbs_neg]; exact hrk) (X := -k) (l := Nat.lcm m n)
          have hd3 := disc_dvd_two_mul_prime_iff hr hr2
            (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)))
            (not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk (Nat.lcm m n / n)
              (Nat.lcm m n / m)) hsqf3
            (X := k ^ (Nat.lcm m n / n) * (2 : ℤ) ^ (Nat.lcm m n / m))
            (Y := k ^ (r * (Nat.lcm m n / n)) * (2 : ℤ) ^ (Nat.lcm m n / m))
            (l := Nat.lcm m n)
          have hd4 := disc_dvd_two_mul_prime_iff hr hr2
            (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hk)
              (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))))
            (by rw [Int.natAbs_neg]; exact not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk (Nat.lcm m n / n) (Nat.lcm m n / m))
            (by rw [sqfInt_neg (mul_ne_zero (pow_ne_zero _ hk)
                (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))),
              sqfInt_neg (mul_ne_zero (pow_ne_zero _ hk)
                (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))), hsqf3])
            (X := -(k ^ (Nat.lcm m n / n) * (2 : ℤ) ^ (Nat.lcm m n / m)))
            (Y := -(k ^ (r * (Nat.lcm m n / n)) * (2 : ℤ) ^ (Nat.lcm m n / m)))
            (l := Nat.lcm m n)
          by_cases hq : quarticArith (r * Nat.lcm m n) k ∨
              quarticArith (r * Nat.lcm m n) (4 * k)
          · have hq' : quarticArith (Nat.lcm m n) k ∨
                quarticArith (Nat.lcm m n) (4 * k) := by
              rcases hq with hq | hq
              · exact Or.inl (hqk.mp hq)
              · exact Or.inr (hqk4.mp hq)
            rw [ite_eq_left hq, ite_eq_left hq']
          · have hq' : ¬ (quarticArith (Nat.lcm m n) k ∨
                quarticArith (Nat.lcm m n) (4 * k)) :=
              fun hh => hq (by
                rcases hh with hh | hh
                · exact Or.inl (hqk.mpr hh)
                · exact Or.inr (hqk4.mpr hh))
            rw [ite_eq_right hq, ite_eq_right hq']
            by_cases hd : (quadDisc (sqfInt k)).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
                (quadDisc (sqfInt (-k))).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
                (quadDisc (sqfInt (k ^ (r * (Nat.lcm m n / n)) *
                  (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
                (quadDisc (sqfInt (-(k ^ (r * (Nat.lcm m n / n)) *
                  (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * (r * Nat.lcm m n)
            · have hd' : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (k ^ (Nat.lcm m n / n) *
                    (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n) *
                    (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n := by
                rcases hd with hd | hd | hd | hd
                · exact Or.inl (hd1.mp hd)
                · exact Or.inr (Or.inl (hd2.mp hd))
                · exact Or.inr (Or.inr (Or.inl (hd3.mp hd)))
                · exact Or.inr (Or.inr (Or.inr (hd4.mp hd)))
              rw [ite_eq_left hd, ite_eq_left hd']
            · have hd' : ¬ ((quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (k ^ (Nat.lcm m n / n) *
                    (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n) *
                    (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n) :=
                fun hh => hd (by
                  rcases hh with hh | hh | hh | hh
                  · exact Or.inl (hd1.mpr hh)
                  · exact Or.inr (Or.inl (hd2.mpr hh))
                  · exact Or.inr (Or.inr (Or.inl (hd3.mpr hh)))
                  · exact Or.inr (Or.inr (Or.inr (hd4.mpr hh))))
              rw [ite_eq_right hd, ite_eq_right hd']
        · have hB3'' : ¬ (Odd (Nat.lcm m n / m) ∧ Odd (r * (Nat.lcm m n / n))) :=
            fun hh => hB3 ⟨hh.1, (Nat.odd_mul.mp hh.2).2⟩
          rw [ite_eq_right hB3'', ite_eq_right hB3]
  unfold d2arith
  by_cases hs : (2 * Nat.lcm m n).factorization 2 = 1
  · have hs' : (2 * Nat.lcm (r * m) n).factorization 2 = 1 := by
      rw [hfact]; exact hs
    rw [ite_eq_left hs', ite_eq_left hs]
    have hd1 := disc_dvd_two_mul_prime_iff_self hr hr2 hk hrk
      (X := k) (l := Nat.lcm m n)
    by_cases hd : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm (r * m) n
    · have hd' : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n :=
        hd1.mp (by rwa [hl'] at hd)
      rw [ite_eq_left hd, ite_eq_left hd']
    · have hd' : ¬ (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n :=
        fun hh => hd (by rw [hl']; exact hd1.mpr hh)
      rw [ite_eq_right hd, ite_eq_right hd']
  · have hs' : ¬ (2 * Nat.lcm (r * m) n).factorization 2 = 1 := by
      rw [hfact]; exact hs
    rw [ite_eq_right hs', ite_eq_right hs, hsecond]
    by_cases hf : Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n
    · rw [ite_eq_left (hfirst.mpr hf), ite_eq_left hf]
    · rw [ite_eq_right (fun hh => hf (hfirst.mp hh)), ite_eq_right hf]


theorem d2arith_prime_mul_right {r m n : ℕ} {k : ℤ} (hk : k ≠ 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrk : ¬ r ∣ k.natAbs)
    (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n) :
    d2arith m (r * n) k = d2arith m n k := by
  classical
  have hrodd : Odd r := hr.odd_of_ne_two hr2
  have hl' : Nat.lcm m (r * n) = r * Nat.lcm m n :=
    lcm_prime_mul_right_eq hr h1 h2
  have hl0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hfact : (2 * Nat.lcm m (r * n)).factorization 2 =
      (2 * Nat.lcm m n).factorization 2 := by
    rw [hl', show 2 * (r * Nat.lcm m n) = r * (2 * Nat.lcm m n) by ring,
      Nat.factorization_mul hr.ne_zero (by simp [hl0])]
    simp only [Finsupp.add_apply]
    have h0 : r.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hd
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd
      exact hr2 heq.symm)
    rw [h0, zero_add]
  have hq1 : Nat.lcm m (r * n) / m = r * (Nat.lcm m n / m) := by
    rw [hl']; exact div_prime_mul_of_dvd (Nat.dvd_lcm_left m n)
  have hq2 : Nat.lcm m (r * n) / (r * n) = Nat.lcm m n / n := by
    rw [hl']; exact div_prime_mul_self hr.pos
  have heven : Even (Nat.lcm m (r * n) / m) ↔ Even (Nat.lcm m n / m) := by
    rw [hq1]
    constructor
    · intro h
      rw [Nat.even_mul] at h
      rcases h with h | h
      · exact absurd h (Nat.not_even_iff_odd.mpr hrodd)
      · exact h
    · intro h
      rw [Nat.even_mul]
      exact Or.inr h
  have hodd_m : Odd (Nat.lcm m (r * n) / m) ↔ Odd (Nat.lcm m n / m) := by
    rw [hq1, Nat.odd_mul]
    exact ⟨fun h => h.2, fun h => ⟨hrodd, h⟩⟩
  have heven_n : Even (Nat.lcm m (r * n) / (r * n)) ↔ Even (Nat.lcm m n / n) := by
    rw [hq2]
  have hodd_n : Odd (Nat.lcm m (r * n) / (r * n)) ↔ Odd (Nat.lcm m n / n) := by
    rw [hq2]
  have h8 : (8 ∣ 2 * Nat.lcm m (r * n)) ↔ (8 ∣ 2 * Nat.lcm m n) := by
    rw [hl']
    apply dvd_two_mul_prime_iff hr
    intro hd
    have h23 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h23] at hd
    have h2dvd := hr.prime.dvd_of_dvd_pow hd
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2dvd)
  have hfirst : (Even (Nat.lcm m (r * n) / m) ∨ 8 ∣ 2 * Nat.lcm m (r * n)) ↔
      (Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n) :=
    or_congr heven h8
  have hr4k : ¬ r ∣ (4 * k).natAbs := by
    intro hd
    rw [Int.natAbs_mul] at hd
    change r ∣ 4 * k.natAbs at hd
    rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
    · have h22 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h22] at h
      have h2dvd := hr.prime.dvd_of_dvd_pow h
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2dvd)
    · exact hrk h
  have hsecond : d2SecondArith m (r * n) k = d2SecondArith m n k := by
    unfold d2SecondArith
    rw [hq1, hq2, hl']
    by_cases hB1 : Even (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n)
    · have hB1' : Even (r * (Nat.lcm m n / m)) ∧ Odd (Nat.lcm m n / n) :=
        ⟨Nat.even_mul.mpr (Or.inr hB1.1), hB1.2⟩
      rw [ite_eq_left hB1', ite_eq_left hB1]
      have hqk := quarticArith_prime_mul_iff hr hr2 hk hrk (l := Nat.lcm m n)
        (K := k)
      have hd1 := disc_dvd_two_mul_prime_iff_self hr hr2 hk hrk
        (X := k) (l := Nat.lcm m n)
      have hd2 := disc_dvd_two_mul_prime_iff_self hr hr2 (neg_ne_zero.mpr hk)
        (by rw [Int.natAbs_neg]; exact hrk) (X := -k) (l := Nat.lcm m n)
      by_cases hq : quarticArith (r * Nat.lcm m n) k
      · rw [ite_eq_left hq, ite_eq_left (hqk.mp hq)]
      · rw [ite_eq_right hq, ite_eq_right (fun hh => hq (hqk.mpr hh))]
        by_cases hd : (quadDisc (sqfInt k)).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
            (quadDisc (sqfInt (-k))).natAbs ∣ 2 * (r * Nat.lcm m n)
        · have hd' : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n := by
            rcases hd with hd | hd
            · exact Or.inl (hd1.mp hd)
            · exact Or.inr (hd2.mp hd)
          rw [ite_eq_left hd, ite_eq_left hd']
        · have hd' : ¬ ((quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n) :=
            fun hh => hd (by
              rcases hh with hh | hh
              · exact Or.inl (hd1.mpr hh)
              · exact Or.inr (hd2.mpr hh))
          rw [ite_eq_right hd, ite_eq_right hd']
    · have hB1'' : ¬ (Even (r * (Nat.lcm m n / m)) ∧ Odd (Nat.lcm m n / n)) := by
        rintro ⟨hh1, hh2⟩
        rw [Nat.even_mul] at hh1
        rcases hh1 with hh1 | hh1
        · exact absurd hh1 (Nat.not_even_iff_odd.mpr hrodd)
        · exact hB1 ⟨hh1, hh2⟩
      rw [ite_eq_right hB1'', ite_eq_right hB1]
      by_cases hB2 : Odd (Nat.lcm m n / m) ∧ Even (Nat.lcm m n / n)
      · have hB2' : Odd (r * (Nat.lcm m n / m)) ∧ Even (Nat.lcm m n / n) :=
          ⟨Nat.odd_mul.mpr ⟨hrodd, hB2.1⟩, hB2.2⟩
        rw [ite_eq_left hB2', ite_eq_left hB2]
        have hd1 := disc_dvd_two_mul_prime_iff_self hr hr2 (pow_ne_zero _ hk)
          (not_prime_dvd_natAbs_pow hr hr2 hrk ((Nat.lcm m n / n) / 2))
          (X := k ^ ((Nat.lcm m n / n) / 2)) (l := Nat.lcm m n)
        have hd2 := disc_dvd_two_mul_prime_iff_self hr hr2
          (neg_ne_zero.mpr (pow_ne_zero _ hk))
          (by rw [Int.natAbs_neg]; exact not_prime_dvd_natAbs_pow hr hr2 hrk ((Nat.lcm m n / n) / 2))
          (X := -(k ^ ((Nat.lcm m n / n) / 2))) (l := Nat.lcm m n)
        have hsqf2 : sqfInt (k ^ ((Nat.lcm m n / n) / 2) * (2 : ℤ) ^ (r * (Nat.lcm m n / m))) =
            sqfInt (k ^ ((Nat.lcm m n / n) / 2) * (2 : ℤ) ^ (Nat.lcm m n / m)) :=
          sqfInt_mul_pow_two_exp_prime hk hrodd
        have hd3 := disc_dvd_two_mul_prime_iff hr hr2
          (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)))
          (not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk ((Nat.lcm m n / n) / 2) (Nat.lcm m n / m)) hsqf2
          (X := k ^ ((Nat.lcm m n / n) / 2) * (2 : ℤ) ^ (Nat.lcm m n / m))
          (Y := k ^ ((Nat.lcm m n / n) / 2) * (2 : ℤ) ^ (r * (Nat.lcm m n / m)))
          (l := Nat.lcm m n)
        have hd4 := disc_dvd_two_mul_prime_iff hr hr2
          (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hk)
            (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))))
          (by rw [Int.natAbs_neg]; exact not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk ((Nat.lcm m n / n) / 2) (Nat.lcm m n / m))
          (by rw [sqfInt_neg (mul_ne_zero (pow_ne_zero _ hk)
              (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))),
            sqfInt_neg (mul_ne_zero (pow_ne_zero _ hk)
              (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))), hsqf2])
          (X := -(k ^ ((Nat.lcm m n / n) / 2) * (2 : ℤ) ^ (Nat.lcm m n / m)))
          (Y := -(k ^ ((Nat.lcm m n / n) / 2) * (2 : ℤ) ^ (r * (Nat.lcm m n / m))))
          (l := Nat.lcm m n)
        by_cases hd : (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2)))).natAbs ∣
              2 * (r * Nat.lcm m n) ∨
            (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2))))).natAbs ∣
              2 * (r * Nat.lcm m n) ∨
            (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2) *
              (2 : ℤ) ^ (r * (Nat.lcm m n / m))))).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
            (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2) *
              (2 : ℤ) ^ (r * (Nat.lcm m n / m)))))).natAbs ∣ 2 * (r * Nat.lcm m n)
        · have hd' : (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2)))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2))))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n := by
            rcases hd with hd | hd | hd | hd
            · exact Or.inl (hd1.mp hd)
            · exact Or.inr (Or.inl (hd2.mp hd))
            · exact Or.inr (Or.inr (Or.inl (hd3.mp hd)))
            · exact Or.inr (Or.inr (Or.inr (hd4.mp hd)))
          rw [ite_eq_left hd, ite_eq_left hd']
        · have hd' : ¬ ((quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2)))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2))))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n) :=
            fun hh => hd (by
              rcases hh with hh | hh | hh | hh
              · exact Or.inl (hd1.mpr hh)
              · exact Or.inr (Or.inl (hd2.mpr hh))
              · exact Or.inr (Or.inr (Or.inl (hd3.mpr hh)))
              · exact Or.inr (Or.inr (Or.inr (hd4.mpr hh))))
          rw [ite_eq_right hd, ite_eq_right hd']
      · have hB2'' : ¬ (Odd (r * (Nat.lcm m n / m)) ∧ Even (Nat.lcm m n / n)) := by
          rintro ⟨hh1, hh2⟩
          exact hB2 ⟨(Nat.odd_mul.mp hh1).2, hh2⟩
        rw [ite_eq_right hB2'', ite_eq_right hB2]
        by_cases hB3 : Odd (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n)
        · have hB3' : Odd (r * (Nat.lcm m n / m)) ∧ Odd (Nat.lcm m n / n) :=
            ⟨Nat.odd_mul.mpr ⟨hrodd, hB3.1⟩, hB3.2⟩
          rw [ite_eq_left hB3', ite_eq_left hB3]
          have hqk := quarticArith_prime_mul_iff hr hr2 hk hrk
            (l := Nat.lcm m n) (K := k)
          have hqk4 := quarticArith_prime_mul_iff hr hr2
            (mul_ne_zero (by norm_num : (4 : ℤ) ≠ 0) hk) hr4k
            (l := Nat.lcm m n) (K := 4 * k)
          have hsqf3 : sqfInt (k ^ (Nat.lcm m n / n) * (2 : ℤ) ^ (r * (Nat.lcm m n / m))) =
              sqfInt (k ^ (Nat.lcm m n / n) * (2 : ℤ) ^ (Nat.lcm m n / m)) :=
            sqfInt_mul_pow_two_exp_prime hk hrodd
          have hd1 := disc_dvd_two_mul_prime_iff_self hr hr2 hk hrk
            (X := k) (l := Nat.lcm m n)
          have hd2 := disc_dvd_two_mul_prime_iff_self hr hr2 (neg_ne_zero.mpr hk)
            (by rw [Int.natAbs_neg]; exact hrk) (X := -k) (l := Nat.lcm m n)
          have hd3 := disc_dvd_two_mul_prime_iff hr hr2
            (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)))
            (not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk (Nat.lcm m n / n) (Nat.lcm m n / m)) hsqf3
            (X := k ^ (Nat.lcm m n / n) * (2 : ℤ) ^ (Nat.lcm m n / m))
            (Y := k ^ (Nat.lcm m n / n) * (2 : ℤ) ^ (r * (Nat.lcm m n / m)))
            (l := Nat.lcm m n)
          have hd4 := disc_dvd_two_mul_prime_iff hr hr2
            (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hk)
              (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))))
            (by rw [Int.natAbs_neg]; exact not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk (Nat.lcm m n / n) (Nat.lcm m n / m))
            (by rw [sqfInt_neg (mul_ne_zero (pow_ne_zero _ hk)
                (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))),
              sqfInt_neg (mul_ne_zero (pow_ne_zero _ hk)
                (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))), hsqf3])
            (X := -(k ^ (Nat.lcm m n / n) * (2 : ℤ) ^ (Nat.lcm m n / m)))
            (Y := -(k ^ (Nat.lcm m n / n) * (2 : ℤ) ^ (r * (Nat.lcm m n / m))))
            (l := Nat.lcm m n)
          by_cases hq : quarticArith (r * Nat.lcm m n) k ∨
              quarticArith (r * Nat.lcm m n) (4 * k)
          · have hq' : quarticArith (Nat.lcm m n) k ∨
                quarticArith (Nat.lcm m n) (4 * k) := by
              rcases hq with hq | hq
              · exact Or.inl (hqk.mp hq)
              · exact Or.inr (hqk4.mp hq)
            rw [ite_eq_left hq, ite_eq_left hq']
          · have hq' : ¬ (quarticArith (Nat.lcm m n) k ∨
                quarticArith (Nat.lcm m n) (4 * k)) :=
              fun hh => hq (by
                rcases hh with hh | hh
                · exact Or.inl (hqk.mpr hh)
                · exact Or.inr (hqk4.mpr hh))
            rw [ite_eq_right hq, ite_eq_right hq']
            by_cases hd : (quadDisc (sqfInt k)).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
                (quadDisc (sqfInt (-k))).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
                (quadDisc (sqfInt (k ^ (Nat.lcm m n / n) *
                  (2 : ℤ) ^ (r * (Nat.lcm m n / m))))).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
                (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n) *
                  (2 : ℤ) ^ (r * (Nat.lcm m n / m)))))).natAbs ∣ 2 * (r * Nat.lcm m n)
            · have hd' : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (k ^ (Nat.lcm m n / n) *
                    (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n) *
                    (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n := by
                rcases hd with hd | hd | hd | hd
                · exact Or.inl (hd1.mp hd)
                · exact Or.inr (Or.inl (hd2.mp hd))
                · exact Or.inr (Or.inr (Or.inl (hd3.mp hd)))
                · exact Or.inr (Or.inr (Or.inr (hd4.mp hd)))
              rw [ite_eq_left hd, ite_eq_left hd']
            · have hd' : ¬ ((quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (k ^ (Nat.lcm m n / n) *
                    (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n) *
                    (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n) :=
                fun hh => hd (by
                  rcases hh with hh | hh | hh | hh
                  · exact Or.inl (hd1.mpr hh)
                  · exact Or.inr (Or.inl (hd2.mpr hh))
                  · exact Or.inr (Or.inr (Or.inl (hd3.mpr hh)))
                  · exact Or.inr (Or.inr (Or.inr (hd4.mpr hh))))
              rw [ite_eq_right hd, ite_eq_right hd']
        · have hB3'' : ¬ (Odd (r * (Nat.lcm m n / m)) ∧ Odd (Nat.lcm m n / n)) :=
            fun hh => hB3 ⟨(Nat.odd_mul.mp hh.1).2, hh.2⟩
          rw [ite_eq_right hB3'', ite_eq_right hB3]
  unfold d2arith
  by_cases hs : (2 * Nat.lcm m n).factorization 2 = 1
  · have hs' : (2 * Nat.lcm m (r * n)).factorization 2 = 1 := by
      rw [hfact]; exact hs
    rw [ite_eq_left hs', ite_eq_left hs]
    have hd1 := disc_dvd_two_mul_prime_iff_self hr hr2 hk hrk
      (X := k) (l := Nat.lcm m n)
    by_cases hd : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m (r * n)
    · have hd' : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n :=
        hd1.mp (by rwa [hl'] at hd)
      rw [ite_eq_left hd, ite_eq_left hd']
    · have hd' : ¬ (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n :=
        fun hh => hd (by rw [hl']; exact hd1.mpr hh)
      rw [ite_eq_right hd, ite_eq_right hd']
  · have hs' : ¬ (2 * Nat.lcm m (r * n)).factorization 2 = 1 := by
      rw [hfact]; exact hs
    rw [ite_eq_right hs', ite_eq_right hs, hsecond]
    by_cases hf : Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n
    · rw [ite_eq_left (hfirst.mpr hf), ite_eq_left hf]
    · rw [ite_eq_right (fun hh => hf (hfirst.mp hh)), ite_eq_right hf]


theorem d2arith_prime_mul_both {r m n : ℕ} {k : ℤ} (hk : k ≠ 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrk : ¬ r ∣ k.natAbs)
    (hm : m ≠ 0) (hn : n ≠ 0) (h1 : ¬ r ∣ m) (h2 : ¬ r ∣ n) :
    d2arith (r * m) (r * n) k = d2arith m n k := by
  classical
  have hrodd : Odd r := hr.odd_of_ne_two hr2
  have hl' : Nat.lcm (r * m) (r * n) = r * Nat.lcm m n :=
    lcm_prime_mul_both_eq hr h1 h2
  have hl0 : Nat.lcm m n ≠ 0 := by simp [Nat.lcm_eq_zero_iff, hm, hn]
  have hfact : (2 * Nat.lcm (r * m) (r * n)).factorization 2 =
      (2 * Nat.lcm m n).factorization 2 := by
    rw [hl', show 2 * (r * Nat.lcm m n) = r * (2 * Nat.lcm m n) by ring,
      Nat.factorization_mul hr.ne_zero (by simp [hl0])]
    simp only [Finsupp.add_apply]
    have h0 : r.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by
      intro hd
      have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp hd
      exact hr2 heq.symm)
    rw [h0, zero_add]
  have hq1 : Nat.lcm (r * m) (r * n) / (r * m) = Nat.lcm m n / m := by
    rw [hl']; exact div_prime_mul_self hr.pos
  have hq2 : Nat.lcm (r * m) (r * n) / (r * n) = Nat.lcm m n / n := by
    rw [hl']; exact div_prime_mul_self hr.pos
  have heven : Even (Nat.lcm (r * m) (r * n) / (r * m)) ↔ Even (Nat.lcm m n / m) := by
    rw [hq1]
  have hodd_m : Odd (Nat.lcm (r * m) (r * n) / (r * m)) ↔ Odd (Nat.lcm m n / m) := by
    rw [hq1]
  have heven_n : Even (Nat.lcm (r * m) (r * n) / (r * n)) ↔ Even (Nat.lcm m n / n) := by
    rw [hq2]
  have hodd_n : Odd (Nat.lcm (r * m) (r * n) / (r * n)) ↔ Odd (Nat.lcm m n / n) := by
    rw [hq2]
  have h8 : (8 ∣ 2 * Nat.lcm (r * m) (r * n)) ↔ (8 ∣ 2 * Nat.lcm m n) := by
    rw [hl']
    apply dvd_two_mul_prime_iff hr
    intro hd
    have h23 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h23] at hd
    have h2dvd := hr.prime.dvd_of_dvd_pow hd
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2dvd)
  have hfirst : (Even (Nat.lcm (r * m) (r * n) / (r * m)) ∨ 8 ∣ 2 * Nat.lcm (r * m) (r * n)) ↔
      (Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n) :=
    or_congr heven h8
  have hr4k : ¬ r ∣ (4 * k).natAbs := by
    intro hd
    rw [Int.natAbs_mul] at hd
    change r ∣ 4 * k.natAbs at hd
    rcases (Nat.Prime.dvd_mul hr).mp hd with h | h
    · have h22 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h22] at h
      have h2dvd := hr.prime.dvd_of_dvd_pow h
      exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2dvd)
    · exact hrk h
  have hsecond : d2SecondArith (r * m) (r * n) k = d2SecondArith m n k := by
    unfold d2SecondArith
    rw [hq1, hq2, hl']
    by_cases hB1 : Even (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n)
    · have hB1' : Even (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n) :=
        ⟨hB1.1, hB1.2⟩
      rw [ite_eq_left hB1', ite_eq_left hB1]
      have hqk := quarticArith_prime_mul_iff hr hr2 hk hrk (l := Nat.lcm m n)
        (K := k)
      have hd1 := disc_dvd_two_mul_prime_iff_self hr hr2 hk hrk
        (X := k) (l := Nat.lcm m n)
      have hd2 := disc_dvd_two_mul_prime_iff_self hr hr2 (neg_ne_zero.mpr hk)
        (by rw [Int.natAbs_neg]; exact hrk) (X := -k) (l := Nat.lcm m n)
      by_cases hq : quarticArith (r * Nat.lcm m n) k
      · rw [ite_eq_left hq, ite_eq_left (hqk.mp hq)]
      · rw [ite_eq_right hq, ite_eq_right (fun hh => hq (hqk.mpr hh))]
        by_cases hd : (quadDisc (sqfInt k)).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
            (quadDisc (sqfInt (-k))).natAbs ∣ 2 * (r * Nat.lcm m n)
        · have hd' : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n := by
            rcases hd with hd | hd
            · exact Or.inl (hd1.mp hd)
            · exact Or.inr (hd2.mp hd)
          rw [ite_eq_left hd, ite_eq_left hd']
        · have hd' : ¬ ((quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n) :=
            fun hh => hd (by
              rcases hh with hh | hh
              · exact Or.inl (hd1.mpr hh)
              · exact Or.inr (hd2.mpr hh))
          rw [ite_eq_right hd, ite_eq_right hd']
    · have hB1'' : ¬ (Even (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n)) :=
        fun hh => hB1 hh
      rw [ite_eq_right hB1'', ite_eq_right hB1]
      by_cases hB2 : Odd (Nat.lcm m n / m) ∧ Even (Nat.lcm m n / n)
      · have hB2' : Odd (Nat.lcm m n / m) ∧ Even (Nat.lcm m n / n) :=
          ⟨hB2.1, hB2.2⟩
        rw [ite_eq_left hB2', ite_eq_left hB2]
        have hd1 := disc_dvd_two_mul_prime_iff_self hr hr2 (pow_ne_zero _ hk)
          (not_prime_dvd_natAbs_pow hr hr2 hrk ((Nat.lcm m n / n) / 2))
          (X := k ^ ((Nat.lcm m n / n) / 2)) (l := Nat.lcm m n)
        have hd2 := disc_dvd_two_mul_prime_iff_self hr hr2
          (neg_ne_zero.mpr (pow_ne_zero _ hk))
          (by rw [Int.natAbs_neg]; exact not_prime_dvd_natAbs_pow hr hr2 hrk ((Nat.lcm m n / n) / 2))
          (X := -(k ^ ((Nat.lcm m n / n) / 2))) (l := Nat.lcm m n)
        have hd3 := disc_dvd_two_mul_prime_iff_self hr hr2
          (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)))
          (not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk ((Nat.lcm m n / n) / 2) (Nat.lcm m n / m))
          (X := k ^ ((Nat.lcm m n / n) / 2) * (2 : ℤ) ^ (Nat.lcm m n / m)) (l := Nat.lcm m n)
        have hd4 := disc_dvd_two_mul_prime_iff_self hr hr2
          (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hk)
            (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))))
          (by rw [Int.natAbs_neg]; exact not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk ((Nat.lcm m n / n) / 2) (Nat.lcm m n / m))
          (X := -(k ^ ((Nat.lcm m n / n) / 2) * (2 : ℤ) ^ (Nat.lcm m n / m))) (l := Nat.lcm m n)
        by_cases hd : (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2)))).natAbs ∣
              2 * (r * Nat.lcm m n) ∨
            (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2))))).natAbs ∣
              2 * (r * Nat.lcm m n) ∨
            (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2) *
              (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
            (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2) *
              (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * (r * Nat.lcm m n)
        · have hd' : (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2)))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2))))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n := by
            rcases hd with hd | hd | hd | hd
            · exact Or.inl (hd1.mp hd)
            · exact Or.inr (Or.inl (hd2.mp hd))
            · exact Or.inr (Or.inr (Or.inl (hd3.mp hd)))
            · exact Or.inr (Or.inr (Or.inr (hd4.mp hd)))
          rw [ite_eq_left hd, ite_eq_left hd']
        · have hd' : ¬ ((quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2)))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2))))).natAbs ∣
                2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (k ^ ((Nat.lcm m n / n) / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
              (quadDisc (sqfInt (-(k ^ ((Nat.lcm m n / n) / 2) *
                (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n) :=
            fun hh => hd (by
              rcases hh with hh | hh | hh | hh
              · exact Or.inl (hd1.mpr hh)
              · exact Or.inr (Or.inl (hd2.mpr hh))
              · exact Or.inr (Or.inr (Or.inl (hd3.mpr hh)))
              · exact Or.inr (Or.inr (Or.inr (hd4.mpr hh))))
          rw [ite_eq_right hd, ite_eq_right hd']
      · have hB2'' : ¬ (Odd (Nat.lcm m n / m) ∧ Even (Nat.lcm m n / n)) :=
          fun hh => hB2 hh
        rw [ite_eq_right hB2'', ite_eq_right hB2]
        by_cases hB3 : Odd (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n)
        · have hB3' : Odd (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n) :=
            ⟨hB3.1, hB3.2⟩
          rw [ite_eq_left hB3', ite_eq_left hB3]
          have hqk := quarticArith_prime_mul_iff hr hr2 hk hrk
            (l := Nat.lcm m n) (K := k)
          have hqk4 := quarticArith_prime_mul_iff hr hr2
            (mul_ne_zero (by norm_num : (4 : ℤ) ≠ 0) hk) hr4k
            (l := Nat.lcm m n) (K := 4 * k)
          have hd1 := disc_dvd_two_mul_prime_iff_self hr hr2 hk hrk
            (X := k) (l := Nat.lcm m n)
          have hd2 := disc_dvd_two_mul_prime_iff_self hr hr2 (neg_ne_zero.mpr hk)
            (by rw [Int.natAbs_neg]; exact hrk) (X := -k) (l := Nat.lcm m n)
          have hd3 := disc_dvd_two_mul_prime_iff_self hr hr2
            (mul_ne_zero (pow_ne_zero _ hk) (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)))
            (not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk (Nat.lcm m n / n) (Nat.lcm m n / m))
            (X := k ^ (Nat.lcm m n / n) * (2 : ℤ) ^ (Nat.lcm m n / m)) (l := Nat.lcm m n)
          have hd4 := disc_dvd_two_mul_prime_iff_self hr hr2
            (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hk)
              (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0))))
            (by rw [Int.natAbs_neg]; exact not_prime_dvd_natAbs_pow_mul_pow_two hr hr2 hrk (Nat.lcm m n / n) (Nat.lcm m n / m))
            (X := -(k ^ (Nat.lcm m n / n) * (2 : ℤ) ^ (Nat.lcm m n / m))) (l := Nat.lcm m n)
          by_cases hq : quarticArith (r * Nat.lcm m n) k ∨
              quarticArith (r * Nat.lcm m n) (4 * k)
          · have hq' : quarticArith (Nat.lcm m n) k ∨
                quarticArith (Nat.lcm m n) (4 * k) := by
              rcases hq with hq | hq
              · exact Or.inl (hqk.mp hq)
              · exact Or.inr (hqk4.mp hq)
            rw [ite_eq_left hq, ite_eq_left hq']
          · have hq' : ¬ (quarticArith (Nat.lcm m n) k ∨
                quarticArith (Nat.lcm m n) (4 * k)) :=
              fun hh => hq (by
                rcases hh with hh | hh
                · exact Or.inl (hqk.mpr hh)
                · exact Or.inr (hqk4.mpr hh))
            rw [ite_eq_right hq, ite_eq_right hq']
            by_cases hd : (quadDisc (sqfInt k)).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
                (quadDisc (sqfInt (-k))).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
                (quadDisc (sqfInt (k ^ (Nat.lcm m n / n) *
                  (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * (r * Nat.lcm m n) ∨
                (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n) *
                  (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * (r * Nat.lcm m n)
            · have hd' : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (k ^ (Nat.lcm m n / n) *
                    (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n) *
                    (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n := by
                rcases hd with hd | hd | hd | hd
                · exact Or.inl (hd1.mp hd)
                · exact Or.inr (Or.inl (hd2.mp hd))
                · exact Or.inr (Or.inr (Or.inl (hd3.mp hd)))
                · exact Or.inr (Or.inr (Or.inr (hd4.mp hd)))
              rw [ite_eq_left hd, ite_eq_left hd']
            · have hd' : ¬ ((quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (-k))).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (k ^ (Nat.lcm m n / n) *
                    (2 : ℤ) ^ (Nat.lcm m n / m)))).natAbs ∣ 2 * Nat.lcm m n ∨
                  (quadDisc (sqfInt (-(k ^ (Nat.lcm m n / n) *
                    (2 : ℤ) ^ (Nat.lcm m n / m))))).natAbs ∣ 2 * Nat.lcm m n) :=
                fun hh => hd (by
                  rcases hh with hh | hh | hh | hh
                  · exact Or.inl (hd1.mpr hh)
                  · exact Or.inr (Or.inl (hd2.mpr hh))
                  · exact Or.inr (Or.inr (Or.inl (hd3.mpr hh)))
                  · exact Or.inr (Or.inr (Or.inr (hd4.mpr hh))))
              rw [ite_eq_right hd, ite_eq_right hd']
        · have hB3'' : ¬ (Odd (Nat.lcm m n / m) ∧ Odd (Nat.lcm m n / n)) :=
            fun hh => hB3 hh
          rw [ite_eq_right hB3'', ite_eq_right hB3]
  unfold d2arith
  by_cases hs : (2 * Nat.lcm m n).factorization 2 = 1
  · have hs' : (2 * Nat.lcm (r * m) (r * n)).factorization 2 = 1 := by
      rw [hfact]; exact hs
    rw [ite_eq_left hs', ite_eq_left hs]
    have hd1 := disc_dvd_two_mul_prime_iff_self hr hr2 hk hrk
      (X := k) (l := Nat.lcm m n)
    by_cases hd : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm (r * m) (r * n)
    · have hd' : (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n :=
        hd1.mp (by rwa [hl'] at hd)
      rw [ite_eq_left hd, ite_eq_left hd']
    · have hd' : ¬ (quadDisc (sqfInt k)).natAbs ∣ 2 * Nat.lcm m n :=
        fun hh => hd (by rw [hl']; exact hd1.mpr hh)
      rw [ite_eq_right hd, ite_eq_right hd']
  · have hs' : ¬ (2 * Nat.lcm (r * m) (r * n)).factorization 2 = 1 := by
      rw [hfact]; exact hs
    rw [ite_eq_right hs', ite_eq_right hs, hsecond]
    by_cases hf : Even (Nat.lcm m n / m) ∨ 8 ∣ 2 * Nat.lcm m n
    · rw [ite_eq_left (hfirst.mpr hf), ite_eq_left hf]
    · rw [ite_eq_right (fun hh => hf (hfirst.mp hh)), ite_eq_right hf]

/-- **d2-invariance at every odd prime not dividing `k`**
(assembling the three multiplication lemmas). -/
theorem d2InvAtPrime_of_not_dvd {k : ℤ} {r : ℕ} (hk : k ≠ 0) (hr : r.Prime)
    (hr2 : r ≠ 2) (hrk : ¬ r ∣ k.natAbs) :
    D2InvAtPrime k r := by
  intro m n hm hn h1 h2
  exact ⟨d2arith_prime_mul_left hk hr hr2 hrk hm hn h1 h2,
    d2arith_prime_mul_right hk hr hr2 hrk hm hn h1 h2,
    d2arith_prime_mul_both hk hr hr2 hrk hm hn h1 h2⟩

/-- **Named finite-base hypothesis (the Phase 75 residual).**
Positivity of one finite alternating sum at some cutoff
`yB ≥ max 2 k.natAbs`. Given this, every prime `q > yB` satisfies
`q ∤ k`, hence is `d2`-invariant by
`d2InvAtPrime_of_not_dvd`, and `DeltaTailHypFour` holds. Positivity
of the finite base sum is the `R_k`-enumeration input of Phase 43
§5; it is named here with no silent assumption. -/
def DeltaBasePosFour (k : ℤ) : Prop :=
  ∃ yB : ℕ, max 2 k.natAbs ≤ yB ∧ 0 < deltaSumOver k (primeSetUpTo yB)

theorem deltaTailHypFour_of_deltaBasePosFour {k : ℤ} (hk : k ≠ 0)
    (h : DeltaBasePosFour k) :
    DeltaTailHypFour k := by
  obtain ⟨yB, hyBmax, hbase⟩ := h
  have hyB2 : 2 ≤ yB := le_trans (le_max_left 2 k.natAbs) hyBmax
  refine ⟨yB, hyB2, hbase, fun q hq hqgt => ?_⟩
  have hq2 : q ≠ 2 := by omega
  have hqk : ¬ q ∣ k.natAbs := by
    intro hd
    have hpos : 0 < k.natAbs :=
      Nat.pos_of_ne_zero (fun hh => hk (Int.natAbs_eq_zero.mp hh))
    have hle := Nat.le_of_dvd hpos hd
    have hky : k.natAbs ≤ yB := le_trans (le_max_right 2 k.natAbs) hyBmax
    omega
  intro m n hm hn h1 h2
  exact d2InvAtPrime_of_not_dvd hk hq hq2 hqk hm hn h1 h2

/-- **Headline (base form): `SectorSplitHypFour` from the named
finite-base hypothesis alone** (plus `k ≠ 0`, `HrAll`, `∀`-PIT):
the `d2`-invariance tail is proved above, not assumed. -/
theorem sectorSplitHypFour_of_deltaBasePosFour {k : ℤ} (hk : k ≠ 0)
    (hrk : HrAll k)
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk))
    (hbase : DeltaBasePosFour k) :
    SectorSplitHypFour k :=
  sectorSplitHypFour_of_deltaTailHypFour hk hrk hPIT
    (deltaTailHypFour_of_deltaBasePosFour hk hbase)

/-- Headline base form with the one-prime `hr` hypothesis `HrOne`. -/
theorem sectorSplitHypFour_of_hrOne_deltaBasePosFour {k : ℤ} (hk : k ≠ 0)
    (hrk : HrOne k)
    (hPIT : ∀ m n (hm : m ≠ 0) (hn : n ≠ 0),
      @PrimeIdealTheoremHyp (KMN m n k) _ (numberField_KMN hm hn hk))
    (hbase : DeltaBasePosFour k) :
    SectorSplitHypFour k :=
  sectorSplitHypFour_of_deltaTailHypFour hk (HrAll_of_HrOne hrk) hPIT
    (deltaTailHypFour_of_deltaBasePosFour hk hbase)

end ProofGen.Erdos479
