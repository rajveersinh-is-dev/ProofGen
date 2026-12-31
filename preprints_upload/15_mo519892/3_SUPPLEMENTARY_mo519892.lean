import Mathlib

open Finset
open scoped BigOperators

namespace MO519892

/-! ## Basic definitions for MO 519892 -/

/-- `Λ n = lcm(1, 2, ..., n)`. -/
def Lambda (n : ℕ) : ℕ := (Finset.Icc 1 n).lcm id

/-- The `m`-th factor in the lcm formula: `Λ_{r} / gcd(Λ_{r}, c)`. -/
def coeffDiv (r : ℕ) (c : ℤ) : ℕ :=
  Lambda r / Nat.gcd (Lambda r) c.natAbs

/-- The proposed sharp multiplier `g(f)`. -/
def multiplier (d : ℕ) (c : ℕ → ℤ) : ℕ :=
  (Finset.range (d + 1)).lcm (fun m => coeffDiv (m + 1) (c m))

/-- The integer-valued polynomial `f(k) = ∑_{m ≤ d} c_m * C(k,m)`. -/
def polyVal (d : ℕ) (c : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (d + 1), c m * (Nat.choose k m : ℤ)

/-- The window sum `V(a,L) = ∑_{k=a+1}^{a+L} f(k)`. -/
def windowSum (d : ℕ) (c : ℕ → ℤ) (a L : ℕ) : ℤ :=
  ∑ i ∈ Finset.range L, polyVal d c (a + 1 + i)

/-! ## Λ and its prime factorization -/

lemma Lambda_ne_zero (n : ℕ) : Lambda n ≠ 0 := by
  unfold Lambda
  rw [Finset.lcm_ne_zero_iff]
  intro x hx
  simp only [id]
  have h1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
  omega

lemma Lambda_pos (n : ℕ) : 0 < Lambda n := Nat.pos_of_ne_zero (Lambda_ne_zero n)

lemma Lambda_fac (p : ℕ) (hp : p.Prime) (n : ℕ) :
    (Lambda n).factorization p = Nat.log p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Lambda, Nat.log_zero_right]
  · unfold Lambda
    rw [Finset.factorization_lcm (s := Finset.Icc 1 n) (f := id)
      (fun x hx => by
        have h1 := (Finset.mem_Icc.mp hx).1
        exact (show id x ≠ 0 by simp; omega)) p]
    apply le_antisymm
    · rw [Finset.sup_le_iff]
      intro x hx
      have hxle : x ≤ n := (Finset.mem_Icc.mp hx).2
      simp only [id]
      rw [Nat.factorization_def x hp]
      exact (multiplicity_le_nat_log (p := p) x).trans (Nat.log_mono_right hxle)
    · let e := Nat.log p n
      have hle : p ^ e ≤ n := Nat.pow_log_le_self p (hn.ne')
      have hpos : 0 < p ^ e := pow_pos hp.pos e
      have hmem : p ^ e ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, hle⟩
      have hfac : (p ^ e).factorization p = e := Nat.factorization_pow_self hp
      have hsup : (p ^ e).factorization p ≤
          (Finset.Icc 1 n).sup (fun x => x.factorization p) :=
        Finset.le_sup (f := fun x => x.factorization p) hmem
      change e ≤ (Finset.Icc 1 n).sup (fun x => x.factorization p)
      rw [← hfac]
      exact hsup

lemma Lambda_fac_of_le {p j r : ℕ} (hp : p.Prime) (hj : j ≤ r) :
    j.factorization p ≤ (Lambda r).factorization p := by
  rw [Lambda_fac p hp r]
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simp
  · rw [Nat.factorization_def j hp]
    exact (multiplicity_le_nat_log (p := p) j).trans (Nat.log_mono_right hj)

/-! ## Binomial coefficient identities -/

lemma sum_choose_window (a L m : ℕ) :
    (∑ i ∈ Finset.range L, (Nat.choose (a + 1 + i) m : ℤ))
      = (Nat.choose (a + L + 1) (m + 1) : ℤ) - (Nat.choose (a + 1) (m + 1) : ℤ) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ, ih]
    have hstep : (Nat.choose (a + 1 + L) m : ℤ)
        = (Nat.choose (a + (L + 1) + 1) (m + 1) : ℤ)
          - (Nat.choose (a + L + 1) (m + 1) : ℤ) := by
      have hpascal : Nat.choose (a + L + 2) (m + 1)
          = Nat.choose (a + L + 1) m + Nat.choose (a + L + 1) (m + 1) := by
        simpa [Nat.add_assoc] using Nat.choose_succ_succ' (a + L + 1) m
      have hc : (Nat.choose (a + L + 2) (m + 1) : ℤ)
          = (Nat.choose (a + L + 1) m : ℤ) + (Nat.choose (a + L + 1) (m + 1) : ℤ) := by
        exact_mod_cast hpascal
      have hidx1 : a + 1 + L = a + L + 1 := by omega
      have hidx2 : a + (L + 1) + 1 = a + L + 2 := by omega
      rw [hidx1, hidx2, hc]
      ring
    rw [hstep]
    have hidx : a + (L + 1) + 1 = a + L + 2 := by omega
    rw [hidx]
    ring

/-- Telescoping form of the window sum in the binomial basis. -/
lemma window_eq_tele (d : ℕ) (c : ℕ → ℤ) (a L : ℕ) :
    windowSum d c a L =
      ∑ m ∈ Finset.range (d + 1), c m *
        ((Nat.choose (a + L + 1) (m + 1) : ℤ)
          - (Nat.choose (a + 1) (m + 1) : ℤ)) := by
  unfold windowSum polyVal
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m hm
  rw [← Finset.mul_sum]
  congr 1
  exact sum_choose_window a L m

/-- Vandermonde for `Nat.choose`. -/
lemma add_choose_range (m n k : ℕ) :
    (m + n).choose k = ∑ i ∈ Finset.range (k + 1), m.choose i * n.choose (k - i) := by
  rw [Nat.add_choose_eq]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => m.choose i * n.choose j) k

/-- Difference of two binomial coefficients expanded in the shifted window. -/
lemma choose_diff_eq (L b r : ℕ) :
    (Nat.choose (b + L) r : ℤ) - (Nat.choose b r : ℤ)
      = ∑ i ∈ Finset.range r,
          (Nat.choose L (i + 1) : ℤ) * (Nat.choose b (r - (i + 1)) : ℤ) := by
  have h := add_choose_range L b r
  have hcast : (Nat.choose (L + b) r : ℤ)
      = ∑ i ∈ Finset.range (r + 1),
          (Nat.choose L i : ℤ) * (Nat.choose b (r - i) : ℤ) := by
    exact_mod_cast h
  have hsum : (∑ i ∈ Finset.range (r + 1),
      (Nat.choose L i : ℤ) * (Nat.choose b (r - i) : ℤ))
      = (Nat.choose b r : ℤ)
        + ∑ i ∈ Finset.range r,
          (Nat.choose L (i + 1) : ℤ) * (Nat.choose b (r - (i + 1)) : ℤ) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have hcomm : L + b = b + L := by omega
  rw [hcomm] at hcast
  rw [hcast, hsum]
  ring

/-- Mahler coefficient of `V(a,L)` in the basis `C(a+1,r)`. -/
def beta (d : ℕ) (c : ℕ → ℤ) (L r : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc r d, c m * (Nat.choose L (m + 1 - r) : ℤ)

lemma beta_zero_lt (d : ℕ) (c : ℕ → ℤ) (L r : ℕ) (hr : d < r) :
    beta d c L r = 0 := by
  unfold beta
  rw [Finset.Icc_eq_empty_of_lt hr]
  simp

/-- A reflected form of `choose_diff_eq`. -/
lemma sum_choose_shift (L b r : ℕ) :
    (∑ i ∈ Finset.range r, (Nat.choose L (r - i) : ℤ) * (Nat.choose b i : ℤ))
      = (Nat.choose (b + L) r : ℤ) - (Nat.choose b r : ℤ) := by
  have h := choose_diff_eq L b r
  rw [h]
  let f : ℕ → ℤ := fun i =>
    (Nat.choose L (i + 1) : ℤ) * (Nat.choose b (r - (i + 1)) : ℤ)
  have hr : (∑ i ∈ Finset.range r, f (r - 1 - i)) = ∑ i ∈ Finset.range r, f i :=
    Finset.sum_range_reflect f r
  rw [← hr]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < r := Finset.mem_range.mp hi
  have h1 : r - 1 - i + 1 = r - i := by omega
  have h2 : r - (r - 1 - i + 1) = i := by omega
  have h3 : r - (r - i) = i := by omega
  simp [f, h1, h2, h3]

/-- Expansion of `V(a,L)` in the Mahler basis. -/
lemma window_eq_beta (d : ℕ) (c : ℕ → ℤ) (a L : ℕ) :
    windowSum d c a L =
      ∑ r ∈ Finset.range (d + 1), beta d c L r * (Nat.choose (a + 1) r : ℤ) := by
  induction d generalizing a with
  | zero =>
      have h := window_eq_tele 0 c a L
      rw [h]
      simp [beta, Nat.choose_one_right]
  | succ d ih =>
      -- split off the top term m = d+1
      have hsplit : windowSum (d + 1) c a L =
          windowSum d c a L + c (d + 1) *
            ((Nat.choose (a + L + 1) (d + 2) : ℤ)
              - (Nat.choose (a + 1) (d + 2) : ℤ)) := by
        rw [window_eq_tele (d + 1), window_eq_tele d]
        rw [Finset.sum_range_succ]
      rw [hsplit, ih a]
      -- expand beta (d+1) into beta d plus the new term
      have hbeta : ∀ r ∈ Finset.range (d + 2),
          beta (d + 1) c L r =
            (if r ≤ d then beta d c L r else 0)
              + c (d + 1) * (Nat.choose L (d + 2 - r) : ℤ) := by
        intro r hr
        unfold beta
        have hrle : r ≤ d + 1 := by
          have := Finset.mem_range.mp hr
          omega
        have hIcc : (Finset.Icc r (d + 1)) = Finset.Icc r d ∪ {d + 1} := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
          constructor
          · intro h
            rcases lt_or_eq_of_le h.2 with hlt | heq
            · left; exact ⟨h.1, by omega⟩
            · right; omega
          · intro h
            rcases h with ⟨h1, h2⟩ | hEq
            · exact ⟨h1, by omega⟩
            · subst hEq; exact ⟨hrle, le_rfl⟩
        rw [hIcc]
        rw [Finset.sum_union]
        · rw [Finset.sum_singleton]
          by_cases hrd : r ≤ d
          · have hsum : (∑ m ∈ Finset.Icc r d, c m * (Nat.choose L (m + 1 - r) : ℤ))
                = beta d c L r := rfl
            simp [hrd, hsum]
          · have hempty : Finset.Icc r d = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
            simp [hrd, hempty]
        · rw [Finset.disjoint_singleton_right]
          simp
      have hbeta' : ∀ r ∈ Finset.range (d + 2),
          beta (d + 1) c L r * (Nat.choose (a + 1) r : ℤ)
            = ((if r ≤ d then beta d c L r else 0)
                + c (d + 1) * (Nat.choose L (d + 2 - r) : ℤ))
                * (Nat.choose (a + 1) r : ℤ) := by
        intro r hr
        rw [hbeta r hr]
      rw [Finset.sum_congr rfl hbeta']
      have hexp : (∑ r ∈ Finset.range (d + 2),
          ((if r ≤ d then beta d c L r else 0)
              + c (d + 1) * (Nat.choose L (d + 2 - r) : ℤ))
              * (Nat.choose (a + 1) r : ℤ))
          = (∑ r ∈ Finset.range (d + 2),
              (if r ≤ d then beta d c L r else 0) * (Nat.choose (a + 1) r : ℤ))
            + (∑ r ∈ Finset.range (d + 2),
              (c (d + 1) * (Nat.choose L (d + 2 - r) : ℤ)) *
                (Nat.choose (a + 1) r : ℤ)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        ring
      rw [hexp]
      -- split the sum of the if-term
      have hif : (∑ r ∈ Finset.range (d + 2),
            (if r ≤ d then beta d c L r else 0) * (Nat.choose (a + 1) r : ℤ))
          = ∑ r ∈ Finset.range (d + 1), beta d c L r * (Nat.choose (a + 1) r : ℤ) := by
        rw [Finset.sum_range_succ]
        have hlast : (if d + 1 ≤ d then beta d c L (d + 1) else 0)
            * (Nat.choose (a + 1) (d + 1) : ℤ) = 0 := by simp
        rw [hlast, add_zero]
        apply Finset.sum_congr rfl
        intro r hr
        have hr' : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        simp [hr']
      rw [hif]
      have hmul : (∑ r ∈ Finset.range (d + 2),
            (c (d + 1) * (Nat.choose L (d + 2 - r) : ℤ)) *
              (Nat.choose (a + 1) r : ℤ))
          = c (d + 1) * ((Nat.choose (a + 1 + L) (d + 2) : ℤ)
              - (Nat.choose (a + 1) (d + 2) : ℤ)) := by
        have hfac : (∑ r ∈ Finset.range (d + 2),
            (c (d + 1) * (Nat.choose L (d + 2 - r) : ℤ)) *
              (Nat.choose (a + 1) r : ℤ))
            = c (d + 1) * (∑ r ∈ Finset.range (d + 2),
              (Nat.choose L (d + 2 - r) : ℤ) * (Nat.choose (a + 1) r : ℤ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro r hr
          ring
        rw [hfac]
        congr 1
        rw [sum_choose_shift L (a + 1) (d + 2)]
      rw [hmul]
      ring_nf


/-! ## Factorization of the coefficient factors -/

lemma coeffDiv_pos (r : ℕ) (c : ℤ) : 0 < coeffDiv r c := by
  unfold coeffDiv
  have hA : 0 < Lambda r := Lambda_pos r
  have hg : 0 < Nat.gcd (Lambda r) c.natAbs := Nat.gcd_pos_of_pos_left _ hA
  exact Nat.div_pos (Nat.gcd_le_left _ hA) hg

lemma coeffDiv_fac_eq {p : ℕ} (hp : p.Prime) (r : ℕ) (c : ℤ) :
    (coeffDiv r c).factorization p =
      if c = 0 then 0
      else max 0 ((Lambda r).factorization p - c.natAbs.factorization p) := by
  unfold coeffDiv
  by_cases hc : c = 0
  · subst hc
    rw [Int.natAbs_zero, Nat.gcd_zero_right, Nat.div_self (Lambda_pos r)]
    simp
  · have hA : Lambda r ≠ 0 := Lambda_ne_zero r
    have hB : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc
    have hdiv : Nat.gcd (Lambda r) c.natAbs ∣ Lambda r := Nat.gcd_dvd_left _ _
    rw [Nat.factorization_div hdiv]
    rw [Nat.factorization_gcd hA hB]
    simp only [hc, ite_false]
    simp
    omega

lemma multiplier_pos (d : ℕ) (c : ℕ → ℤ) : 0 < multiplier d c := by
  unfold multiplier
  have hne : (Finset.range (d + 1)).lcm (fun m => coeffDiv (m + 1) (c m)) ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro m hm
    exact (coeffDiv_pos (m + 1) (c m)).ne'
  exact Nat.pos_of_ne_zero hne

lemma multiplier_fac (p : ℕ) (d : ℕ) (c : ℕ → ℤ) :
    (multiplier d c).factorization p =
      (Finset.range (d + 1)).sup
        (fun m => (coeffDiv (m + 1) (c m)).factorization p) := by
  unfold multiplier
  exact Finset.factorization_lcm
    (fun m _ => (coeffDiv_pos (m + 1) (c m)).ne') p

/-! ## Divisibility estimates for binomial coefficients -/

lemma int_pow_factorization_dvd {p : ℕ} (hp : p.Prime) {c : ℤ} (hc : c ≠ 0) :
    ((p : ℤ) ^ c.natAbs.factorization p) ∣ c := by
  have hB : c.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hc
  rw [← Nat.cast_pow, Int.natCast_dvd]
  exact (hp.pow_dvd_iff_le_factorization hB).mpr le_rfl

lemma dvd_mul_choose {L j : ℕ} (hL : 1 ≤ L) (hj : 1 ≤ j) :
    L ∣ j * Nat.choose L j := by
  have h := Nat.add_one_mul_choose_eq (L - 1) (j - 1)
  have hL' : L - 1 + 1 = L := Nat.sub_add_cancel hL
  have hj' : j - 1 + 1 = j := Nat.sub_add_cancel hj
  rw [hL', hj'] at h
  refine ⟨Nat.choose (L - 1) (j - 1), ?_⟩
  rw [mul_comm j (Nat.choose L j), ← h]

lemma fac_le_of_dvd_mul {L j C : ℕ} (hL : L ≠ 0) (hj : j ≠ 0) (hC : C ≠ 0)
    (p : ℕ) (hdvd : L ∣ j * C) :
    L.factorization p ≤ j.factorization p + C.factorization p := by
  have hprod : j * C ≠ 0 := mul_ne_zero hj hC
  have hle := (Nat.factorization_le_iff_dvd hL hprod).mpr hdvd
  have hp' := hle p
  rwa [Nat.factorization_mul hj hC, Finsupp.add_apply] at hp'

lemma pow_factorization_sub_dvd_choose {p L j m : ℕ} (hp : p.Prime)
    (hL : 1 ≤ L) (hj : 1 ≤ j) (hjm : j ≤ m + 1) :
    (p : ℤ) ^ (L.factorization p - (Lambda (m + 1)).factorization p) ∣
      (Nat.choose L j : ℤ) := by
  by_cases hjL : j ≤ L
  · have hC0 : Nat.choose L j ≠ 0 := Nat.choose_ne_zero hjL
    have hL0 : L ≠ 0 := by omega
    have hj0 : j ≠ 0 := by omega
    have hfac_le := fac_le_of_dvd_mul hL0 hj0 hC0 p (dvd_mul_choose hL hj)
    have hEjE : j.factorization p ≤ (Lambda (m + 1)).factorization p :=
      Lambda_fac_of_le hp hjm
    have hbound : L.factorization p - (Lambda (m + 1)).factorization p ≤
        (Nat.choose L j).factorization p := by omega
    have hpow := (hp.pow_dvd_iff_le_factorization hC0).mpr hbound
    rw [← Nat.cast_pow]
    exact_mod_cast hpow
  · have hzero : Nat.choose L j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero]
    exact dvd_zero _

lemma pow_factorization_sub_dvd_T {p : ℕ} (hp : p.Prime) (a L m : ℕ) (hL : 1 ≤ L) :
    (p : ℤ) ^ (L.factorization p - (Lambda (m + 1)).factorization p) ∣
      (Nat.choose (a + L + 1) (m + 1) : ℤ)
        - (Nat.choose (a + 1) (m + 1) : ℤ) := by
  have hcd := choose_diff_eq L (a + 1) (m + 1)
  rw [show a + 1 + L = a + L + 1 by omega] at hcd
  rw [hcd]
  apply Finset.dvd_sum
  intro i hi
  have hi' : i < m + 1 := Finset.mem_range.mp hi
  have hj : 1 ≤ i + 1 := by omega
  have hjm : i + 1 ≤ m + 1 := by omega
  have hdvdC := pow_factorization_sub_dvd_choose hp hL hj hjm
  exact dvd_mul_of_dvd_left hdvdC _

/-- The core sufficient divisibility: each prime power leftover after the
`g`-exponent divides the window sum. -/
lemma prime_pow_dvd_window {p : ℕ} (hp : p.Prime) (d : ℕ) (c : ℕ → ℤ) (a L : ℕ)
    (hL : 1 ≤ L) :
    (p : ℤ) ^ (L.factorization p - (multiplier d c).factorization p)
      ∣ windowSum d c a L := by
  rw [window_eq_tele]
  apply Finset.dvd_sum
  intro m hm
  have hmle : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  by_cases hcm : c m = 0
  · simp [hcm]
  · let A := L.factorization p
    let E := (Lambda (m + 1)).factorization p
    let v := (c m).natAbs.factorization p
    let e := (multiplier d c).factorization p
    have hgm_le : (coeffDiv (m + 1) (c m)).factorization p ≤ e := by
      change (coeffDiv (m + 1) (c m)).factorization p ≤
        (multiplier d c).factorization p
      rw [multiplier_fac p d c]
      exact Finset.le_sup (f := fun m => (coeffDiv (m + 1) (c m)).factorization p) hm
    have hgm_eq : (coeffDiv (m + 1) (c m)).factorization p = max 0 (E - v) := by
      have := coeffDiv_fac_eq hp (m + 1) (c m)
      simp only [hcm, ite_false] at this
      simpa [E, v] using this
    have hEbound : E ≤ e + v := by
      rw [hgm_eq] at hgm_le
      omega
    have hT := pow_factorization_sub_dvd_T hp a L m hL
    have hc := int_pow_factorization_dvd hp hcm
    have hprod : ((p : ℤ) ^ (v + (A - E))) ∣ c m *
        ((Nat.choose (a + L + 1) (m + 1) : ℤ)
          - (Nat.choose (a + 1) (m + 1) : ℤ)) := by
      rw [pow_add]
      exact mul_dvd_mul hc hT
    have hexp : A - e ≤ v + (A - E) := by omega
    exact (pow_dvd_pow (p : ℤ) hexp).trans hprod


/-! ## Sufficiency: assembling the multiplier divisibility -/

lemma window_dvd_multiplier_mul (d : ℕ) (c : ℕ → ℤ) (a L : ℕ) (hL : 1 ≤ L) :
    (L : ℤ) ∣ (multiplier d c : ℤ) * windowSum d c a L := by
  by_cases hV : windowSum d c a L = 0
  · simp [hV]
  · set W := (windowSum d c a L).natAbs
    have hW : W ≠ 0 := Int.natAbs_ne_zero.mpr hV
    rw [Int.natCast_dvd]
    rw [Int.natAbs_mul]
    simp only [Int.natAbs_natCast]
    change L ∣ multiplier d c * W
    have hL0 : L ≠ 0 := by omega
    have hprod : multiplier d c * W ≠ 0 := mul_ne_zero (multiplier_pos d c).ne' hW
    rw [← Nat.factorization_le_iff_dvd hL0 hprod]
    intro p
    by_cases hp : p.Prime
    · have hfac_mul : (multiplier d c * W).factorization p =
          (multiplier d c).factorization p + W.factorization p := by
        rw [Nat.factorization_mul (multiplier_pos d c).ne' hW, Finsupp.add_apply]
      rw [hfac_mul]
      have hpowZ := prime_pow_dvd_window hp d c a L hL
      set k := L.factorization p - (multiplier d c).factorization p
      have hpowW : p ^ k ∣ W := by
        have hcast' : (((p ^ k : ℕ) : ℤ) ∣ windowSum d c a L) := by
          simpa [Nat.cast_pow, k] using hpowZ
        exact (Int.natCast_dvd).mp hcast'
      have hk : k ≤ W.factorization p := (hp.pow_dvd_iff_le_factorization hW).mp hpowW
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime L hp]
      exact Nat.zero_le _


/-! ## Mahler basis independence modulo `m` -/

lemma dvd_coeff_of_dvd_eval_choose (m : ℕ) (hm : 0 < m) (d : ℕ) (γ : ℕ → ℤ)
    (h : ∀ a : ℕ, (m : ℤ) ∣
      ∑ r ∈ Finset.range (d + 1), γ r * (Nat.choose a r : ℤ)) :
    ∀ r ≤ d, (m : ℤ) ∣ γ r := by
  have main : ∀ r, r ≤ d → (m : ℤ) ∣ γ r := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      rcases r with _ | r
      · have h0 := h 0
        have hsum : (∑ s ∈ Finset.range (d + 1),
            γ s * (Nat.choose 0 s : ℤ)) = γ 0 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro s hs hne
            have hpos : 0 < s := Nat.pos_of_ne_zero hne
            rw [Nat.choose_eq_zero_of_lt hpos, Nat.cast_zero, mul_zero]
          · intro hnot
            simp at hnot
        rwa [hsum] at h0
      · have hval := h (r + 1)
        have hsum_sub : (∑ s ∈ Finset.range (r + 2),
              γ s * (Nat.choose (r + 1) s : ℤ))
            = ∑ s ∈ Finset.range (d + 1),
              γ s * (Nat.choose (r + 1) s : ℤ) := by
          apply Finset.sum_subset
          · intro s hs
            have := Finset.mem_range.mp hs
            exact Finset.mem_range.mpr (by omega)
          · intro s hs1 hs2
            have hs1' := Finset.mem_range.mp hs1
            have hs2' : ¬ s < r + 2 := by simpa using hs2
            have hlt : r + 1 < s := by omega
            rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
        rw [← hsum_sub] at hval
        rw [Finset.sum_range_succ] at hval
        have hdiag : (Nat.choose (r + 1) (r + 1) : ℤ) = 1 := by simp
        rw [hdiag, mul_one] at hval
        have hprev : (m : ℤ) ∣ ∑ s ∈ Finset.range (r + 1),
            γ s * (Nat.choose (r + 1) s : ℤ) := by
          apply Finset.dvd_sum
          intro s hs
          have hsr : s < r + 1 := Finset.mem_range.mp hs
          have hsd : s ≤ d := by omega
          exact dvd_mul_of_dvd_left (ih s hsr hsd) _
        have hsub := dvd_sub hval hprev
        have hring : ((∑ s ∈ Finset.range (r + 1),
              γ s * (Nat.choose (r + 1) s : ℤ)) + γ (r + 1))
            - (∑ s ∈ Finset.range (r + 1),
              γ s * (Nat.choose (r + 1) s : ℤ)) = γ (r + 1) := by ring
        rwa [hring] at hsub
  intro r hr
  exact main r hr

lemma sum_choose_succ_expand (d : ℕ) (β : ℕ → ℤ) (a : ℕ) :
    (∑ r ∈ Finset.range (d + 1), β r * (Nat.choose (a + 1) r : ℤ))
      = ∑ s ∈ Finset.range (d + 1),
          (β s + (if s + 1 ≤ d then β (s + 1) else 0)) * (Nat.choose a s : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
      have h1 : (∑ r ∈ Finset.range (d + 2), β r * (Nat.choose (a + 1) r : ℤ))
          = (∑ r ∈ Finset.range (d + 1), β r * (Nat.choose (a + 1) r : ℤ))
            + β (d + 1) * (Nat.choose (a + 1) (d + 1) : ℤ) := by
        rw [Finset.sum_range_succ]
      rw [h1, ih]
      have hsplit : (∑ s ∈ Finset.range (d + 2),
          (β s + (if s + 1 ≤ d + 1 then β (s + 1) else 0)) * (Nat.choose a s : ℤ))
          = (∑ s ∈ Finset.range (d + 1),
              (β s + (if s + 1 ≤ d then β (s + 1) else 0)) * (Nat.choose a s : ℤ))
            + β (d + 1) * (Nat.choose a d : ℤ)
            + β (d + 1) * (Nat.choose a (d + 1) : ℤ) := by
        rw [Finset.sum_range_succ]
        have hlast : (β (d + 1) + (if d + 1 + 1 ≤ d + 1 then β (d + 2) else 0))
            * (Nat.choose a (d + 1) : ℤ)
            = β (d + 1) * (Nat.choose a (d + 1) : ℤ) := by
          have hfalse : ¬ (d + 1 + 1 ≤ d + 1) := by omega
          rw [if_neg hfalse, add_zero]
        rw [hlast]
        rw [Finset.sum_range_succ]
        have hd : (β d + (if d + 1 ≤ d + 1 then β (d + 1) else 0))
              * (Nat.choose a d : ℤ)
            = (β d + (if d + 1 ≤ d then β (d + 1) else 0)) * (Nat.choose a d : ℤ)
              + β (d + 1) * (Nat.choose a d : ℤ) := by
          have hfalse : ¬ (d + 1 ≤ d) := by omega
          rw [if_neg hfalse, if_pos le_rfl]
          ring
        rw [hd]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [Nat.add_le_add_iff_right]
        have hsum_eq : (∑ x ∈ Finset.range d,
              (β x + (if x ≤ d then β (x + 1) else 0)) * (Nat.choose a x : ℤ))
            = (∑ x ∈ Finset.range d,
              (β x + (if x + 1 ≤ d then β (x + 1) else 0)) * (Nat.choose a x : ℤ)) := by
          apply Finset.sum_congr rfl
          intro x hx
          have hx' : x < d := Finset.mem_range.mp hx
          rw [if_pos (by omega), if_pos (by omega)]
        rw [hsum_eq]
        ring
      rw [hsplit]
      have hpascal := Nat.choose_succ_succ' a d
      have hcast : (Nat.choose (a + 1) (d + 1) : ℤ)
          = (Nat.choose a d : ℤ) + (Nat.choose a (d + 1) : ℤ) := by
        exact_mod_cast hpascal
      rw [hcast]
      ring

lemma eval_succ_eq_choose (d : ℕ) (β : ℕ → ℤ) (a : ℕ) :
    (∑ r ∈ Finset.range (d + 1), β r * (Nat.choose (a + 1) r : ℤ))
      = ∑ s ∈ Finset.range (d + 1),
          (β s + (if s + 1 ≤ d then β (s + 1) else 0)) * (Nat.choose a s : ℤ) :=
  sum_choose_succ_expand d β a

lemma dvd_coeff_of_dvd_eval_choose_succ (m : ℕ) (hm : 0 < m) (d : ℕ) (β : ℕ → ℤ)
    (h : ∀ a : ℕ, (m : ℤ) ∣
      ∑ r ∈ Finset.range (d + 1), β r * (Nat.choose (a + 1) r : ℤ)) :
    ∀ r ≤ d, (m : ℤ) ∣ β r := by
  let γ : ℕ → ℤ := fun s => β s + (if s + 1 ≤ d then β (s + 1) else 0)
  have hγ : ∀ a : ℕ, (m : ℤ) ∣
      ∑ s ∈ Finset.range (d + 1), γ s * (Nat.choose a s : ℤ) := by
    intro a
    rw [← eval_succ_eq_choose d β a]
    exact h a
  have hdivγ : ∀ s ≤ d, (m : ℤ) ∣ γ s :=
    dvd_coeff_of_dvd_eval_choose m hm d γ hγ
  have hdesc : ∀ k, k ≤ d → (m : ℤ) ∣ β (d - k) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hγd := hdivγ d le_rfl
      have hif : ¬ (d + 1 ≤ d) := by omega
      simpa [γ, hif] using hγd
    | succ k ih =>
      intro hk
      have hk' : k ≤ d := by omega
      have hprev := ih hk'
      have hk2 : d - (k + 1) = d - k - 1 := by omega
      rw [hk2]
      have hγs := hdivγ (d - k - 1) (by omega)
      have hif : d - k - 1 + 1 ≤ d := by omega
      have hindex : d - k - 1 + 1 = d - k := by omega
      have hγform : γ (d - k - 1) = β (d - k - 1) + β (d - k) := by
        change β (d - k - 1) +
            (if d - k - 1 + 1 ≤ d then β (d - k - 1 + 1) else 0)
          = β (d - k - 1) + β (d - k)
        rw [if_pos hif, hindex]
      rw [hγform] at hγs
      have hsub := dvd_sub hγs hprev
      have hring : (β (d - k - 1) + β (d - k)) - β (d - k) = β (d - k - 1) := by ring
      rwa [hring] at hsub
  intro r hr
  have := hdesc (d - r) (by omega)
  have hdr : d - (d - r) = r := by omega
  rwa [hdr] at this


/-! ## Sharpness: the exceptional Mahler coefficient -/

lemma beta_exact_valuation {p d m : ℕ} (hp : p.Prime) (c : ℕ → ℤ)
    (hmd : m ≤ d) (hcm : c m ≠ 0)
    {e : ℕ}
    (hme : (Lambda (m + 1)).factorization p = e + (c m).natAbs.factorization p)
    (hmin : ∀ m' < m, c m' = 0 ∨
      (Lambda (m' + 1)).factorization p < e + (c m').natAbs.factorization p) :
    let E := (Lambda (m + 1)).factorization p
    let L := p ^ E
    let r := m + 1 - L
    (beta d c L r).natAbs.factorization p = (c m).natAbs.factorization p ∧
      beta d c L r ≠ 0 := by
  intro E L r
  let v := (c m).natAbs.factorization p
  have hELog : E = Nat.log p (m + 1) := Lambda_fac p hp (m + 1)
  have hLle : L ≤ m + 1 := by
    rw [show L = p ^ Nat.log p (m + 1) by simp [L, hELog]]
    exact Nat.pow_log_le_self p (by omega)
  have hLpos : 0 < L := pow_pos hp.pos E
  have hLfac : L.factorization p = E := by
    dsimp [L]
    exact Nat.factorization_pow_self hp
  have hmem_m : m ∈ Finset.Icc r d := by
    rw [Finset.mem_Icc]
    constructor
    · dsimp [r]; omega
    · exact hmd
  have hcm_abs : (c m).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hcm
  have hcm_v_ne : ¬ (p : ℤ) ^ (v + 1) ∣ c m := by
    intro hdvd
    have hdvd' : ((p ^ (v + 1) : ℕ) : ℤ) ∣ c m := by
      simpa [Nat.cast_pow] using hdvd
    have hnat : p ^ (v + 1) ∣ (c m).natAbs := (Int.natCast_dvd).mp hdvd'
    have hle := (hp.pow_dvd_iff_le_factorization hcm_abs).mp hnat
    dsimp [v] at hle
    omega
  have hterms : ∀ m' ∈ (Finset.Icc r d).erase m,
      (p : ℤ) ^ (v + 1) ∣ c m' * (Nat.choose L (m' + 1 - r) : ℤ) := by
    intro m' hm'
    rw [Finset.mem_erase] at hm'
    obtain ⟨hne, hm'Icc⟩ := hm'
    rw [Finset.mem_Icc] at hm'Icc
    have hm'r : r ≤ m' := hm'Icc.1
    by_cases hcm' : c m' = 0
    · simp [hcm']
    · have hlt_or : m' < m ∨ m < m' := Nat.lt_or_gt_of_ne hne
      rcases hlt_or with hlt | hgt
      · have hE' : (Lambda (m' + 1)).factorization p <
            e + (c m').natAbs.factorization p := by
          rcases hmin m' hlt with h0 | hlt2
          · exact absurd h0 hcm'
          · exact hlt2
        have hE'_lt : (Lambda (m' + 1)).factorization p <
            E - v + (c m').natAbs.factorization p := by
          have hme' : E = e + v := by simpa [E, v] using hme
          omega
        let i := m' + 1 - r
        have hi_pos : 1 ≤ i := by dsimp [i]; omega
        have hi_le : i ≤ L := by
          dsimp [i]
          -- r = m + 1 - L, and m' < m
          have hrdef : r = m + 1 - L := rfl
          omega
        have hi_le_m' : i ≤ m' + 1 := by dsimp [i]; omega
        have hC := pow_factorization_sub_dvd_choose hp hLpos hi_pos hi_le_m'
        have hCdvd : (p : ℤ) ^ (E - (Lambda (m' + 1)).factorization p) ∣
            (Nat.choose L i : ℤ) := by
          have hLfac' : L.factorization p = E := hLfac
          rw [hLfac'] at hC
          exact hC
        have hc := int_pow_factorization_dvd hp hcm'
        have hprod : (p : ℤ) ^ ((c m').natAbs.factorization p +
            (E - (Lambda (m' + 1)).factorization p)) ∣
            c m' * (Nat.choose L i : ℤ) := by
          rw [pow_add]
          exact mul_dvd_mul hc hCdvd
        have hexp : v + 1 ≤ (c m').natAbs.factorization p +
            (E - (Lambda (m' + 1)).factorization p) := by omega
        exact (pow_dvd_pow (p : ℤ) hexp).trans (by simpa [i] using hprod)
      · -- m < m': choose coefficient vanishes
        have hi_gt : L < m' + 1 - r := by omega
        have hzero : Nat.choose L (m' + 1 - r) = 0 := Nat.choose_eq_zero_of_lt hi_gt
        simp [hzero]
  have hsum_split : beta d c L r = c m +
      ∑ m' ∈ (Finset.Icc r d).erase m,
        c m' * (Nat.choose L (m' + 1 - r) : ℤ) := by
    unfold beta
    rw [← Finset.add_sum_erase (s := Finset.Icc r d) (a := m)
      (f := fun m' => c m' * (Nat.choose L (m' + 1 - r) : ℤ)) hmem_m]
    have hself : m + 1 - r = L := by dsimp [r]; omega
    simp [hself]
  have hsum_dvd : (p : ℤ) ^ (v + 1) ∣
      ∑ m' ∈ (Finset.Icc r d).erase m,
        c m' * (Nat.choose L (m' + 1 - r) : ℤ) :=
    Finset.dvd_sum hterms
  have hbeta_sub : (p : ℤ) ^ (v + 1) ∣ beta d c L r - c m := by
    rw [hsum_split]
    simpa using hsum_dvd
  have hbeta_ne : beta d c L r ≠ 0 := by
    intro hb0
    have hdiv : (p : ℤ) ^ (v + 1) ∣ c m := by
      have h1 : (p : ℤ) ^ (v + 1) ∣ beta d c L r := by simp [hb0]
      have h2 := dvd_sub h1 hbeta_sub
      have : beta d c L r - (beta d c L r - c m) = c m := by ring
      rwa [this] at h2
    exact hcm_v_ne hdiv
  have hbeta_abs : (beta d c L r).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hbeta_ne
  have hpv_c : (p : ℤ) ^ v ∣ c m := int_pow_factorization_dvd hp hcm
  have hbeta_sub_v : (p : ℤ) ^ v ∣ beta d c L r - c m := by
    have h1 : (p : ℤ) ^ v ∣ (p : ℤ) ^ (v + 1) := pow_dvd_pow (p : ℤ) (by omega)
    exact h1.trans hbeta_sub
  have hpv_beta : (p : ℤ) ^ v ∣ beta d c L r := by
    have him := dvd_add hpv_c hbeta_sub_v
    have hring : c m + (beta d c L r - c m) = beta d c L r := by ring
    rwa [hring] at him
  have hle_v : v ≤ (beta d c L r).natAbs.factorization p := by
    have hnat : p ^ v ∣ (beta d c L r).natAbs :=
      (Int.natCast_dvd).mp (by simpa [Nat.cast_pow] using hpv_beta)
    exact (hp.pow_dvd_iff_le_factorization hbeta_abs).mp hnat
  have hle_anti : (beta d c L r).natAbs.factorization p ≤ v := by
    by_contra hnot
    have hgt : v + 1 ≤ (beta d c L r).natAbs.factorization p := by omega
    have hnat : p ^ (v + 1) ∣ (beta d c L r).natAbs :=
      (hp.pow_dvd_iff_le_factorization hbeta_abs).mpr hgt
    have hdvdb : (p : ℤ) ^ (v + 1) ∣ beta d c L r := by
      rw [← Nat.cast_pow, Int.natCast_dvd]
      exact hnat
    have hsub := dvd_sub hdvdb hbeta_sub
    have hring : beta d c L r - (beta d c L r - c m) = c m := by ring
    rw [hring] at hsub
    exact hcm_v_ne hsub
  exact ⟨le_antisymm hle_anti hle_v, hbeta_ne⟩


/-- Minimality: any integer satisfying the window divisibility is divisible by
`multiplier d c`. -/
lemma multiplier_dvd_of_forall (d : ℕ) (c : ℕ → ℤ) {h : ℕ} (hh : 0 < h)
    (hdvd : ∀ a L : ℕ, 1 ≤ L → (L : ℤ) ∣ (h : ℤ) * windowSum d c a L) :
    multiplier d c ∣ h := by
  have hpos : 0 < multiplier d c := multiplier_pos d c
  rw [← Nat.factorization_le_iff_dvd hpos.ne' hh.ne']
  intro p
  by_cases hp : p.Prime
  · set e := (multiplier d c).factorization p with he_def
    by_cases he0 : e = 0
    · rw [he0]
      exact Nat.zero_le _
    · have hepos : 0 < e := Nat.pos_of_ne_zero he0
      let P : ℕ → Prop := fun m =>
        m ≤ d ∧ (coeffDiv (m + 1) (c m)).factorization p = e
      have hPex : ∃ m, P m := by
        have hnon : (Finset.range (d + 1)).Nonempty :=
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos d)⟩
        obtain ⟨m, hm, hmeq⟩ := Finset.exists_mem_eq_sup (Finset.range (d + 1)) hnon
          (fun m => (coeffDiv (m + 1) (c m)).factorization p)
        refine ⟨m, ?_, ?_⟩
        · exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        · rw [he_def, multiplier_fac p d c]
          exact hmeq.symm
      let m := Nat.find hPex
      have hmP : P m := Nat.find_spec hPex
      have hm_min : ∀ k < m, ¬ P k := fun k hk => Nat.find_min hPex hk
      have hmd : m ≤ d := hmP.1
      have hgm : (coeffDiv (m + 1) (c m)).factorization p = e := hmP.2
      have hcm : c m ≠ 0 := by
        intro h0
        rw [coeffDiv_fac_eq hp (m + 1) (c m)] at hgm
        simp [h0] at hgm
        omega
      let v := (c m).natAbs.factorization p
      let E := (Lambda (m + 1)).factorization p
      let L := p ^ E
      let r : ℕ := m + 1 - L
      have hgm_eq : (coeffDiv (m + 1) (c m)).factorization p = max 0 (E - v) := by
        rw [coeffDiv_fac_eq hp (m + 1) (c m)]
        simp [hcm, E, v]
      have hEv : E = e + v := by
        rw [hgm_eq] at hgm
        omega
      have hmin : ∀ m' < m, c m' = 0 ∨
          (Lambda (m' + 1)).factorization p < e + (c m').natAbs.factorization p := by
        intro m' hm'
        by_cases h0 : c m' = 0
        · left; exact h0
        · right
          have hle : (coeffDiv (m' + 1) (c m')).factorization p ≤ e := by
            change (coeffDiv (m' + 1) (c m')).factorization p ≤
              (multiplier d c).factorization p
            rw [multiplier_fac p d c]
            exact Finset.le_sup
              (f := fun m => (coeffDiv (m + 1) (c m)).factorization p)
              (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (by omega)))
          have hfac := coeffDiv_fac_eq hp (m' + 1) (c m')
          simp only [h0, ite_false] at hfac
          rw [hfac] at hle
          have hnot : ¬ (m' ≤ d ∧ (coeffDiv (m' + 1) (c m')).factorization p = e) :=
            hm_min m' hm'
          have hne : (coeffDiv (m' + 1) (c m')).factorization p ≠ e := by
            intro hEq
            exact hnot ⟨by omega, hEq⟩
          omega
      have hfacL : L.factorization p = E := by
        dsimp [L]
        exact Nat.factorization_pow_self hp
      have hLpos : 0 < L := pow_pos hp.pos E
      have hbeta_info := beta_exact_valuation hp c hmd hcm hEv hmin
      have hbeta_val : (beta d c L r).natAbs.factorization p = v := hbeta_info.1
      have hbeta_ne : beta d c L r ≠ 0 := hbeta_info.2
      have hwindow_v : ∀ a : ℕ, (p : ℤ) ^ v ∣ windowSum d c a L := by
        intro a
        have hpow := prime_pow_dvd_window hp d c a L (by omega : 1 ≤ L)
        have hexp : L.factorization p - e = v := by rw [hfacL, hEv]; omega
        rw [hexp] at hpow
        exact hpow
      have hbeta_not : ¬ ((p : ℤ) ^ (v + 1) ∣ beta d c L r) := by
        intro hd
        have hnat : p ^ (v + 1) ∣ (beta d c L r).natAbs := by
          have hd' : ((p ^ (v + 1) : ℕ) : ℤ) ∣ beta d c L r := by
            simpa [Nat.cast_pow] using hd
          exact (Int.natCast_dvd).mp hd'
        have hbeta_abs : (beta d c L r).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hbeta_ne
        have hle := (hp.pow_dvd_iff_le_factorization hbeta_abs).mp hnat
        rw [hbeta_val] at hle
        omega
      have hexists : ∃ a : ℕ, ¬ ((p : ℤ) ^ (v + 1) ∣ windowSum d c a L) := by
        by_contra hall
        push Not at hall
        have hbeta_all : ∀ s ≤ d, (p : ℤ) ^ (v + 1) ∣ beta d c L s := by
          apply dvd_coeff_of_dvd_eval_choose_succ (p ^ (v + 1)) (pow_pos hp.pos _) d
          intro a
          have hh' := hall a
          rwa [window_eq_beta] at hh'
        exact hbeta_not (hbeta_all r (by dsimp [r]; omega))
      obtain ⟨a, ha⟩ := hexists
      have hVdvd := hdvd a L (by omega : 1 ≤ L)
      set W := (windowSum d c a L).natAbs
      have hW0 : W ≠ 0 := by
        intro hzero
        apply ha
        have hz : windowSum d c a L = 0 := Int.natAbs_eq_zero.mp hzero
        simp [hz]
      have hnat_dvd : L ∣ h * W := by
        have hh' := (Int.natCast_dvd).mp hVdvd
        have hprod_abs : ((h : ℤ) * windowSum d c a L).natAbs = h * W := by
          rw [Int.natAbs_mul]
          simp [W]
        rwa [hprod_abs] at hh'
      have hWv : p ^ v ∣ W := by
        have hcast : ((p ^ v : ℕ) : ℤ) ∣ windowSum d c a L := by
          simpa [Nat.cast_pow] using hwindow_v a
        exact (Int.natCast_dvd).mp hcast
      have hWnotv1 : ¬ p ^ (v + 1) ∣ W := by
        intro hd
        apply ha
        have hcast : ((p ^ (v + 1) : ℕ) : ℤ) ∣ windowSum d c a L := by
          apply Int.natCast_dvd.mpr
          simpa [W] using hd
        simpa [Nat.cast_pow] using hcast
      have hWfac : W.factorization p = v := by
        have hle := (hp.pow_dvd_iff_le_factorization hW0).mp hWv
        have hlt : ¬ (v + 1 ≤ W.factorization p) := by
          intro hgt
          exact hWnotv1 ((hp.pow_dvd_iff_le_factorization hW0).mpr hgt)
        omega
      have hprod0 : h * W ≠ 0 := mul_ne_zero hh.ne' hW0
      have hleL := (Nat.factorization_le_iff_dvd hLpos.ne' hprod0).mpr hnat_dvd
      have hple := hleL p
      rw [Nat.factorization_mul hh.ne' hW0, Finsupp.add_apply, hfacL, hWfac] at hple
      change e ≤ h.factorization p
      omega
  · rw [Nat.factorization_eq_zero_of_not_prime (multiplier d c) hp]
    exact Nat.zero_le _

/-- Main theorem: the exact least positive multiplier. -/
theorem main (d : ℕ) (c : ℕ → ℤ) :
    IsLeast { g : ℕ | 0 < g ∧
      ∀ a L : ℕ, 1 ≤ L → (L : ℤ) ∣ (g : ℤ) * windowSum d c a L }
      (multiplier d c) := by
  refine ⟨?_, ?_⟩
  · refine ⟨multiplier_pos d c, ?_⟩
    intro a L hL
    exact window_dvd_multiplier_mul d c a L hL
  · intro g hg
    exact Nat.le_of_dvd hg.1 (multiplier_dvd_of_forall d c hg.1 hg.2)

end MO519892
