module

public import ProofGen.A109905.Divisibility
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# OEIS A109905 — Constructive Composite Coverings (Programme B)

Legendre-symbol divisibility bridge and interval-covering characterization:
- `exists_dvd_P_iff_legendreSym`: for an odd prime `p ≤ n` with `p ∤ n^2 + 4`,
  `(∃ k, p ∣ P n k) ↔ legendreSym p (n^2 + 4) = 1`.
  Note: the hypothesis `p ≤ n` is strictly necessary (counterexample: `n = 2`, `p = 7`).
-/

@[expose] public section

namespace ProofGen.A109905

/--
Legendre-symbol bridge for odd primes `p ≤ n` with `p ∤ n^2 + 4`:
some `P n k` is divisible by `p` iff `n^2 + 4` is a quadratic residue mod `p`.
The hypothesis `hpn : p ≤ n` is necessary (e.g., `n = 2, p = 7` is a counterexample without it).
-/
theorem exists_dvd_P_iff_legendreSym {p n : ℕ} [Fact p.Prime] (hodd : p ≠ 2) (hpn : p ≤ n)
    (hnsq : ((n ^ 2 + 4 : ℕ) : ZMod p) ≠ 0) :
    (∃ k, p ∣ P n k) ↔ legendreSym p ((n ^ 2 + 4 : ℕ) : ℤ) = 1 := by
  have hp : p.Prime := Fact.out
  constructor
  · rintro ⟨k, hk⟩
    have hkn : k ≤ n := by
      by_contra h
      push Not at h
      have hzero : n - k = 0 := by omega
      unfold P at hk
      rw [hzero, mul_zero, zero_add] at hk
      exact hp.ne_one (Nat.dvd_one.mp hk)
    have hsq := (dvd_P_iff_zmod_sq hp hodd hkn).mp hk
    rw [legendreSym.eq_one_iff' p hnsq]
    refine ⟨(n : ZMod p) - 2 * (k : ZMod p), ?_⟩
    push_cast
    simpa [pow_two] using hsq.symm
  · intro hleg
    have his : IsSquare ((n ^ 2 + 4 : ℕ) : ZMod p) :=
      (legendreSym.eq_one_iff' p hnsq).mp hleg
    obtain ⟨s, hs⟩ := his
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro hzero
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
      have hge : 2 ≤ p := hp.two_le
      exact hodd (by omega)
    set k0 : ZMod p := ((n : ZMod p) - s) * (2 : ZMod p)⁻¹ with hk0def
    have hkn : k0.val ≤ n := by
      have := ZMod.val_lt k0
      omega
    refine ⟨k0.val, ?_⟩
    have hk0 : ((k0.val : ℕ) : ZMod p) = k0 := ZMod.natCast_zmod_val k0
    apply (dvd_P_iff_zmod_sq hp hodd hkn).mpr
    have h2' : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
    have hmain : (n : ZMod p) - 2 * k0 = s := by
      rw [hk0def]
      calc
        (n : ZMod p) - 2 * ((n - s) * 2⁻¹) = (n : ZMod p) - (n - s) * (2 * 2⁻¹) := by ring
        _ = s := by rw [h2']; ring
    rw [hk0, hmain, pow_two, ← hs]
    push_cast
    ring

/-- Exact small-factor certificate characterization (Wave 2): for `n ≥ 2`, `a n = 0` iff
every candidate `P n k` (`1 ≤ k ≤ n / 2`) has a proper prime divisor `p ≤ n / 2 + 1`. -/
theorem a_eq_zero_iff_forall_exists_prime_dvd_le {n : ℕ} (hn : 2 ≤ n) :
    a n = 0 ↔ ∀ k ∈ Finset.Icc 1 (n / 2),
      ∃ p : ℕ, p.Prime ∧ p ∣ P n k ∧ p ≤ n / 2 + 1 ∧ p < P n k := by
  constructor
  · intro hz k hk
    rw [Finset.mem_Icc] at hk
    have hP2 : 2 ≤ P n k := two_le_P hn hk.1 hk.2
    have hnp : ¬ (P n k).Prime := (a_eq_zero_iff n).mp hz k (Finset.mem_Icc.mpr hk)
    have hne1 : P n k ≠ 1 := by omega
    have hsq : (P n k).minFac ^ 2 ≤ P n k :=
      Nat.minFac_sq_le_self (by omega) hnp
    have hp2 : 2 ≤ (P n k).minFac := (Nat.minFac_prime hne1).two_le
    refine ⟨(P n k).minFac, Nat.minFac_prime hne1, Nat.minFac_dvd _, ?_, ?_⟩
    · have h4 : 4 * P n k ≤ n ^ 2 + 4 := four_mul_P_le (show 2 * k ≤ n by omega)
      have hdiv : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      have hr : n % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt n (by norm_num))
      have hkey : n ^ 2 + 4 ≤ 4 * (n / 2 + 1) ^ 2 := by nlinarith
      have hle : (P n k).minFac ^ 2 ≤ (n / 2 + 1) ^ 2 := by nlinarith
      exact Nat.mul_self_le_mul_self_iff.mp (by simpa [pow_two] using hle)
    · nlinarith
  · intro h
    rw [a_eq_zero_iff]
    intro k hk hp
    obtain ⟨p, hpp, hpdvd, _, hplt⟩ := h k hk
    exact not_prime_of_dvd_of_lt hpp.one_lt hplt hpdvd hp

/-- Unconditional product lower bound (Wave 2, Agent 2 §2.1 sharpened via Theorem C):
any finite set `Q` of moduli `> 1` covering `[1, n / 2]` satisfies `n / 2 < ∏ q ∈ Q, q`. -/
theorem prod_covering_gt {n : ℕ} (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 < q)
    (hcov : ∀ k ∈ Finset.Icc 1 (n / 2), ∃ q ∈ Q, q ∣ P n k) :
    n / 2 < Q.prod id := by
  by_contra hle
  push Not at hle
  have hpos : 0 < Q.prod id := Nat.pos_of_ne_zero <| Finset.prod_ne_zero_iff.mpr fun q hq =>
    Nat.ne_of_gt (lt_trans Nat.zero_lt_one (hQ q hq))
  obtain ⟨q, hq, hd⟩ := hcov (Q.prod id) (Finset.mem_Icc.mpr ⟨hpos, hle⟩)
  unfold P at hd
  have h1 : q ∣ Q.prod id * (n - Q.prod id) :=
    dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hq) (n - Q.prod id)
  have h2 : q ∣ 1 := (Nat.dvd_add_right h1).mp hd
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (by decide) h2)) (hQ q hq)

/-- Pairwise-coprime moduli satisfy `Q.lcm id = Q.prod id`, lifting `n < Q.prod id`
to `n < Q.lcm id` (corrected Wave 2 Agent 5 core). -/
theorem lcm_eq_prod_of_pairwise_coprime (Q : Finset ℕ)
    (hcop : ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → Nat.Coprime q r) :
    Q.lcm id = Q.prod id := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ q ∈ s, ∀ r ∈ s, q ≠ r → Nat.Coprime q r :=
      fun q hq r hr hqr =>
        hcop q (Finset.mem_insert_of_mem hq) r (Finset.mem_insert_of_mem hr) hqr
    have ha' : Nat.Coprime a (s.prod id) := by
      rw [Nat.coprime_prod_right_iff]
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [Finset.lcm_insert, Finset.prod_insert ha, ih hs]
    exact ha'.lcm_eq_mul

/-- Unconditional lcm lower bound for a prime covering set of `[1, n / 2]`:
`n / 2 < Q.lcm id`. -/
theorem lcm_covering_primes_gt {n : ℕ} (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hcov : ∀ k ∈ Finset.Icc 1 (n / 2), ∃ q ∈ Q, q ∣ P n k) :
    n / 2 < Q.lcm id := by
  have hcop : ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → Nat.Coprime q r := fun q hq r hr hqr =>
    (Nat.coprime_primes (hQ q hq) (hQ r hr)).mpr hqr
  rw [lcm_eq_prod_of_pairwise_coprime Q hcop]
  exact prod_covering_gt Q (fun q hq => (hQ q hq).one_lt) hcov

/-- Negative regression noted by Wave 2 Agent 5: `Q = {2}` satisfies
`d^2 ≡ 4^2 + 4 (mod 2)` on all even `d`, yet `¬ (4 < ({2} : Finset ℕ).lcm id)`. -/
theorem lcm_q2_regression : ¬ (4 < ({2} : Finset ℕ).lcm id) := by decide

/-- Exact Jacobsthal character sum (Wave 3 Agent 1):
for every odd prime `p`, `∑ n : ZMod p, legendreSym p ((n.val : ℤ) ^ 2 + 4) = -1`. -/
theorem sum_legendreSym_n_sq_add_four (p : ℕ) [Fact p.Prime] (hodd : p ≠ 2) :
    ∑ n : ZMod p, legendreSym p ((n.val : ℤ) ^ 2 + 4) = -1 := by
  classical
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge : 2 ≤ p := hp.two_le
    exact hodd (by omega)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2ne h2ne
  let S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter fun q => q.2 ^ 2 = q.1 ^ 2 + 4
  let T : Finset (ZMod p) := Finset.univ.filter fun u => u ≠ 0
  have hST : S.card = T.card := by
    refine Finset.card_bij (fun q _ => q.2 - q.1) ?_ ?_ ?_
    · intro q hq
      have heq : q.2 ^ 2 = q.1 ^ 2 + 4 := (Finset.mem_filter.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hsub
      have hmul : (q.2 - q.1) * (q.2 + q.1) = 4 := by
        calc (q.2 - q.1) * (q.2 + q.1) = q.2 ^ 2 - q.1 ^ 2 := by ring
          _ = 4 := by rw [heq]; ring
      rw [hsub, zero_mul] at hmul
      exact h4ne hmul.symm
    · intro q₁ hq₁ q₂ hq₂ heq
      have e1 : (q₁.2 - q₁.1) * (q₁.2 + q₁.1) = 4 := by
        have h := (Finset.mem_filter.mp hq₁).2
        calc (q₁.2 - q₁.1) * (q₁.2 + q₁.1) = q₁.2 ^ 2 - q₁.1 ^ 2 := by ring
          _ = 4 := by rw [h]; ring
      have e2 : (q₂.2 - q₂.1) * (q₂.2 + q₂.1) = 4 := by
        have h := (Finset.mem_filter.mp hq₂).2
        calc (q₂.2 - q₂.1) * (q₂.2 + q₂.1) = q₂.2 ^ 2 - q₂.1 ^ 2 := by ring
          _ = 4 := by rw [h]; ring
      have hne : q₁.2 - q₁.1 ≠ 0 := by
        intro hz; rw [hz, zero_mul] at e1; exact h4ne e1.symm
      have hadd : q₁.2 + q₁.1 = q₂.2 + q₂.1 := by
        rw [← heq] at e2
        exact mul_left_cancel₀ hne (e1.trans e2.symm)
      have h2y : 2 * q₁.2 = 2 * q₂.2 := by
        calc 2 * q₁.2 = (q₁.2 - q₁.1) + (q₁.2 + q₁.1) := by ring
          _ = (q₂.2 - q₂.1) + (q₂.2 + q₂.1) := by rw [heq, hadd]
          _ = 2 * q₂.2 := by ring
      have h2x : 2 * q₁.1 = 2 * q₂.1 := by
        calc 2 * q₁.1 = (q₁.2 + q₁.1) - (q₁.2 - q₁.1) := by ring
          _ = (q₂.2 + q₂.1) - (q₂.2 - q₂.1) := by rw [heq, hadd]
          _ = 2 * q₂.1 := by ring
      exact Prod.ext (mul_left_cancel₀ h2ne h2x) (mul_left_cancel₀ h2ne h2y)
    · intro u hu
      have hune : u ≠ 0 := (Finset.mem_filter.mp hu).2
      let x : ZMod p := (4 * u⁻¹ - u) * (2 : ZMod p)⁻¹
      let y : ZMod p := (4 * u⁻¹ + u) * (2 : ZMod p)⁻¹
      have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
      have huinv : u * u⁻¹ = 1 := mul_inv_cancel₀ hune
      have hsub : y - x = u := by
        calc y - x = (2 * u) * (2 : ZMod p)⁻¹ := by dsimp [x, y]; ring
          _ = u * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
          _ = u := by rw [h2inv, mul_one]
      have hsum : y + x = 4 * u⁻¹ := by
        calc y + x = (2 * (4 * u⁻¹)) * (2 : ZMod p)⁻¹ := by dsimp [x, y]; ring
          _ = (4 * u⁻¹) * ((2 : ZMod p) * (2 : ZMod p)⁻¹) := by ring
          _ = 4 * u⁻¹ := by rw [h2inv, mul_one]
      refine ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hsub⟩
      have hdiff : y ^ 2 - x ^ 2 = 4 := by
        calc y ^ 2 - x ^ 2 = (y - x) * (y + x) := by ring
          _ = u * (4 * u⁻¹) := by rw [hsub, hsum]
          _ = 4 * (u * u⁻¹) := by ring
          _ = 4 := by rw [huinv, mul_one]
      exact eq_add_of_sub_eq' hdiff
  have hTcard : T.card = p - 1 := by
    have : T = Finset.univ.erase (0 : ZMod p) := by
      ext u; simp [T]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  have hScard_int : (S.card : ℤ) = ∑ n : ZMod p, (legendreSym p ((n.val : ℤ) ^ 2 + 4) + 1) := by
    have hfib : S.card =
        ∑ n : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = n ^ 2 + 4)).card := by
      simp only [S]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_
      · intro q hq; simpa using hq
      · intro q₁ _ q₂ _ h
        exact Prod.ext (congrArg Sigma.fst h) (by simpa using congrArg Sigma.snd h)
      · intro s hs
        refine ⟨(s.1, s.2), ?_, rfl⟩
        simpa using hs
    rw [hfib, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hcast : ((n.val : ℤ) ^ 2 + 4 : ZMod p) = n ^ 2 + 4 := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    have hset : Finset.univ.filter (fun y : ZMod p => y ^ 2 = n ^ 2 + 4) =
        {y : ZMod p | y ^ 2 = ((n.val : ℤ) ^ 2 + 4 : ℤ)}.toFinset := by
      ext y; simp
    rw [hset]
    exact legendreSym.card_sqrts p hodd ((n.val : ℤ) ^ 2 + 4)
  have hsum_eq : ∑ n : ZMod p, (legendreSym p ((n.val : ℤ) ^ 2 + 4) + 1) = (p : ℤ) - 1 := by
    rw [← hScard_int, hST, hTcard]
    have hp1 : 1 ≤ p := hp.one_le
    omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    mul_one] at hsum_eq
  linarith

/-- Horn I elementary cardinality bound (Wave 4): if every `q ∈ Q` is prime and divides `N ≥ 1`,
then `2 ^ Q.card ≤ N` (hence `|Q| ≤ log₂ N`). -/
theorem horn_one_two_pow_card_le {N : ℕ} (hN : 1 ≤ N) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ∣ N) : 2 ^ Q.card ≤ N := by
  have hcop : ∀ q ∈ Q, ∀ r ∈ Q, q ≠ r → Nat.Coprime q r := fun q hq r hr hqr =>
    (Nat.coprime_primes (hQ q hq).1 (hQ r hr).1).mpr hqr
  have hdvd_prod : Q.prod id ∣ N := by
    rw [← lcm_eq_prod_of_pairwise_coprime Q hcop]
    exact Finset.lcm_dvd fun q hq => (hQ q hq).2
  have hle_N : Q.prod id ≤ N := Nat.le_of_dvd (by omega) hdvd_prod
  have h2le : 2 ^ Q.card ≤ Q.prod id := by
    calc 2 ^ Q.card = Q.prod (fun _ => 2) := by simp
      _ ≤ Q.prod id := by
          gcongr with q hq
          exact (hQ q hq).1.two_le
  exact h2le.trans hle_N

/-- Ramified prime classification (Wave 5, Horn I-bis): every prime `q` dividing `N^2 + 4`
with `¬ q ∣ N` satisfies `q % 4 = 1` and `5 ≤ q` (so neither `2` nor `3` can lie in `Q_ram`). -/
theorem Q_ram_prime_ge_five {q N : ℕ} (hq : q.Prime)
    (hdiv : q ∣ N ^ 2 + 4) (hndiv : ¬ q ∣ N) : q % 4 = 1 ∧ 5 ≤ q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by
    rintro rfl
    have h2N2 : 2 ∣ N ^ 2 := (Nat.dvd_add_left (by norm_num : 2 ∣ 4)).mp hdiv
    exact hndiv (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2N2)
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge : 2 ≤ q := hq.two_le
    exact hq2 (by omega)
  have hN2 : (N : ZMod q) ^ 2 = -4 := by
    have hd : ((N ^ 2 + 4 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdiv
    push_cast at hd
    linear_combination hd
  have hsq : IsSquare (-1 : ZMod q) := by
    refine ⟨(N : ZMod q) * (2 : ZMod q)⁻¹, ?_⟩
    have h2inv : (2 : ZMod q) * (2 : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ h2ne
    have hsq2 : ((2 : ZMod q)⁻¹) ^ 2 * 4 = 1 := by
      calc ((2 : ZMod q)⁻¹) ^ 2 * 4 = ((2 : ZMod q) * (2 : ZMod q)⁻¹) ^ 2 := by ring
        _ = 1 := by rw [h2inv]; norm_num
    calc (-1 : ZMod q) = (-4 : ZMod q) * ((2 : ZMod q)⁻¹) ^ 2 := by
          rw [show (-4 : ZMod q) * ((2 : ZMod q)⁻¹) ^ 2 = -(((2 : ZMod q)⁻¹) ^ 2 * 4) by ring,
            hsq2]
      _ = (N : ZMod q) ^ 2 * ((2 : ZMod q)⁻¹) ^ 2 := by rw [hN2]
      _ = ((N : ZMod q) * (2 : ZMod q)⁻¹) * ((N : ZMod q) * (2 : ZMod q)⁻¹) := by ring
  have hne3 : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp (by
    obtain ⟨x, hx⟩ := hsq
    exact ⟨x, hx.trans (by ring)⟩)
  have hodd : q % 2 = 1 := by
    have := hq.eq_two_or_odd.resolve_left hq2
    omega
  have hmod4 : q % 4 = 1 := by omega
  have hge5 : 5 ≤ q := by
    have := hq.two_le
    omega
  exact ⟨hmod4, hge5⟩

/-- Horn I-bis cardinality bound (Wave 5): every prime in `Q_ram` dividing `N^2 + 4`
without dividing `N` is at least `5`, so `5 ^ Q_ram.card ≤ N^2 + 4`. -/
theorem horn_one_bis_bound {N : ℕ} (Q_ram : Finset ℕ)
    (hQ : ∀ q ∈ Q_ram, q.Prime ∧ q ∣ N ^ 2 + 4 ∧ ¬ q ∣ N) :
    5 ^ Q_ram.card ≤ N ^ 2 + 4 := by
  have hcop : ∀ q ∈ Q_ram, ∀ r ∈ Q_ram, q ≠ r → Nat.Coprime q r := fun q hq r hr hqr =>
    (Nat.coprime_primes (hQ q hq).1 (hQ r hr).1).mpr hqr
  have hdvd_prod : Q_ram.prod id ∣ N ^ 2 + 4 := by
    rw [← lcm_eq_prod_of_pairwise_coprime Q_ram hcop]
    exact Finset.lcm_dvd fun q hq => (hQ q hq).2.1
  have hle_N : Q_ram.prod id ≤ N ^ 2 + 4 := Nat.le_of_dvd (by positivity) hdvd_prod
  have h5le : 5 ^ Q_ram.card ≤ Q_ram.prod id := by
    calc 5 ^ Q_ram.card = Q_ram.prod (fun _ => 5) := by simp
      _ ≤ Q_ram.prod id := by
          gcongr with q hq
          exact (Q_ram_prime_ge_five (hQ q hq).1 (hQ q hq).2.1 (hQ q hq).2.2).2
  exact h5le.trans hle_N

/-- Combined Horn I + Horn I-bis bound (Wave 5):
`2 ^ |Q_in| * 5 ^ |Q_ram| ≤ N * (N^2 + 4)`, so `|Q_in| + |Q_ram| ≤ (1 + 2/log₂ 5) log₂ N + o(1)`. -/
theorem horn_one_bis_combined_bound {N : ℕ} (hN : 1 ≤ N) (Q_in Q_ram : Finset ℕ)
    (hin : ∀ q ∈ Q_in, q.Prime ∧ q ∣ N)
    (hram : ∀ q ∈ Q_ram, q.Prime ∧ q ∣ N ^ 2 + 4 ∧ ¬ q ∣ N) :
    2 ^ Q_in.card * 5 ^ Q_ram.card ≤ N * (N ^ 2 + 4) :=
  Nat.mul_le_mul (horn_one_two_pow_card_le hN Q_in hin) (horn_one_bis_bound Q_ram hram)

/-- At most 2 square roots mod any prime `p` (Wave 5): the quadratic residue class count
in `g₂(M; A)` is bounded by `2` per prime. -/
theorem S_two_class_density_le (p : ℕ) [Fact p.Prime] (A : ℤ) :
    (Finset.univ.filter (fun x : ZMod p => x ^ 2 = (A : ZMod p))).card ≤ 2 := by
  classical
  set S : Finset (ZMod p) := Finset.univ.filter (fun x => x ^ 2 = (A : ZMod p))
  by_cases hne : S.Nonempty
  · obtain ⟨r, hr⟩ := hne
    have hsub : S ⊆ ({r, -r} : Finset (ZMod p)) := by
      intro y hy
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr hy
      have hfac : (y - r) * (y + r) = 0 := by
        calc (y - r) * (y + r) = y ^ 2 - r ^ 2 := by ring
          _ = 0 := by rw [hy, hr, sub_self]
      rcases mul_eq_zero.mp hfac with h | h
      · simp [sub_eq_zero.mp h]
      · have : y = -r := by linear_combination h
        simp [this]
    calc S.card ≤ ({r, -r} : Finset (ZMod p)).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

/-- Exact odd-`N` shift identity into `g₂` (Wave 5 Agent 2 audit):
for `N = 2*m + 1`, odd prime `q`, `2 * c = 1` in `ZMod q`, and `4 * A = N^2 + 4` in `ZMod q`,
`q ∣ P N k` iff `((m - k : ZMod q) + c)^2 = A`. -/
theorem odd_n_g2_shift_iff {q m k : ℕ} [Fact q.Prime] (hodd : q ≠ 2) (hk : k ≤ m)
    {c A : ZMod q} (hc : 2 * c = 1) (hA : 4 * A = ((2 * m + 1 : ℕ) : ZMod q) ^ 2 + 4) :
    q ∣ P (2 * m + 1) k ↔ (((m - k : ℕ) : ZMod q) + c) ^ 2 = A := by
  have hp : q.Prime := Fact.out
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro hz
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp hz
    have hle : q ≤ 2 := Nat.le_of_dvd (by decide) hd
    have hge : 2 ≤ q := hp.two_le
    exact hodd (by omega)
  have h4ne : (4 : ZMod q) ≠ 0 := by
    rw [show (4 : ZMod q) = 2 * 2 by norm_num]
    exact mul_ne_zero h2ne h2ne
  rw [dvd_P_iff_zmod_sq hp hodd (show k ≤ 2 * m + 1 by omega)]
  have hlin : (2 : ZMod q) * (((m - k : ℕ) : ZMod q) + c) =
      ((2 * m + 1 : ℕ) : ZMod q) - 2 * (k : ZMod q) := by
    push_cast [hk]
    linear_combination hc
  constructor
  · intro h
    apply mul_left_cancel₀ h4ne
    calc (4 : ZMod q) * (((m - k : ℕ) : ZMod q) + c) ^ 2
        = ((2 : ZMod q) * (((m - k : ℕ) : ZMod q) + c)) ^ 2 := by ring
      _ = (((2 * m + 1 : ℕ) : ZMod q) - 2 * (k : ZMod q)) ^ 2 := by rw [hlin]
      _ = ((2 * m + 1 : ℕ) : ZMod q) ^ 2 + 4 := by simpa [pow_two] using h
      _ = 4 * A := hA.symm
  · intro h
    calc (((2 * m + 1 : ℕ) : ZMod q) - 2 * (k : ZMod q)) ^ 2
        = ((2 : ZMod q) * (((m - k : ℕ) : ZMod q) + c)) ^ 2 := by rw [hlin]
      _ = 4 * (((m - k : ℕ) : ZMod q) + c) ^ 2 := by ring
      _ = 4 * A := by rw [h]
      _ = ((2 * m + 1 : ℕ) : ZMod q) ^ 2 + 4 := hA

/-- Quadratic-field splitting theorem (Wave 7–8):
every odd prime `q ∤ n^2 + 4` dividing `P n k` (for `k ≤ n`) splits in `ℚ(√(n^2 + 4))`,
i.e. `legendreSym q (n^2 + 4) = 1`. -/
theorem legendre_split_of_dvd_P {q n k : ℕ} [Fact q.Prime] (hodd : q ≠ 2) (hk : k ≤ n)
    (hnsq : ((n ^ 2 + 4 : ℕ) : ZMod q) ≠ 0) (hd : q ∣ P n k) :
    legendreSym q ((n ^ 2 + 4 : ℕ) : ℤ) = 1 := by
  have hq : q.Prime := Fact.out
  have hsq := (dvd_P_iff_zmod_sq hq hodd hk).mp hd
  rw [legendreSym.eq_one_iff' q hnsq]
  refine ⟨(n : ZMod q) - 2 * (k : ZMod q), ?_⟩
  push_cast
  simpa [pow_two] using hsq.symm

/-- Sufficient compositeness certificate characterization (Wave 8):
if every `P n k` (`1 ≤ k ≤ n / 2`) has a proper prime divisor `p < P n k`, then `a n = 0`. -/
theorem a_zero_of_all_prime_dvd_lt {n : ℕ}
    (h : ∀ k ∈ Finset.Icc 1 (n / 2), ∃ p : ℕ, p.Prime ∧ p ∣ P n k ∧ p < P n k) :
    a n = 0 := by
  rw [a_eq_zero_iff]
  intro k hk hp
  obtain ⟨p, hpp, hpdvd, hplt⟩ := h k hk
  exact not_prime_of_dvd_of_lt hpp.one_lt hplt hpdvd hp

/-- Exact rational upper bound for Brun's combinatorial sieve exponent `s₀`
at `(b, δ) = (2, 1/4)` (Wave 10): using `41/32 = 1 + 1/4 + (1/4)²/2 ≤ exp(1/4)`,
we have `(2 * 2 - 1) + 2 / (e_val - 1) ≤ 91 / 9 < 11` in pure `ℚ` arithmetic. -/
theorem brun_s0_bound_rational {e_val : ℚ} (he : (41 : ℚ) / 32 ≤ e_val) :
    (2 * 2 - 1 : ℚ) + 2 / (e_val - 1) < 11 := by
  have he' : (9 : ℚ) / 32 ≤ e_val - 1 := by linarith
  have hle : 2 / (e_val - 1) ≤ 2 / ((9 : ℚ) / 32) := by
    gcongr
  have hcalc : (3 : ℚ) + 2 / ((9 : ℚ) / 32) = (91 : ℚ) / 9 := by
    norm_num
  calc (2 * 2 - 1 : ℚ) + 2 / (e_val - 1)
      = 3 + 2 / (e_val - 1) := by norm_num
    _ ≤ 3 + 2 / ((9 : ℚ) / 32) := by linarith
    _ = (91 : ℚ) / 9 := hcalc
    _ < 11 := by norm_num

/-- Exact squarefree divisor count backing Flag 2 of Theorem J2-Brun (Wave 10):
for squarefree `d`, `τ(d) = 2 ^ ω(d)` identically (so `∑_{d ≤ D} 2^{ω(d)} = ∑_{d ≤ D} τ(d)`). -/
theorem tau_eq_two_pow_card_primeFactors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    (Nat.divisors d).card = 2 ^ d.primeFactors.card := by
  rw [Nat.card_divisors]
  · have hfac : ∀ p ∈ d.primeFactors, d.factorization p = 1 := by
      intro p hp
      exact Nat.factorization_eq_one_of_squarefree hd (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hp).2.1
    rw [Finset.prod_congr rfl fun p hp => by rw [hfac p hp]]
    simp
  · exact hd.ne_zero

/-- Disjointness and exhaustiveness of the Horn I / Horn I-bis / `Q_out` partition (Wave 10). -/
theorem Q_disjoint_partition (N : ℕ) (Q : Finset ℕ) :
    let Q_in := Q.filter (· ∣ N)
    let Q_ram := Q.filter (fun q => q ∣ N ^ 2 + 4 ∧ ¬ q ∣ N)
    let Q_out := Q.filter (fun q => ¬ q ∣ N ∧ ¬ q ∣ N ^ 2 + 4)
    Disjoint Q_in Q_ram ∧ Disjoint Q_in Q_out ∧
      Disjoint Q_ram Q_out ∧ Q_in ∪ (Q_ram ∪ Q_out) = Q := by
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter] at hq hq'
    exact hq'.2.2 hq.2
  · rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter] at hq hq'
    exact hq'.2.1 hq.2
  · rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [Finset.mem_filter] at hq hq'
    exact hq'.2.2 hq.2.1
  · ext q
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (h | h | h) <;> exact h.1
    · intro hq
      by_cases h1 : q ∣ N
      · exact Or.inl ⟨hq, h1⟩
      · by_cases h2 : q ∣ N ^ 2 + 4
        · exact Or.inr (Or.inl ⟨hq, h2, h1⟩)
        · exact Or.inr (Or.inr ⟨hq, h1, h2⟩)

/-- Upper bound `4 * P (2 * 3 ^ b) k ≤ 4 * 9 ^ b + 4` for `k ≤ 3 ^ b` (Wave 10). -/
theorem P_two_mul_three_pow_four_mul_le {b k : ℕ} (hk3 : k ≤ 3 ^ b) :
    4 * P (2 * 3 ^ b) k ≤ 4 * 9 ^ b + 4 := by
  have h := four_mul_P_le (n := 2 * 3 ^ b) (k := k) (by omega)
  have hsq : (2 * 3 ^ b) ^ 2 = 4 * 9 ^ b := by
    calc (2 * 3 ^ b) ^ 2 = 4 * (3 ^ b) ^ 2 := by ring
      _ = 4 * (3 ^ 2) ^ b := by rw [← pow_mul, mul_comm b 2, pow_mul]
      _ = 4 * 9 ^ b := by norm_num
  omega

/-- Exact alternating binomial identity backing the zero-black-box Brun combinatorial sieve
(Wave 10–11): for `1 ≤ K ≤ m`,
`∑_{j=K}^{m} (-1)^{j - K} * C(m, j) = C(m - 1, K - 1)`. -/
theorem brun_binom_alternating_sum {m K : ℕ} (hK : 1 ≤ K) (hm : K ≤ m) :
    ∑ j ∈ Finset.Icc K m, (-1 : ℤ) ^ (j - K) * (Nat.choose m j : ℤ) =
      (Nat.choose (m - 1) (K - 1) : ℤ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hK
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  -- Now K = r + 1 and m = r + 1 + t.
  have hcast : ∀ n' : ℕ, ∑ j ∈ Finset.Icc (r + 1) (n' + 1),
      (-1 : ℤ) ^ (j - (r + 1)) * (Nat.choose (n' + 1) j : ℤ) =
      ∑ j ∈ Finset.Icc (r + 1) (n' + 1),
        (if j = 0 then (0 : ℤ) else (-1 : ℤ) ^ (j - (r + 1)) * (Nat.choose n' (j - 1) : ℤ)) +
      ∑ j ∈ Finset.Icc (r + 1) (n' + 1),
        (-1 : ℤ) ^ (j - (r + 1)) * (Nat.choose n' j : ℤ) := by
    intro n'
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : r + 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [ite_eq_right (by omega : j ≠ 0)]
    cases j with
    | zero => omega
    | succ j' =>
      simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
      push_cast
      ring
  have htele : ∀ n : ℕ, r + 1 ≤ n →
      ∑ j ∈ Finset.Icc (r + 1) n, (-1 : ℤ) ^ (j - (r + 1)) * (Nat.choose n j : ℤ) =
        (Nat.choose (n - 1) r : ℤ) := by
    intro n hn
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [Nat.add_sub_cancel, hcast n']
    have h1 : ∑ j ∈ Finset.Icc (r + 1) (n' + 1),
        (if j = 0 then (0 : ℤ) else (-1 : ℤ) ^ (j - (r + 1)) * (Nat.choose n' (j - 1) : ℤ)) =
        ∑ i ∈ Finset.Icc r n', (-1 : ℤ) ^ (i - r) * (Nat.choose n' i : ℤ) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Icc] at hj₁ hj₂
        omega
      · intro i hi
        rw [Finset.mem_Icc] at hi
        exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj
        have hj1 : r + 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [ite_eq_right (by omega : j ≠ 0)]
        have : j - (r + 1) = j - 1 - r := by omega
        rw [this]
    rw [h1]
    have hpop : ∑ i ∈ Finset.Icc r n', (-1 : ℤ) ^ (i - r) * (Nat.choose n' i : ℤ) =
        (Nat.choose n' r : ℤ) +
          ∑ i ∈ Finset.Icc (r + 1) n', (-1 : ℤ) ^ (i - r) * (Nat.choose n' i : ℤ) := by
      have hpart : Finset.Icc r n' = insert r (Finset.Icc (r + 1) n') := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : r ∉ Finset.Icc (r + 1) n' := by simp
      rw [hpart, Finset.sum_insert hnot]
      simp
    have hneg : ∑ i ∈ Finset.Icc (r + 1) n', (-1 : ℤ) ^ (i - r) * (Nat.choose n' i : ℤ) =
        - ∑ i ∈ Finset.Icc (r + 1) n', (-1 : ℤ) ^ (i - (r + 1)) * (Nat.choose n' i : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi1 : r + 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have : i - r = (i - (r + 1)) + 1 := by omega
      rw [this, pow_succ]
      ring
    have hdrop : ∑ j ∈ Finset.Icc (r + 1) (n' + 1),
        (-1 : ℤ) ^ (j - (r + 1)) * (Nat.choose n' j : ℤ) =
        ∑ j ∈ Finset.Icc (r + 1) n', (-1 : ℤ) ^ (j - (r + 1)) * (Nat.choose n' j : ℤ) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.le_succ n')) fun j hj hnot => ?_
      rw [Finset.mem_Icc] at hj hnot
      have hjeq : j = n' + 1 := by omega
      rw [hjeq, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n')]
      simp
    rw [hpop, hneg, hdrop]
    ring
  simpa [Nat.add_sub_cancel] using htele (r + 1 + t) (by omega)

/-- Upper bound companion to `brun_binom_alternating_sum` (Wave 11):
for `1 ≤ K ≤ m`, `C(m - 1, K - 1) ≤ C(m, K)`. -/
theorem brun_binom_alternating_le {m K : ℕ} (hK : 1 ≤ K) (hm : K ≤ m) :
    (Nat.choose (m - 1) (K - 1) : ℤ) ≤ (Nat.choose m K : ℤ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hK
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m by omega)
  simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
  omega

/-- Single-block Brun lower-bound Möbius nonnegativity (Wave 11):
for any finite set `P` and `K ≥ 1`,
`0 ≤ ∑_{T ⊆ P, |T| ≥ K} (-1)^{|T| - K}`. -/
theorem brun_single_block_mobius_nonneg {α : Type*}
    (P : Finset α) {K : ℕ} (hK : 1 ≤ K) :
    0 ≤ ∑ T ∈ P.powerset.filter (fun T => K ≤ T.card), (-1 : ℤ) ^ (T.card - K) := by
  classical
  by_cases hle : K ≤ P.card
  · have hgroup : ∑ T ∈ P.powerset.filter (fun T => K ≤ T.card), (-1 : ℤ) ^ (T.card - K) =
        ∑ j ∈ Finset.Icc K P.card, (-1 : ℤ) ^ (j - K) * (Nat.choose P.card j : ℤ) := by
      have hbi : P.powerset.filter (fun T => K ≤ T.card) =
          (Finset.Icc K P.card).biUnion fun j => P.powersetCard j := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_Icc, Finset.mem_powersetCard]
        constructor
        · rintro ⟨hsub, hcard⟩
          exact ⟨T.card, ⟨hcard, Finset.card_le_card hsub⟩, hsub, rfl⟩
        · rintro ⟨j, ⟨hKj, _⟩, hsub, rfl⟩
          exact ⟨hsub, hKj⟩
      have hdisj : Set.PairwiseDisjoint (Finset.Icc K P.card : Set ℕ)
          fun j => P.powersetCard j := by
        intro j₁ _ j₂ _ hne
        change Disjoint (P.powersetCard j₁) (P.powersetCard j₂)
        rw [Finset.disjoint_left]
        intro T h1 h2
        exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)
      rw [hbi, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcongr : ∑ T ∈ P.powersetCard j, (-1 : ℤ) ^ (T.card - K) =
          ∑ _T ∈ P.powersetCard j, (-1 : ℤ) ^ (j - K) :=
        Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.mp hT).2]
      rw [hcongr, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
    rw [hgroup, brun_binom_alternating_sum hK hle]
    positivity
  · have hemp : P.powerset.filter (fun T => K ≤ T.card) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro T hT
      have := Finset.card_le_card (Finset.mem_powerset.mp hT)
      omega
    simp [hemp]

/-- Exact rational upper bound for Brun's combinatorial sieve exponent `s₀`
at `(b, δ) = (3, 1/4)` (Wave 11): `5 + 2 / (e_val - 1) ≤ 109 / 9 < 13`. -/
theorem brun_s0_bound_rational_b3 {e_val : ℚ} (he : (41 : ℚ) / 32 ≤ e_val) :
    (2 * 3 - 1 : ℚ) + 2 / (e_val - 1) < 13 := by
  have he' : (9 : ℚ) / 32 ≤ e_val - 1 := by linarith
  have hle : 2 / (e_val - 1) ≤ 2 / ((9 : ℚ) / 32) := by
    gcongr
  have hcalc : (5 : ℚ) + 2 / ((9 : ℚ) / 32) = (109 : ℚ) / 9 := by
    norm_num
  calc (2 * 3 - 1 : ℚ) + 2 / (e_val - 1)
      = 5 + 2 / (e_val - 1) := by norm_num
    _ ≤ 5 + 2 / ((9 : ℚ) / 32) := by linarith
    _ = (109 : ℚ) / 9 := hcalc
    _ < 13 := by norm_num

/-- Exact block-decomposition remainder bound backing Flag 2 of Theorem J2-Brun (Wave 11):
for `L = (L / d) * d + (L % d)` with `0 < d`, `0 ≤ ρ`, `0 ≤ c ≤ ρ`,
`|((L / d) * ρ + c) - ρ * L / d| ≤ ρ`. -/
theorem interval_block_rem_abs_le {L d rho c : ℤ}
    (hd : 0 < d) (hrho : 0 ≤ rho) (hc0 : 0 ≤ c) (hc : c ≤ rho) :
    |(((L / d) * rho + c : ℤ) : ℚ) - (rho : ℚ) * (L : ℚ) / (d : ℚ)| ≤ (rho : ℚ) := by
  have hd_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd
  have hrho_q : (0 : ℚ) ≤ (rho : ℚ) := by exact_mod_cast hrho
  have hc0_q : (0 : ℚ) ≤ (c : ℚ) := by exact_mod_cast hc0
  have hc_q : (c : ℚ) ≤ (rho : ℚ) := by exact_mod_cast hc
  have hdiv : L = d * (L / d) + L % d := (Int.mul_ediv_add_emod L d).symm
  have hrem0 : 0 ≤ L % d := Int.emod_nonneg L (ne_of_gt hd)
  have hremlt : L % d < d := Int.emod_lt_of_pos L hd
  have hrem0_q : (0 : ℚ) ≤ ((L % d : ℤ) : ℚ) := by exact_mod_cast hrem0
  have hremlt_q : ((L % d : ℤ) : ℚ) ≤ (d : ℚ) := by exact_mod_cast hremlt.le
  have hL_q : (L : ℚ) = (d : ℚ) * ((L / d : ℤ) : ℚ) + ((L % d : ℤ) : ℚ) := by
    exact_mod_cast hdiv
  have hdiff : (((L / d) * rho + c : ℤ) : ℚ) - (rho : ℚ) * (L : ℚ) / (d : ℚ) =
      (c : ℚ) - (rho : ℚ) * (((L % d : ℤ) : ℚ) / (d : ℚ)) := by
    push_cast
    rw [hL_q]
    have hdne : (d : ℚ) ≠ 0 := ne_of_gt hd_q
    field_simp
    ring
  rw [hdiff, abs_le]
  have hf0 : (0 : ℚ) ≤ ((L % d : ℤ) : ℚ) / (d : ℚ) := div_nonneg hrem0_q hd_q.le
  have hf1 : ((L % d : ℤ) : ℚ) / (d : ℚ) ≤ 1 := (div_le_one hd_q).mpr hremlt_q
  constructor <;> nlinarith

open Classical in
private lemma sum_powerset_neg_one_pow_card_eq {α : Type*} (S : Finset α) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card = if S = ∅ then 1 else 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hne : insert a t ≠ ∅ := Finset.insert_ne_empty a t
    rw [ite_eq_right hne, Finset.powerset_insert]
    have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro T h1 h2
      rw [Finset.mem_image] at h2
      obtain ⟨U, _, rfl⟩ := h2
      exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a U))
    rw [Finset.sum_union hdisj]
    have hinj : Set.InjOn (insert a) (t.powerset : Set (Finset α)) := by
      intro U hU V hV heq
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
      have := congrArg (fun s => s.erase a) heq
      simpa [Finset.erase_insert haU, Finset.erase_insert haV] using this
    rw [Finset.sum_image hinj]
    have hneg : ∑ U ∈ t.powerset, (-1 : ℤ) ^ (insert a U).card =
        - ∑ U ∈ t.powerset, (-1 : ℤ) ^ U.card := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun U hU => ?_
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      rw [Finset.card_insert_of_notMem haU, pow_succ]
      ring
    rw [hneg]
    ring

open Classical in
/-- Full multi-block Brun combinatorial lower-bound Möbius inequality (Wave 12):
for any pairwise disjoint finite sets `P : Fin J → Finset α`, `b ≥ 1`, and
`S ⊆ ⋃ j, P j`, defining `χ⁻(T) := ∀ j, ∑_{i ≤ j} |T ∩ P i| ≤ 2b - 1 + 2j`, we have
`∑_{T ⊆ S, χ⁻(T)} (-1)^{|T|} ≤ 1_{S = ∅}`. -/
theorem brun_multi_block_mobius_le {α : Type*} {J : ℕ}
    (P : Fin J → Finset α)
    (hdisj : ∀ i j : Fin J, i ≠ j → Disjoint (P i) (P j))
    {b : ℕ} (hb : 1 ≤ b)
    (S : Finset α) (hS : S ⊆ Finset.univ.biUnion P) :
    ∑ T ∈ S.powerset.filter (fun T =>
        ∀ j : Fin J, (∑ i ∈ Finset.univ.filter (· ≤ j), (T ∩ P i).card) ≤
          2 * b - 1 + 2 * j.val),
      (-1 : ℤ) ^ T.card ≤ if S = ∅ then 1 else 0 := by
  classical
  set pref : Finset α → Fin J → ℕ :=
    fun T j => ∑ i ∈ Finset.univ.filter (· ≤ j), (T ∩ P i).card
  set thresh : Fin J → ℕ := fun j => 2 * b - 1 + 2 * j.val
  set chi : Finset α → Prop := fun T => ∀ j : Fin J, pref T j ≤ thresh j
  change ∑ T ∈ S.powerset.filter chi, (-1 : ℤ) ^ T.card ≤ if S = ∅ then 1 else 0
  by_cases hSe : S = ∅
  · subst hSe
    rw [ite_eq_left rfl, Finset.powerset_empty]
    have hmem : chi ∅ := fun j => by simp [pref, thresh]
    rw [Finset.filter_singleton, ite_eq_left hmem]
    simp
  · rw [ite_eq_right hSe]
    have htot : ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card = 0 := by
      rw [sum_powerset_neg_one_pow_card_eq, ite_eq_right hSe]
    have hsplit := Finset.sum_filter_add_sum_filter_not S.powerset chi
      (fun T => (-1 : ℤ) ^ T.card)
    rw [htot] at hsplit
    have hsuff : 0 ≤ ∑ T ∈ S.powerset.filter (fun T => ¬ chi T), (-1 : ℤ) ^ T.card := by
      let fail : Fin J → Finset (Finset α) := fun j =>
        S.powerset.filter fun T => (∀ i : Fin J, i < j → pref T i ≤ thresh i) ∧ thresh j < pref T j
      have hcov : S.powerset.filter (fun T => ¬ chi T) = Finset.univ.biUnion fail := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_univ,
          true_and, fail]
        constructor
        · rintro ⟨hTS, hnot⟩
          have hex : ∃ j : Fin J, thresh j < pref T j := by
            by_contra hall
            push Not at hall
            exact hnot hall
          let j0 := Finset.min' (Finset.univ.filter fun j : Fin J => thresh j < pref T j) (by
            obtain ⟨j, hj⟩ := hex
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
          have hj0_mem : j0 ∈ Finset.univ.filter fun j : Fin J => thresh j < pref T j :=
            Finset.min'_mem _ _
          have hj0_gt : thresh j0 < pref T j0 := (Finset.mem_filter.mp hj0_mem).2
          have hj0_min : ∀ i : Fin J, i < j0 → pref T i ≤ thresh i := by
            intro i hi
            by_contra hgt
            push Not at hgt
            have himem : i ∈ Finset.univ.filter fun j : Fin J => thresh j < pref T j :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
            exact not_lt_of_ge (Finset.min'_le _ i himem) hi
          exact ⟨j0, hTS, hj0_min, hj0_gt⟩
        · rintro ⟨j, hTS, _, hgt⟩
          exact ⟨hTS, fun hall => not_lt_of_ge (hall j) hgt⟩
      have hpwd : Set.PairwiseDisjoint (Finset.univ : Finset (Fin J)) fail := by
        intro j₁ _ j₂ _ hne
        change Disjoint (fail j₁) (fail j₂)
        rw [Finset.disjoint_left]
        intro T h1 h2
        simp only [fail, Finset.mem_filter] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact not_lt_of_ge (h2.2.1 j₁ hlt) h1.2.2
        · exact not_lt_of_ge (h1.2.1 j₂ hlt) h2.2.2
      rw [hcov, Finset.sum_biUnion hpwd]
      refine Finset.sum_nonneg fun j _ => ?_
      -- Partition S into S_lt, S_eq, S_gt relative to j.
      let S_lt := S ∩ (Finset.univ.filter (· < j)).biUnion P
      let S_eq := S ∩ P j
      let S_gt := S ∩ (Finset.univ.filter (j < ·)).biUnion P
      have hcard_inter_lt : ∀ (A : Finset α) (i : Fin J), A ⊆ S_lt →
          j ≤ i → (A ∩ P i).card = 0 := by
        intro A i hA hji
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have h1 : x ∈ S_lt := hA (Finset.mem_inter.mp hx).1
        have h2 : x ∈ P i := (Finset.mem_inter.mp hx).2
        simp only [S_lt, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at h1
        obtain ⟨_, k, hkj, hxk⟩ := h1
        exact Finset.disjoint_left.mp (hdisj k i (ne_of_lt (lt_of_lt_of_le hkj hji))) hxk h2
      have hcard_inter_eq : ∀ (B : Finset α) (i : Fin J), B ⊆ S_eq →
          i ≠ j → (B ∩ P i).card = 0 := by
        intro B i hB hne
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have h1 : x ∈ P j := (Finset.mem_inter.mp (hB (Finset.mem_inter.mp hx).1)).2
        have h2 : x ∈ P i := (Finset.mem_inter.mp hx).2
        exact Finset.disjoint_left.mp (hdisj j i hne.symm) h1 h2
      have hcard_inter_gt : ∀ (C : Finset α) (i : Fin J), C ⊆ S_gt →
          i ≤ j → (C ∩ P i).card = 0 := by
        intro C i hC hij
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have h1 : x ∈ S_gt := hC (Finset.mem_inter.mp hx).1
        have h2 : x ∈ P i := (Finset.mem_inter.mp hx).2
        simp only [S_gt, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at h1
        obtain ⟨_, k, hjk, hxk⟩ := h1
        exact Finset.disjoint_left.mp (hdisj k i (ne_of_gt (lt_of_le_of_lt hij hjk))) hxk h2
      have hd_le : Disjoint S_lt S_eq := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [S_lt, S_eq, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at h1 h2
        obtain ⟨_, k, hkj, hxk⟩ := h1
        exact Finset.disjoint_left.mp (hdisj k j (ne_of_lt hkj)) hxk h2.2
      have hd_lg : Disjoint S_lt S_gt := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [S_lt, S_gt, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at h1 h2
        obtain ⟨_, k, hkj, hxk⟩ := h1
        obtain ⟨_, l, hjl, hxl⟩ := h2
        exact Finset.disjoint_left.mp (hdisj k l (ne_of_lt (lt_trans hkj hjl))) hxk hxl
      have hd_eg : Disjoint S_eq S_gt := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        simp only [S_eq, S_gt, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at h1 h2
        obtain ⟨_, l, hjl, hxl⟩ := h2
        exact Finset.disjoint_left.mp (hdisj j l (ne_of_lt hjl)) h1.2 hxl
      have hSpart : S = S_lt ∪ (S_eq ∪ S_gt) := by
        ext x
        simp only [S_lt, S_eq, S_gt, Finset.mem_union, Finset.mem_inter, Finset.mem_biUnion,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hx
          obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp (hS hx)
          rcases lt_trichotomy i j with h | rfl | h
          · exact Or.inl ⟨hx, i, h, hxi⟩
          · exact Or.inr (Or.inl ⟨hx, hxi⟩)
          · exact Or.inr (Or.inr ⟨hx, i, h, hxi⟩)
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hpref_lt_eq_card : ∀ A : Finset α, A ⊆ S_lt →
          ∑ i ∈ Finset.univ.filter (· < j), (A ∩ P i).card = A.card := by
        intro A hA
        have hdisj_fam : Set.PairwiseDisjoint (Finset.univ.filter (· < j) : Set (Fin J))
            (fun i => A ∩ P i) := by
          intro i₁ _ i₂ _ hne
          change Disjoint (A ∩ P i₁) (A ∩ P i₂)
          exact (hdisj i₁ i₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
        rw [← Finset.card_biUnion hdisj_fam]
        congr 1
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_inter]
        constructor
        · rintro ⟨_, _, hx, _⟩; exact hx
        · intro hx
          have hxl := hA hx
          simp only [S_lt, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and] at hxl
          obtain ⟨_, i, hij, hxi⟩ := hxl
          exact ⟨i, hij, hx, hxi⟩
      have hpref_union_lt : ∀ (A B C : Finset α) (i : Fin J),
          A ⊆ S_lt → B ⊆ S_eq → C ⊆ S_gt → i < j →
          pref (A ∪ (B ∪ C)) i = pref A i := by
        intro A B C i hA hB hC hij
        refine Finset.sum_congr rfl fun k hk => ?_
        have hki : k ≤ i := (Finset.mem_filter.mp hk).2
        have hkj : k < j := lt_of_le_of_lt hki hij
        have hBe : B ∩ P k = ∅ :=
          Finset.card_eq_zero.mp (hcard_inter_eq B k hB (ne_of_lt hkj))
        have hCe : C ∩ P k = ∅ :=
          Finset.card_eq_zero.mp (hcard_inter_gt C k hC hkj.le)
        rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, hBe, hCe]
        simp
      have hpref_union_j : ∀ (A B C : Finset α),
          A ⊆ S_lt → B ⊆ S_eq → C ⊆ S_gt →
          pref (A ∪ (B ∪ C)) j = A.card + B.card := by
        intro A B C hA hB hC
        have hsplit_j : Finset.univ.filter (· ≤ j) =
            insert j (Finset.univ.filter (· < j)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact le_iff_eq_or_lt
        have hnotj : j ∉ Finset.univ.filter (· < j) := by simp
        simp only [pref]
        rw [hsplit_j, Finset.sum_insert hnotj]
        have hterm_j : ((A ∪ (B ∪ C)) ∩ P j).card = B.card := by
          have hAe : A ∩ P j = ∅ :=
            Finset.card_eq_zero.mp (hcard_inter_lt A j hA le_rfl)
          have hCe : C ∩ P j = ∅ :=
            Finset.card_eq_zero.mp (hcard_inter_gt C j hC le_rfl)
          have hBeq : B ∩ P j = B :=
            Finset.inter_eq_left.mpr (hB.trans Finset.inter_subset_right)
          rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, hAe, hCe, hBeq]
          simp
        have hterm_lt : ∑ i ∈ Finset.univ.filter (· < j), ((A ∪ (B ∪ C)) ∩ P i).card = A.card := by
          rw [← hpref_lt_eq_card A hA]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hij : i < j := (Finset.mem_filter.mp hi).2
          have hBe : B ∩ P i = ∅ :=
            Finset.card_eq_zero.mp (hcard_inter_eq B i hB (ne_of_lt hij))
          have hCe : C ∩ P i = ∅ :=
            Finset.card_eq_zero.mp (hcard_inter_gt C i hC hij.le)
          rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, hBe, hCe]
          simp
        rw [hterm_j, hterm_lt, add_comm]
      let goodLt := S_lt.powerset.filter fun A => ∀ i : Fin J, i < j → pref A i ≤ thresh i
      let K_of : Finset α → ℕ := fun A => thresh j + 1 - A.card
      let triples := goodLt.sigma fun A =>
        (S_eq.powerset.filter fun B => K_of A ≤ B.card) ×ˢ S_gt.powerset
      have hbij : ∑ T ∈ fail j, (-1 : ℤ) ^ T.card =
          ∑ x ∈ triples, (-1 : ℤ) ^ (x.1.card + x.2.1.card + x.2.2.card) := by
        symm
        refine Finset.sum_bij (fun x _ => x.1 ∪ (x.2.1 ∪ x.2.2)) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [triples, Finset.mem_sigma, Finset.mem_product, goodLt,
            Finset.mem_filter, Finset.mem_powerset] at hx
          obtain ⟨⟨hA, hgood⟩, ⟨hB, hK⟩, hC⟩ := hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
          · rw [hSpart]
            exact Finset.union_subset_union hA (Finset.union_subset_union hB hC)
          · intro i hij
            rw [hpref_union_lt x.1 x.2.1 x.2.2 i hA hB hC hij]
            exact hgood i hij
          · rw [hpref_union_j x.1 x.2.1 x.2.2 hA hB hC]
            dsimp [K_of] at hK
            omega
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [triples, Finset.mem_sigma, Finset.mem_product, goodLt,
            Finset.mem_filter, Finset.mem_powerset] at hx₁ hx₂
          have hA_eq : x₁.1 = x₂.1 := by
            have := congrArg (· ∩ S_lt) heq
            have h1 : (x₁.1 ∪ (x₁.2.1 ∪ x₁.2.2)) ∩ S_lt = x₁.1 := by
              rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
                Finset.inter_eq_left.mpr hx₁.1.1,
                Finset.disjoint_iff_inter_eq_empty.mp (hd_le.symm.mono_left hx₁.2.1.1),
                Finset.disjoint_iff_inter_eq_empty.mp (hd_lg.symm.mono_left hx₁.2.2)]
              simp
            have h2 : (x₂.1 ∪ (x₂.2.1 ∪ x₂.2.2)) ∩ S_lt = x₂.1 := by
              rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
                Finset.inter_eq_left.mpr hx₂.1.1,
                Finset.disjoint_iff_inter_eq_empty.mp (hd_le.symm.mono_left hx₂.2.1.1),
                Finset.disjoint_iff_inter_eq_empty.mp (hd_lg.symm.mono_left hx₂.2.2)]
              simp
            simpa [h1, h2] using this
          have hB_eq : x₁.2.1 = x₂.2.1 := by
            have := congrArg (· ∩ S_eq) heq
            have h1 : (x₁.1 ∪ (x₁.2.1 ∪ x₁.2.2)) ∩ S_eq = x₁.2.1 := by
              rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
                Finset.disjoint_iff_inter_eq_empty.mp (hd_le.mono_left hx₁.1.1),
                Finset.inter_eq_left.mpr hx₁.2.1.1,
                Finset.disjoint_iff_inter_eq_empty.mp (hd_eg.symm.mono_left hx₁.2.2)]
              simp
            have h2 : (x₂.1 ∪ (x₂.2.1 ∪ x₂.2.2)) ∩ S_eq = x₂.2.1 := by
              rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
                Finset.disjoint_iff_inter_eq_empty.mp (hd_le.mono_left hx₂.1.1),
                Finset.inter_eq_left.mpr hx₂.2.1.1,
                Finset.disjoint_iff_inter_eq_empty.mp (hd_eg.symm.mono_left hx₂.2.2)]
              simp
            simpa [h1, h2] using this
          have hC_eq : x₁.2.2 = x₂.2.2 := by
            have := congrArg (· ∩ S_gt) heq
            have h1 : (x₁.1 ∪ (x₁.2.1 ∪ x₁.2.2)) ∩ S_gt = x₁.2.2 := by
              rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
                Finset.disjoint_iff_inter_eq_empty.mp (hd_lg.mono_left hx₁.1.1),
                Finset.disjoint_iff_inter_eq_empty.mp (hd_eg.mono_left hx₁.2.1.1),
                Finset.inter_eq_left.mpr hx₁.2.2]
              simp
            have h2 : (x₂.1 ∪ (x₂.2.1 ∪ x₂.2.2)) ∩ S_gt = x₂.2.2 := by
              rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
                Finset.disjoint_iff_inter_eq_empty.mp (hd_lg.mono_left hx₂.1.1),
                Finset.disjoint_iff_inter_eq_empty.mp (hd_eg.mono_left hx₂.2.1.1),
                Finset.inter_eq_left.mpr hx₂.2.2]
              simp
            simpa [h1, h2] using this
          rcases x₁ with ⟨a1, b1, c1⟩; rcases x₂ with ⟨a2, b2, c2⟩
          dsimp at hA_eq hB_eq hC_eq
          subst hA_eq; subst hB_eq; subst hC_eq; rfl
        · intro T hT
          simp only [fail, Finset.mem_filter, Finset.mem_powerset] at hT
          obtain ⟨hTS, hlt_ok, hj_gt⟩ := hT
          let A := T ∩ S_lt
          let B := T ∩ S_eq
          let C := T ∩ S_gt
          have hA : A ⊆ S_lt := Finset.inter_subset_right
          have hB : B ⊆ S_eq := Finset.inter_subset_right
          have hC : C ⊆ S_gt := Finset.inter_subset_right
          have hT_eq : A ∪ (B ∪ C) = T := by
            dsimp [A, B, C]
            rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, ← hSpart]
            exact Finset.inter_eq_left.mpr hTS
          refine ⟨⟨A, (B, C)⟩, ?_, hT_eq⟩
          simp only [triples, Finset.mem_sigma, Finset.mem_product, goodLt,
            Finset.mem_filter, Finset.mem_powerset]
          refine ⟨⟨hA, ?_⟩, ⟨hB, ?_⟩, hC⟩
          · intro i hij
            rw [← hpref_union_lt A B C i hA hB hC hij, hT_eq]
            exact hlt_ok i hij
          · rw [← hT_eq, hpref_union_j A B C hA hB hC] at hj_gt
            dsimp [K_of]
            omega
        · intro x hx
          simp only [triples, Finset.mem_sigma, Finset.mem_product, goodLt,
            Finset.mem_filter, Finset.mem_powerset] at hx
          obtain ⟨⟨hA, _⟩, ⟨hB, _⟩, hC⟩ := hx
          have h1 : Disjoint x.1 (x.2.1 ∪ x.2.2) :=
            Finset.disjoint_union_right.mpr
              ⟨hd_le.mono hA hB, hd_lg.mono hA hC⟩
          have h2 : Disjoint x.2.1 x.2.2 := hd_eg.mono hB hC
          rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h2, add_assoc]
      rw [hbij, Finset.sum_sigma]
      refine Finset.sum_nonneg fun A hA => ?_
      have hA_sub : A ⊆ S_lt := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hA_le_t : A.card ≤ thresh j - 1 := by
        by_cases hj0 : j.val = 0
        · have hSlt_e : S_lt = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx
            simp only [S_lt, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_filter,
              Finset.mem_univ, true_and] at hx
            obtain ⟨_, i, hij, _⟩ := hx
            exact not_lt_of_ge (by omega : j.val ≤ i.val) hij
          have hAe : A = ∅ := Finset.subset_empty.mp (hSlt_e ▸ hA_sub)
          rw [hAe]
          simp
        · let jm : Fin J := ⟨j.val - 1, by omega⟩
          have hjm_lt : jm < j := by change j.val - 1 < j.val; omega
          have hgood := (Finset.mem_filter.mp hA).2 jm hjm_lt
          have hcard_eq : pref A jm = A.card := by
            have hsub : Finset.univ.filter (· ≤ jm) = Finset.univ.filter (· < j) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              change i.val ≤ j.val - 1 ↔ i.val < j.val
              omega
            simp only [pref, hsub]
            exact hpref_lt_eq_card A hA_sub
          rw [hcard_eq] at hgood
          dsimp [thresh, jm] at hgood ⊢
          omega
      have hK_pos : 1 ≤ K_of A := by
        dsimp [K_of, thresh] at hA_le_t ⊢
        omega
      have hK_le : A.card ≤ thresh j + 1 := by
        dsimp [thresh] at hA_le_t ⊢
        omega
      have hfact : ∑ p ∈ (S_eq.powerset.filter fun B => K_of A ≤ B.card) ×ˢ S_gt.powerset,
            (-1 : ℤ) ^ (A.card + p.1.card + p.2.card) =
          (∑ C ∈ S_gt.powerset, (-1 : ℤ) ^ C.card) *
          (∑ B ∈ S_eq.powerset.filter fun B => K_of A ≤ B.card, (-1 : ℤ) ^ (B.card - K_of A)) := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hKB : K_of A ≤ B.card := (Finset.mem_filter.mp hB).2
        have hsign : ∀ C : Finset α,
            (-1 : ℤ) ^ (A.card + B.card + C.card) =
              (-1 : ℤ) ^ C.card * (-1 : ℤ) ^ (B.card - K_of A) := by
          intro C
          have hexp : A.card + B.card + C.card =
              (2 * (b + j.val)) + C.card + (B.card - K_of A) := by
            dsimp [K_of, thresh] at hKB hK_le ⊢
            omega
          rw [hexp, pow_add, pow_add]
          have heven : (-1 : ℤ) ^ (2 * (b + j.val)) = 1 := by
            rw [pow_mul]; norm_num
          rw [heven, one_mul]
        simp_rw [hsign, ← Finset.sum_mul]
      rw [hfact, sum_powerset_neg_one_pow_card_eq]
      refine mul_nonneg (by split_ifs <;> norm_num) ?_
      exact brun_single_block_mobius_nonneg S_eq hK_pos
    linarith

/-- Single-prime omission cost for Theorem PD-Effective (Wave 12):
omitting any single odd prime `p ≥ 3` from `G(z)` multiplies `1 / G(z)` by at most `2`. -/
theorem effective_omission_cost_le_two (p : ℕ) (hp : 3 ≤ p) :
    ((p : ℚ) - 1) / ((p : ℚ) - 2) ≤ 2 := by
  have hp2 : (0 : ℚ) < (p : ℚ) - 2 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  rw [div_le_iff₀ hp2]
  have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  linarith

/-- Effective unconditional density floor after omitting a single bad prime `p* ≥ 3`
(Wave 12): `(1 / 4) * ((p* - 2) / (p* - 1)) ≥ 1 / 8`. -/
theorem effective_density_bound_one_eighth (p : ℕ) (hp : 3 ≤ p) :
    (1 : ℚ) / 8 ≤ (1 / 4) * (((p : ℚ) - 2) / ((p : ℚ) - 1)) := by
  have h1 : (0 : ℚ) < (p : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  have hle : (1 : ℚ) / 2 ≤ ((p : ℚ) - 2) / ((p : ℚ) - 1) := by
    rw [le_div_iff₀ h1]
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
    linarith
  linarith

/-- Multi-exponent discriminant reduction mod `7` for `n = 2 * 3 ^ b * 5 ^ c` (Wave 12):
`(2 * 3 ^ b * 5 ^ c) ^ 2 + 4 ≡ 4 * 2 ^ (b + 2 * c) + 4 [MOD 7]`. -/
theorem pow_order_two_three_five_mod_seven (b c : ℕ) :
    (2 * 3 ^ b * 5 ^ c) ^ 2 + 4 ≡ 4 * 2 ^ (b + 2 * c) + 4 [MOD 7] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have h9 : (9 : ZMod 7) = 2 := by decide
  have h25 : (25 : ZMod 7) = 2 ^ 2 := by decide
  calc (2 * (3 : ZMod 7) ^ b * (5 : ZMod 7) ^ c) ^ 2 + 4
      = 4 * ((3 : ZMod 7) ^ 2) ^ b * ((5 : ZMod 7) ^ 2) ^ c + 4 := by
          rw [← pow_mul, ← pow_mul]
          ring_nf
    _ = 4 * (9 : ZMod 7) ^ b * (25 : ZMod 7) ^ c + 4 := by norm_num
    _ = 4 * (2 : ZMod 7) ^ b * ((2 : ZMod 7) ^ 2) ^ c + 4 := by rw [h9, h25]
    _ = 4 * (2 : ZMod 7) ^ (b + 2 * c) + 4 := by
          rw [← pow_mul, mul_assoc, ← pow_add]

open Classical in
/-- Weighted single-block Brun lower-bound induction (Wave 12–13):
for any finite set `R`, weights `0 ≤ p q ≤ 1`, and any `K : ℕ`,
`0 ≤ T_K(R) ≤ e_K(R)`, where
`T_K(R) = ∑_{B ⊆ R, |B| ≥ K} (-1)^{|B| - K} ∏_{q ∈ B} p q` and
`e_K(R) = ∑_{B ⊆ R, |B| = K} ∏_{q ∈ B} p q`. -/
theorem brun_weighted_single_block_bounds {α : Type*}
    (R : Finset α) (p : α → ℚ) (hp : ∀ q ∈ R, 0 ≤ p q ∧ p q ≤ 1) (K : ℕ) :
    0 ≤ (∑ B ∈ R.powerset.filter (fun B => K ≤ B.card),
          (-1 : ℚ) ^ (B.card - K) * ∏ q ∈ B, p q) ∧
    (∑ B ∈ R.powerset.filter (fun B => K ≤ B.card),
          (-1 : ℚ) ^ (B.card - K) * ∏ q ∈ B, p q) ≤
      ∑ B ∈ R.powerset.filter (fun B => B.card = K), ∏ q ∈ B, p q := by
  let T : Finset α → ℕ → ℚ := fun s k =>
    ∑ B ∈ s.powerset.filter (fun B => k ≤ B.card), (-1 : ℚ) ^ (B.card - k) * ∏ q ∈ B, p q
  let E : Finset α → ℕ → ℚ := fun s k =>
    ∑ B ∈ s.powerset.filter (fun B => B.card = k), ∏ q ∈ B, p q
  change 0 ≤ T R K ∧ T R K ≤ E R K
  have hT_zero : ∀ s : Finset α, (∀ q ∈ s, 0 ≤ p q ∧ p q ≤ 1) →
      T s 0 = ∏ q ∈ s, (1 - p q) := by
    intro s _hs
    simp only [T, Nat.zero_le, Finset.filter_true, Nat.sub_zero]
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.powerset_insert]
      have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) := by
        rw [Finset.disjoint_left]
        intro B h1 h2
        obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp h2
        exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a U))
      have hinj : Set.InjOn (insert a) (t.powerset : Set (Finset α)) := by
        intro U hU V hV heq
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
        simpa [Finset.erase_insert haU, Finset.erase_insert haV] using
          congrArg (fun x => x.erase a) heq
      rw [Finset.sum_union hdisj, Finset.sum_image hinj]
      have himg : ∑ U ∈ t.powerset, (-1 : ℚ) ^ (insert a U).card * ∏ q ∈ insert a U, p q =
          - p a * ∑ U ∈ t.powerset, (-1 : ℚ) ^ U.card * ∏ q ∈ U, p q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun U hU => ?_
        have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
        rw [Finset.card_insert_of_notMem haU, Finset.prod_insert haU, pow_succ]
        ring
      rw [himg, ih (fun q hq => _hs q (Finset.mem_insert_of_mem hq))]
      ring
  have hmain : ∀ s : Finset α, (∀ q ∈ s, 0 ≤ p q ∧ p q ≤ 1) →
      ∀ k : ℕ, 0 ≤ T s k ∧ T s k ≤ E s k := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ k
      cases k with
      | zero => simp [T, E, Finset.filter_singleton]
      | succ k' => simp [T, E, Finset.filter_singleton]
    | insert a t ha ih =>
      intro hpt k
      have hpa := hpt a (Finset.mem_insert_self a t)
      have hpt' : ∀ q ∈ t, 0 ≤ p q ∧ p q ≤ 1 := fun q hq => hpt q (Finset.mem_insert_of_mem hq)
      cases k with
      | zero =>
        rw [hT_zero (insert a t) hpt]
        have hE0 : E (insert a t) 0 = 1 := by
          have : (insert a t).powerset.filter (fun B => B.card = 0) = {∅} := by
            ext B
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
              Finset.card_eq_zero]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset _, h⟩⟩
          dsimp [E]
          rw [this, Finset.sum_singleton, Finset.prod_empty]
        rw [hE0]
        refine ⟨Finset.prod_nonneg fun q hq => by linarith [(hpt q hq).2], ?_⟩
        have hprod_le : ∀ s : Finset α, (∀ q ∈ s, 0 ≤ p q ∧ p q ≤ 1) →
            ∏ q ∈ s, (1 - p q) ≤ 1 := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simp
          | insert x u hx ihu =>
            intro hxu
            rw [Finset.prod_insert hx]
            have hx0 := hxu x (Finset.mem_insert_self x u)
            have hu_le := ihu (fun q hq => hxu q (Finset.mem_insert_of_mem hq))
            have hu_nn : 0 ≤ ∏ q ∈ u, (1 - p q) :=
              Finset.prod_nonneg fun q hq => by linarith [(hxu q (Finset.mem_insert_of_mem hq)).2]
            nlinarith
        exact hprod_le (insert a t) hpt
      | succ k' =>
        have hT_rec : T (insert a t) (k' + 1) = T t (k' + 1) + p a * T t k' := by
          dsimp [T]
          rw [Finset.powerset_insert, Finset.filter_union]
          have hdisj : Disjoint (t.powerset.filter fun B => k' + 1 ≤ B.card)
              ((t.powerset.image (insert a)).filter fun B => k' + 1 ≤ B.card) := by
            rw [Finset.disjoint_left]
            intro B h1 h2
            have hB1 := (Finset.mem_filter.mp h1).1
            have hB2 := (Finset.mem_filter.mp h2).1
            obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hB2
            exact ha (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self a U))
          rw [Finset.sum_union hdisj]
          congr 1
          have hfilt : (t.powerset.image (insert a)).filter (fun B => k' + 1 ≤ B.card) =
              (t.powerset.filter (fun U => k' ≤ U.card)).image (insert a) := by
            ext B
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨U, hU, rfl⟩, hcard⟩
              have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
              rw [Finset.card_insert_of_notMem haU] at hcard
              exact ⟨U, ⟨hU, by omega⟩, rfl⟩
            · rintro ⟨U, ⟨hU, hcard⟩, rfl⟩
              have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
              refine ⟨⟨U, hU, rfl⟩, ?_⟩
              rw [Finset.card_insert_of_notMem haU]
              omega
          have hinj : Set.InjOn (insert a)
              ((t.powerset.filter fun U => k' ≤ U.card) : Set (Finset α)) := by
            intro U hU V hV heq
            have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 h)
            have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 h)
            simpa [Finset.erase_insert haU, Finset.erase_insert haV] using
              congrArg (fun x => x.erase a) heq
          rw [hfilt, Finset.sum_image hinj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun U hU => ?_
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 h)
          rw [Finset.card_insert_of_notMem haU, Finset.prod_insert haU,
            show U.card + 1 - (k' + 1) = U.card - k' by omega]
          ring
        have hE_rec : E (insert a t) (k' + 1) = E t (k' + 1) + p a * E t k' := by
          dsimp [E]
          rw [Finset.powerset_insert, Finset.filter_union]
          have hdisj : Disjoint (t.powerset.filter fun B => B.card = k' + 1)
              ((t.powerset.image (insert a)).filter fun B => B.card = k' + 1) := by
            rw [Finset.disjoint_left]
            intro B h1 h2
            have hB1 := (Finset.mem_filter.mp h1).1
            have hB2 := (Finset.mem_filter.mp h2).1
            obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hB2
            exact ha (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self a U))
          rw [Finset.sum_union hdisj]
          congr 1
          have hfilt : (t.powerset.image (insert a)).filter (fun B => B.card = k' + 1) =
              (t.powerset.filter (fun U => U.card = k')).image (insert a) := by
            ext B
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨U, hU, rfl⟩, hcard⟩
              have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
              rw [Finset.card_insert_of_notMem haU] at hcard
              exact ⟨U, ⟨hU, by omega⟩, rfl⟩
            · rintro ⟨U, ⟨hU, hcard⟩, rfl⟩
              have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
              refine ⟨⟨U, hU, rfl⟩, ?_⟩
              rw [Finset.card_insert_of_notMem haU]
              omega
          have hinj : Set.InjOn (insert a)
              ((t.powerset.filter fun U => U.card = k') : Set (Finset α)) := by
            intro U hU V hV heq
            have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 h)
            have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 h)
            simpa [Finset.erase_insert haU, Finset.erase_insert haV] using
              congrArg (fun x => x.erase a) heq
          rw [hfilt, Finset.sum_image hinj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun U hU => ?_
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 h)
          rw [Finset.prod_insert haU]
        rw [hT_rec, hE_rec]
        have ⟨h0_1, hle_1⟩ := ih hpt' (k' + 1)
        have ⟨h0_0, hle_0⟩ := ih hpt' k'
        constructor <;> nlinarith
  exact hmain R hp K

open Classical in
/-- Elementary symmetric polynomial upper bound backing Theorem J2-Brun (Wave 13):
for any finite set `R`, nonnegative weights `p : α → ℚ`, and `K : ℕ`,
`K! * e_K(R) ≤ (∑_{q ∈ R} p q)^K`. -/
theorem brun_esym_le_pow_div_fact {α : Type*}
    (R : Finset α) (p : α → ℚ) (hp : ∀ q ∈ R, 0 ≤ p q) (K : ℕ) :
    (Nat.factorial K : ℚ) *
      (∑ B ∈ R.powerset.filter (fun B => B.card = K), ∏ q ∈ B, p q) ≤
      (∑ q ∈ R, p q) ^ K := by
  let E : Finset α → ℕ → ℚ := fun s k =>
    ∑ B ∈ s.powerset.filter (fun B => B.card = k), ∏ q ∈ B, p q
  change (Nat.factorial K : ℚ) * E R K ≤ (∑ q ∈ R, p q) ^ K
  have hmain : ∀ s : Finset α, (∀ q ∈ s, 0 ≤ p q) →
      ∀ k : ℕ, (Nat.factorial k : ℚ) * E s k ≤ (∑ q ∈ s, p q) ^ k := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ k
      cases k with
      | zero => simp [E, Finset.filter_singleton]
      | succ k' => simp [E, Finset.filter_singleton]
    | insert a t ha ih =>
      intro hpt k
      have hpa : 0 ≤ p a := hpt a (Finset.mem_insert_self a t)
      have hpt' : ∀ q ∈ t, 0 ≤ p q := fun q hq => hpt q (Finset.mem_insert_of_mem hq)
      cases k with
      | zero =>
        have hE0 : E (insert a t) 0 = 1 := by
          have : (insert a t).powerset.filter (fun B => B.card = 0) = {∅} := by
            ext B
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
              Finset.card_eq_zero]
            exact ⟨fun h => h.2, fun h => ⟨h ▸ Finset.empty_subset _, h⟩⟩
          dsimp [E]
          rw [this, Finset.sum_singleton, Finset.prod_empty]
        simp [hE0]
      | succ k' =>
        have hE_rec : E (insert a t) (k' + 1) = E t (k' + 1) + p a * E t k' := by
          dsimp [E]
          rw [Finset.powerset_insert, Finset.filter_union]
          have hdisj : Disjoint (t.powerset.filter fun B => B.card = k' + 1)
              ((t.powerset.image (insert a)).filter fun B => B.card = k' + 1) := by
            rw [Finset.disjoint_left]
            intro B h1 h2
            have hB1 := (Finset.mem_filter.mp h1).1
            have hB2 := (Finset.mem_filter.mp h2).1
            obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hB2
            exact ha (Finset.mem_powerset.mp hB1 (Finset.mem_insert_self a U))
          rw [Finset.sum_union hdisj]
          congr 1
          have hfilt : (t.powerset.image (insert a)).filter (fun B => B.card = k' + 1) =
              (t.powerset.filter (fun U => U.card = k')).image (insert a) := by
            ext B
            simp only [Finset.mem_filter, Finset.mem_image]
            constructor
            · rintro ⟨⟨U, hU, rfl⟩, hcard⟩
              have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
              rw [Finset.card_insert_of_notMem haU] at hcard
              exact ⟨U, ⟨hU, by omega⟩, rfl⟩
            · rintro ⟨U, ⟨hU, hcard⟩, rfl⟩
              have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
              refine ⟨⟨U, hU, rfl⟩, ?_⟩
              rw [Finset.card_insert_of_notMem haU]
              omega
          have hinj : Set.InjOn (insert a)
              ((t.powerset.filter fun U => U.card = k') : Set (Finset α)) := by
            intro U hU V hV heq
            have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 h)
            have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1 h)
            simpa [Finset.erase_insert haU, Finset.erase_insert haV] using
              congrArg (fun x => x.erase a) heq
          rw [hfilt, Finset.sum_image hinj, Finset.mul_sum]
          refine Finset.sum_congr rfl fun U hU => ?_
          have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 h)
          rw [Finset.prod_insert haU]
        rw [hE_rec, Finset.sum_insert ha]
        set S := ∑ q ∈ t, p q
        have hS0 : 0 ≤ S := Finset.sum_nonneg hpt'
        have h1 := ih hpt' (k' + 1)
        have h2 := ih hpt' k'
        have hfac : ((k' + 1).factorial : ℚ) = ((k' : ℚ) + 1) * (k'.factorial : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hbin : S ^ (k' + 1) + ((k' : ℚ) + 1) * p a * S ^ k' ≤ (p a + S) ^ (k' + 1) := by
          have hsub : ({k' + 1, k'} : Finset ℕ) ⊆ Finset.range (k' + 2) := by
            intro i hi
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢
            omega
          have hne : k' + 1 ≠ k' := by omega
          have hch1 : ((k' + 1).choose k' : ℚ) = (k' : ℚ) + 1 := by
            rw [Nat.choose_succ_self_right]; push_cast; ring
          have hch0 : ((k' + 1).choose (k' + 1) : ℚ) = 1 := by simp
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (f := fun m => S ^ m * p a ^ (k' + 1 - m) * ((k' + 1).choose m : ℚ))
            (fun m _ _ => by positivity)
          rw [Finset.sum_pair hne] at hle
          have hsw : ∑ m ∈ Finset.range (k' + 2),
              S ^ m * p a ^ (k' + 1 - m) * ((k' + 1).choose m : ℚ) =
              (S + p a) ^ (k' + 1) := (add_pow S (p a) (k' + 1)).symm
          rw [hsw, add_comm S (p a), hch1, hch0] at hle
          simp only [Nat.sub_self, pow_zero, mul_one,
            show k' + 1 - k' = 1 by omega, pow_one] at hle
          linarith
        calc ((k' + 1).factorial : ℚ) * (E t (k' + 1) + p a * E t k')
            = ((k' + 1).factorial : ℚ) * E t (k' + 1) +
                ((k' : ℚ) + 1) * p a * ((k'.factorial : ℚ) * E t k') := by
              rw [hfac]; ring
          _ ≤ S ^ (k' + 1) + ((k' : ℚ) + 1) * p a * S ^ k' := by
              have hnn : 0 ≤ ((k' : ℚ) + 1) * p a := by positivity
              nlinarith
          _ ≤ (p a + S) ^ (k' + 1) := hbin
  exact hmain R hp K

/-- Small-`r` uniform closure inequality for Theorem J2-Brun (Wave 13):
for `r ≤ r₀` with `V ≥ c > 0` and `L ≥ 2 · 3^{r₀} / c`, we have `(1/2) · L · c ≥ 3^{r₀}`. -/
theorem effective_small_r_bound_ineq {r0 : ℕ} {c L : ℚ} (hc : 0 < c)
    (hL : 2 * (3 ^ r0 : ℚ) / c ≤ L) :
    (3 ^ r0 : ℚ) ≤ (1 / 2) * L * c := by
  have h1 : 2 * (3 ^ r0 : ℚ) ≤ L * c := (div_le_iff₀ hc).mp hL
  linarith

/-- Multi-exponent discriminant reduction mod `13` for `n = 2 * 3 ^ b * 5 ^ c` (Wave 13):
`(2 * 3 ^ b * 5 ^ c) ^ 2 + 4 ≡ 4 * 9 ^ b * 12 ^ c + 4 [MOD 13]`. -/
theorem pow_order_two_three_five_mod_thirteen (b c : ℕ) :
    (2 * 3 ^ b * 5 ^ c) ^ 2 + 4 ≡ 4 * 9 ^ b * 12 ^ c + 4 [MOD 13] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  have h25 : (25 : ZMod 13) = 12 := by decide
  calc (2 * (3 : ZMod 13) ^ b * (5 : ZMod 13) ^ c) ^ 2 + 4
      = 4 * ((3 : ZMod 13) ^ 2) ^ b * ((5 : ZMod 13) ^ 2) ^ c + 4 := by
          rw [← pow_mul, ← pow_mul]
          ring_nf
    _ = 4 * (9 : ZMod 13) ^ b * (25 : ZMod 13) ^ c + 4 := by norm_num
    _ = 4 * (9 : ZMod 13) ^ b * (12 : ZMod 13) ^ c + 4 := by rw [h25]

open Classical in
private lemma sum_powerset_weighted_eq_prod {α : Type*} (s : Finset α) (p : α → ℚ) :
    ∑ B ∈ s.powerset, (-1 : ℚ) ^ B.card * ∏ q ∈ B, p q = ∏ q ∈ s, (1 - p q) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.powerset_insert]
    have hdisj : Disjoint t.powerset (t.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro B h1 h2
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp h2
      exact ha (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a U))
    have hinj : Set.InjOn (insert a) (t.powerset : Set (Finset α)) := by
      intro U hU V hV heq
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      have haV : a ∉ V := fun h => ha (Finset.mem_powerset.mp hV h)
      simpa [Finset.erase_insert haU, Finset.erase_insert haV] using
        congrArg (fun x => x.erase a) heq
    rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    have himg : ∑ U ∈ t.powerset, (-1 : ℚ) ^ (insert a U).card * ∏ q ∈ insert a U, p q =
        - p a * ∑ U ∈ t.powerset, (-1 : ℚ) ^ U.card * ∏ q ∈ U, p q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => ?_
      have haU : a ∉ U := fun h => ha (Finset.mem_powerset.mp hU h)
      rw [Finset.card_insert_of_notMem haU, Finset.prod_insert haU, pow_succ]
      ring
    rw [himg, ih]
    ring

open Classical in
/-- Full **weighted** multi-block Brun combinatorial sieve error theorem (Wave 14 — crown jewel
connecting `brun_multi_block_mobius_le`, `brun_weighted_single_block_bounds`, and
`brun_esym_le_pow_div_fact`): for any pairwise disjoint blocks `P : Fin J → Finset α`,
weights `0 ≤ p q ≤ 1`, and `b ≥ 1`,
`0 ≤ V - S⁻ ≤ ∑ j : Fin J, V_gt j * (S_j ^ T_j / T_j!)`. -/
theorem brun_weighted_multi_block_error_le {α : Type*} {J : ℕ}
    (P : Fin J → Finset α)
    (hdisj : ∀ i j : Fin J, i ≠ j → Disjoint (P i) (P j))
    (p : α → ℚ) (hp : ∀ q ∈ Finset.univ.biUnion P, 0 ≤ p q ∧ p q ≤ 1)
    {b : ℕ} (hb : 1 ≤ b) :
    let U := Finset.univ.biUnion P
    let pref := fun (T : Finset α) (j : Fin J) =>
      ∑ i ∈ Finset.univ.filter (· ≤ j), (T ∩ P i).card
    let thresh := fun (j : Fin J) => 2 * b - 1 + 2 * j.val
    let chi := fun (T : Finset α) => ∀ j : Fin J, pref T j ≤ thresh j
    let Tdeg := fun (j : Fin J) => thresh j + 1
    let S_pref := fun (j : Fin J) =>
      ∑ i ∈ Finset.univ.filter (· ≤ j), ∑ q ∈ P i, p q
    let V_gt := fun (j : Fin J) =>
      ∏ i ∈ Finset.univ.filter (j < ·), ∏ q ∈ P i, (1 - p q)
    let err := (∏ q ∈ U, (1 - p q)) -
      ∑ T ∈ U.powerset.filter chi, (-1 : ℚ) ^ T.card * ∏ q ∈ T, p q
    0 ≤ err ∧ err ≤ ∑ j : Fin J, V_gt j * (S_pref j ^ Tdeg j / ((Tdeg j).factorial : ℚ)) := by
  dsimp only
  set U := Finset.univ.biUnion P
  set pref : Finset α → Fin J → ℕ :=
    fun T j => ∑ i ∈ Finset.univ.filter (· ≤ j), (T ∩ P i).card
  set thresh : Fin J → ℕ := fun j => 2 * b - 1 + 2 * j.val
  set chi : Finset α → Prop := fun T => ∀ j : Fin J, pref T j ≤ thresh j
  set Tdeg : Fin J → ℕ := fun j => thresh j + 1
  set S_pref : Fin J → ℚ := fun j => ∑ i ∈ Finset.univ.filter (· ≤ j), ∑ q ∈ P i, p q
  set V_gt : Fin J → ℚ := fun j => ∏ i ∈ Finset.univ.filter (j < ·), ∏ q ∈ P i, (1 - p q)
  set w : Finset α → ℚ := fun T => ∏ q ∈ T, p q
  let fail : Fin J → Finset (Finset α) := fun j =>
    U.powerset.filter fun T => (∀ i : Fin J, i < j → pref T i ≤ thresh i) ∧ thresh j < pref T j
  have hcov : U.powerset.filter (fun T => ¬ chi T) = Finset.univ.biUnion fail := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_univ,
      true_and, fail]
    constructor
    · rintro ⟨hTU, hnot⟩
      have hex : ∃ j : Fin J, thresh j < pref T j := by
        by_contra hall; push Not at hall; exact hnot hall
      let j0 := Finset.min' (Finset.univ.filter fun j : Fin J => thresh j < pref T j) (by
        obtain ⟨j, hj⟩ := hex
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
      have hj0_mem : j0 ∈ Finset.univ.filter fun j : Fin J => thresh j < pref T j :=
        Finset.min'_mem _ _
      have hj0_gt : thresh j0 < pref T j0 := (Finset.mem_filter.mp hj0_mem).2
      have hj0_min : ∀ i : Fin J, i < j0 → pref T i ≤ thresh i := by
        intro i hi; by_contra hgt; push Not at hgt
        exact not_lt_of_ge (Finset.min'_le _ i
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩)) hi
      exact ⟨j0, hTU, hj0_min, hj0_gt⟩
    · rintro ⟨j, hTU, _, hgt⟩
      exact ⟨hTU, fun hall => not_lt_of_ge (hall j) hgt⟩
  have hpwd : Set.PairwiseDisjoint (Finset.univ : Finset (Fin J)) fail := by
    intro j₁ _ j₂ _ hne
    change Disjoint (fail j₁) (fail j₂)
    rw [Finset.disjoint_left]
    intro T h1 h2
    simp only [fail, Finset.mem_filter] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact not_lt_of_ge (h2.2.1 j₁ hlt) h1.2.2
    · exact not_lt_of_ge (h1.2.1 j₂ hlt) h2.2.2
  have herr_eq : (∏ q ∈ U, (1 - p q)) - ∑ T ∈ U.powerset.filter chi, (-1 : ℚ) ^ T.card * w T =
      ∑ j : Fin J, ∑ T ∈ fail j, (-1 : ℚ) ^ T.card * w T := by
    rw [← sum_powerset_weighted_eq_prod U p]
    have hsplit := Finset.sum_filter_add_sum_filter_not U.powerset chi
      (fun T => (-1 : ℚ) ^ T.card * w T)
    rw [hcov, Finset.sum_biUnion hpwd] at hsplit
    linarith
  rw [herr_eq]
  have hblock : ∀ j : Fin J,
      0 ≤ ∑ T ∈ fail j, (-1 : ℚ) ^ T.card * w T ∧
      ∑ T ∈ fail j, (-1 : ℚ) ^ T.card * w T ≤
        V_gt j * (S_pref j ^ Tdeg j / ((Tdeg j).factorial : ℚ)) := by
    intro j
    let S_lt := (Finset.univ.filter (· < j)).biUnion P
    let S_eq := P j
    let S_gt := (Finset.univ.filter (j < ·)).biUnion P
    have hd_le : Disjoint S_lt S_eq := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp h1
      exact Finset.disjoint_left.mp (hdisj k j (ne_of_lt (Finset.mem_filter.mp hk).2)) hxk h2
    have hd_lg : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp h2
      exact Finset.disjoint_left.mp
        (hdisj k l (ne_of_lt (lt_trans (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2)))
        hxk hxl
    have hd_eg : Disjoint S_eq S_gt := by
      rw [Finset.disjoint_left]; intro x h1 h2
      obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp h2
      exact Finset.disjoint_left.mp (hdisj j l (ne_of_lt (Finset.mem_filter.mp hl).2)) h1 hxl
    have hUpart : U = S_lt ∪ (S_eq ∪ S_gt) := by
      ext x
      simp only [U, S_lt, S_eq, S_gt, Finset.mem_union, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hxi⟩
        rcases lt_trichotomy i j with h | rfl | h
        · exact Or.inl ⟨i, h, hxi⟩
        · exact Or.inr (Or.inl hxi)
        · exact Or.inr (Or.inr ⟨i, h, hxi⟩)
      · rintro (⟨i, _, hxi⟩ | hxi | ⟨i, _, hxi⟩)
        · exact ⟨i, hxi⟩
        · exact ⟨j, hxi⟩
        · exact ⟨i, hxi⟩
    have hcard_inter_lt : ∀ (A : Finset α) (i : Fin J), A ⊆ S_lt → j ≤ i →
        (A ∩ P i).card = 0 := by
      intro A i hA hji
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp (hA (Finset.mem_inter.mp hx).1)
      exact Finset.disjoint_left.mp
        (hdisj k i (ne_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp hk).2 hji)))
        hxk (Finset.mem_inter.mp hx).2
    have hcard_inter_eq : ∀ (B : Finset α) (i : Fin J), B ⊆ S_eq → i ≠ j →
        (B ∩ P i).card = 0 := by
      intro B i hB hne
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact Finset.disjoint_left.mp (hdisj j i hne.symm)
        (hB (Finset.mem_inter.mp hx).1) (Finset.mem_inter.mp hx).2
    have hcard_inter_gt : ∀ (C : Finset α) (i : Fin J), C ⊆ S_gt → i ≤ j →
        (C ∩ P i).card = 0 := by
      intro C i hC hij
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp (hC (Finset.mem_inter.mp hx).1)
      exact Finset.disjoint_left.mp
        (hdisj k i (ne_of_gt (lt_of_le_of_lt hij (Finset.mem_filter.mp hk).2)))
        hxk (Finset.mem_inter.mp hx).2
    have hpref_lt_eq_card : ∀ A : Finset α, A ⊆ S_lt →
        ∑ i ∈ Finset.univ.filter (· < j), (A ∩ P i).card = A.card := by
      intro A hA
      have hdisj_fam : Set.PairwiseDisjoint (Finset.univ.filter (· < j) : Set (Fin J))
          (fun i => A ∩ P i) := by
        intro i₁ _ i₂ _ hne
        change Disjoint (A ∩ P i₁) (A ∩ P i₂)
        exact (hdisj i₁ i₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_biUnion hdisj_fam]
      congr 1; ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => by
        obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (hA hx)
        exact ⟨i, (Finset.mem_filter.mp hi).2, hx, hxi⟩⟩
    have hpref_union_lt : ∀ (A B C : Finset α) (i : Fin J),
        A ⊆ S_lt → B ⊆ S_eq → C ⊆ S_gt → i < j → pref (A ∪ (B ∪ C)) i = pref A i := by
      intro A B C i hA hB hC hij
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k < j := lt_of_le_of_lt (Finset.mem_filter.mp hk).2 hij
      have hBe := Finset.card_eq_zero.mp (hcard_inter_eq B k hB (ne_of_lt hkj))
      have hCe := Finset.card_eq_zero.mp (hcard_inter_gt C k hC hkj.le)
      rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, hBe, hCe]; simp
    have hpref_union_j : ∀ (A B C : Finset α),
        A ⊆ S_lt → B ⊆ S_eq → C ⊆ S_gt → pref (A ∪ (B ∪ C)) j = A.card + B.card := by
      intro A B C hA hB hC
      have hsplit_j : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      simp only [pref]
      rw [hsplit_j, Finset.sum_insert (by simp)]
      have htj : ((A ∪ (B ∪ C)) ∩ P j).card = B.card := by
        have hAe := Finset.card_eq_zero.mp (hcard_inter_lt A j hA le_rfl)
        have hCe := Finset.card_eq_zero.mp (hcard_inter_gt C j hC le_rfl)
        have hBeq : B ∩ P j = B := Finset.inter_eq_left.mpr hB
        rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, hAe, hCe, hBeq]
        simp
      have htlt : ∑ i ∈ Finset.univ.filter (· < j), ((A ∪ (B ∪ C)) ∩ P i).card = A.card := by
        rw [← hpref_lt_eq_card A hA]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hij : i < j := (Finset.mem_filter.mp hi).2
        have hBe := Finset.card_eq_zero.mp (hcard_inter_eq B i hB (ne_of_lt hij))
        have hCe := Finset.card_eq_zero.mp (hcard_inter_gt C i hC hij.le)
        rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right, hBe, hCe]; simp
      rw [htj, htlt, add_comm]
    let goodLt := S_lt.powerset.filter fun A => ∀ i : Fin J, i < j → pref A i ≤ thresh i
    let K_of : Finset α → ℕ := fun A => Tdeg j - A.card
    let triples := goodLt.sigma fun A =>
      (S_eq.powerset.filter fun B => K_of A ≤ B.card) ×ˢ S_gt.powerset
    have hbij : ∑ T ∈ fail j, (-1 : ℚ) ^ T.card * w T =
        ∑ x ∈ triples, (-1 : ℚ) ^ (x.1.card + x.2.1.card + x.2.2.card) *
          (w x.1 * w x.2.1 * w x.2.2) := by
      symm
      refine Finset.sum_bij (fun x _ => x.1 ∪ (x.2.1 ∪ x.2.2)) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [triples, Finset.mem_sigma, goodLt, Finset.mem_product,
          Finset.mem_filter, Finset.mem_powerset] at hx
        obtain ⟨⟨hA, hgood⟩, ⟨hB, hK⟩, hC⟩ := hx
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_, ?_⟩
        · rw [hUpart]; exact Finset.union_subset_union hA (Finset.union_subset_union hB hC)
        · intro i hij; rw [hpref_union_lt x.1 x.2.1 x.2.2 i hA hB hC hij]; exact hgood i hij
        · rw [hpref_union_j x.1 x.2.1 x.2.2 hA hB hC]; dsimp [K_of, Tdeg] at hK; omega
      · intro x₁ hx₁ x₂ hx₂ heq
        simp only [triples, Finset.mem_sigma, goodLt, Finset.mem_product,
          Finset.mem_filter, Finset.mem_powerset] at hx₁ hx₂
        have hA_eq : x₁.1 = x₂.1 := by
          have := congrArg (· ∩ S_lt) heq
          have h1 : (x₁.1 ∪ (x₁.2.1 ∪ x₁.2.2)) ∩ S_lt = x₁.1 := by
            rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr hx₁.1.1,
              Finset.disjoint_iff_inter_eq_empty.mp (hd_le.symm.mono_left hx₁.2.1.1),
              Finset.disjoint_iff_inter_eq_empty.mp (hd_lg.symm.mono_left hx₁.2.2)]; simp
          have h2 : (x₂.1 ∪ (x₂.2.1 ∪ x₂.2.2)) ∩ S_lt = x₂.1 := by
            rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr hx₂.1.1,
              Finset.disjoint_iff_inter_eq_empty.mp (hd_le.symm.mono_left hx₂.2.1.1),
              Finset.disjoint_iff_inter_eq_empty.mp (hd_lg.symm.mono_left hx₂.2.2)]; simp
          simpa [h1, h2] using this
        have hB_eq : x₁.2.1 = x₂.2.1 := by
          have := congrArg (· ∩ S_eq) heq
          have h1 : (x₁.1 ∪ (x₁.2.1 ∪ x₁.2.2)) ∩ S_eq = x₁.2.1 := by
            rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (hd_le.mono_left hx₁.1.1),
              Finset.inter_eq_left.mpr hx₁.2.1.1,
              Finset.disjoint_iff_inter_eq_empty.mp (hd_eg.symm.mono_left hx₁.2.2)]; simp
          have h2 : (x₂.1 ∪ (x₂.2.1 ∪ x₂.2.2)) ∩ S_eq = x₂.2.1 := by
            rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (hd_le.mono_left hx₂.1.1),
              Finset.inter_eq_left.mpr hx₂.2.1.1,
              Finset.disjoint_iff_inter_eq_empty.mp (hd_eg.symm.mono_left hx₂.2.2)]; simp
          simpa [h1, h2] using this
        have hC_eq : x₁.2.2 = x₂.2.2 := by
          have := congrArg (· ∩ S_gt) heq
          have h1 : (x₁.1 ∪ (x₁.2.1 ∪ x₁.2.2)) ∩ S_gt = x₁.2.2 := by
            rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (hd_lg.mono_left hx₁.1.1),
              Finset.disjoint_iff_inter_eq_empty.mp (hd_eg.mono_left hx₁.2.1.1),
              Finset.inter_eq_left.mpr hx₁.2.2]; simp
          have h2 : (x₂.1 ∪ (x₂.2.1 ∪ x₂.2.2)) ∩ S_gt = x₂.2.2 := by
            rw [Finset.union_inter_distrib_right, Finset.union_inter_distrib_right,
              Finset.disjoint_iff_inter_eq_empty.mp (hd_lg.mono_left hx₂.1.1),
              Finset.disjoint_iff_inter_eq_empty.mp (hd_eg.mono_left hx₂.2.1.1),
              Finset.inter_eq_left.mpr hx₂.2.2]; simp
          simpa [h1, h2] using this
        rcases x₁ with ⟨a1, b1, c1⟩; rcases x₂ with ⟨a2, b2, c2⟩
        dsimp at hA_eq hB_eq hC_eq; subst hA_eq; subst hB_eq; subst hC_eq; rfl
      · intro T hT
        simp only [fail, Finset.mem_filter, Finset.mem_powerset] at hT
        obtain ⟨hTU, hlt_ok, hj_gt⟩ := hT
        have hT_eq : (T ∩ S_lt) ∪ ((T ∩ S_eq) ∪ (T ∩ S_gt)) = T := by
          rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, ← hUpart]
          exact Finset.inter_eq_left.mpr hTU
        refine ⟨⟨T ∩ S_lt, (T ∩ S_eq, T ∩ S_gt)⟩, ?_, hT_eq⟩
        simp only [triples, Finset.mem_sigma, goodLt, Finset.mem_product,
          Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨Finset.inter_subset_right, ?_⟩, ⟨Finset.inter_subset_right, ?_⟩,
          Finset.inter_subset_right⟩
        · intro i hij
          rw [← hpref_union_lt _ _ _ i Finset.inter_subset_right Finset.inter_subset_right
            Finset.inter_subset_right hij, hT_eq]
          exact hlt_ok i hij
        · rw [← hT_eq, hpref_union_j _ _ _ Finset.inter_subset_right Finset.inter_subset_right
            Finset.inter_subset_right] at hj_gt
          dsimp [K_of, Tdeg]; omega
      · intro x hx
        simp only [triples, Finset.mem_sigma, goodLt, Finset.mem_product,
          Finset.mem_filter, Finset.mem_powerset] at hx
        obtain ⟨⟨hA, _⟩, ⟨hB, _⟩, hC⟩ := hx
        have h1 : Disjoint x.1 (x.2.1 ∪ x.2.2) :=
          Finset.disjoint_union_right.mpr ⟨hd_le.mono hA hB, hd_lg.mono hA hC⟩
        have h2 : Disjoint x.2.1 x.2.2 := hd_eg.mono hB hC
        rw [Finset.card_union_of_disjoint h1, Finset.card_union_of_disjoint h2, add_assoc]
        dsimp [w]
        rw [Finset.prod_union h1, Finset.prod_union h2, mul_assoc]
    have hVgt_eq : ∏ q ∈ S_gt, (1 - p q) = V_gt j := by
      have hpwd_gt : Set.PairwiseDisjoint (Finset.univ.filter (j < ·) : Finset (Fin J)) P :=
        fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne
      exact Finset.prod_biUnion hpwd_gt
    have hVgt_nn : 0 ≤ V_gt j := by
      rw [← hVgt_eq]
      refine Finset.prod_nonneg fun q hq => ?_
      have hqU : q ∈ U := by
        rw [hUpart]; exact Finset.mem_union_right _ (Finset.mem_union_right _ hq)
      linarith [(hp q hqU).2]
    have hfact_all : ∑ T ∈ fail j, (-1 : ℚ) ^ T.card * w T =
        V_gt j * ∑ A ∈ goodLt, w A *
          (∑ B ∈ S_eq.powerset.filter fun B => K_of A ≤ B.card,
            (-1 : ℚ) ^ (B.card - K_of A) * w B) := by
      rw [hbij, Finset.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun A hA => ?_
      have hA_sub : A ⊆ S_lt := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hA_le : A.card ≤ Tdeg j := by
        by_cases hj0 : j.val = 0
        · have hSlt_e : S_lt = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
            obtain ⟨i, hi, _⟩ := Finset.mem_biUnion.mp hx
            exact not_lt_of_ge (by omega : j.val ≤ i.val) (Finset.mem_filter.mp hi).2
          have hAe : A = ∅ := Finset.subset_empty.mp (hSlt_e ▸ hA_sub)
          rw [hAe]; simp
        · let jm : Fin J := ⟨j.val - 1, by omega⟩
          have hjm_lt : jm < j := by change j.val - 1 < j.val; omega
          have hgood := (Finset.mem_filter.mp hA).2 jm hjm_lt
          have hsub : Finset.univ.filter (· ≤ jm) = Finset.univ.filter (· < j) := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change i.val ≤ j.val - 1 ↔ i.val < j.val; omega
          have hcard_eq : pref A jm = A.card := by
            simp only [pref, hsub]; exact hpref_lt_eq_card A hA_sub
          rw [hcard_eq] at hgood
          dsimp [Tdeg, thresh, jm] at hgood ⊢; omega
      have hinner : ∑ q ∈ (S_eq.powerset.filter fun B => K_of A ≤ B.card) ×ˢ S_gt.powerset,
            (-1 : ℚ) ^ (A.card + q.1.card + q.2.card) * (w A * w q.1 * w q.2) =
          V_gt j * (w A * ∑ B ∈ S_eq.powerset.filter fun B => K_of A ≤ B.card,
            (-1 : ℚ) ^ (B.card - K_of A) * w B) := by
        rw [Finset.sum_product, ← hVgt_eq, ← sum_powerset_weighted_eq_prod S_gt p]
        rw [Finset.mul_sum]
        have hrew : ∀ B ∈ S_eq.powerset.filter fun B => K_of A ≤ B.card,
            ∑ C ∈ S_gt.powerset, (-1 : ℚ) ^ (A.card + B.card + C.card) * (w A * w B * w C) =
            (∑ C ∈ S_gt.powerset, (-1 : ℚ) ^ C.card * w C) *
              (w A * ((-1 : ℚ) ^ (B.card - K_of A) * w B)) := by
          intro B hB
          have hKB : K_of A ≤ B.card := (Finset.mem_filter.mp hB).2
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun C _ => ?_
          have hexp : A.card + B.card + C.card =
              (2 * (b + j.val)) + C.card + (B.card - K_of A) := by
            dsimp [K_of, Tdeg, thresh] at hKB hA_le ⊢; omega
          rw [hexp, pow_add, pow_add]
          have hev : (-1 : ℚ) ^ (2 * (b + j.val)) = 1 := by rw [pow_mul]; norm_num
          rw [hev]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum, ← Finset.mul_sum]
      exact hinner
    rw [hfact_all]
    have hp_eq : ∀ q ∈ S_eq, 0 ≤ p q ∧ p q ≤ 1 := fun q hq =>
      hp q (by rw [hUpart]; exact Finset.mem_union_right _ (Finset.mem_union_left _ hq))
    have hp_lt : ∀ q ∈ S_lt, 0 ≤ p q := fun q hq =>
      (hp q (by rw [hUpart]; exact Finset.mem_union_left _ hq)).1
    have hw_nn : ∀ A : Finset α, A ⊆ S_lt → 0 ≤ w A :=
      fun A hA => Finset.prod_nonneg fun q hq => hp_lt q (hA hq)
    have hX_nn : 0 ≤ ∑ q ∈ S_eq, p q := Finset.sum_nonneg fun q hq => (hp_eq q hq).1
    have hSlt_nn : 0 ≤ ∑ q ∈ S_lt, p q := Finset.sum_nonneg hp_lt
    have hSpref_eq : S_pref j = (∑ q ∈ S_lt, p q) + ∑ q ∈ S_eq, p q := by
      have hsplit_j : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact le_iff_eq_or_lt
      have hpwd_lt : Set.PairwiseDisjoint (Finset.univ.filter (· < j) : Set (Fin J)) P :=
        fun i₁ _ i₂ _ hne => hdisj i₁ i₂ hne
      dsimp [S_pref, S_lt, S_eq]
      rw [hsplit_j, Finset.sum_insert (by simp), Finset.sum_biUnion hpwd_lt, add_comm]
    constructor
    · refine mul_nonneg hVgt_nn (Finset.sum_nonneg fun A hA => ?_)
      have hA_sub : A ⊆ S_lt := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      exact mul_nonneg (hw_nn A hA_sub) (brun_weighted_single_block_bounds S_eq p hp_eq (K_of A)).1
    · refine mul_le_mul_of_nonneg_left ?_ hVgt_nn
      set X_j := ∑ q ∈ S_eq, p q
      set S_lt_sum := ∑ q ∈ S_lt, p q
      calc ∑ A ∈ goodLt, w A *
              (∑ B ∈ S_eq.powerset.filter fun B => K_of A ≤ B.card,
                (-1 : ℚ) ^ (B.card - K_of A) * w B)
          ≤ ∑ A ∈ goodLt, w A * (X_j ^ K_of A / ((K_of A).factorial : ℚ)) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hA_sub : A ⊆ S_lt := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
            refine mul_le_mul_of_nonneg_left ?_ (hw_nn A hA_sub)
            have h1 := (brun_weighted_single_block_bounds S_eq p hp_eq (K_of A)).2
            have h2 := brun_esym_le_pow_div_fact S_eq p (fun q hq => (hp_eq q hq).1) (K_of A)
            have hfpos : (0 : ℚ) < ((K_of A).factorial : ℚ) := by
              exact_mod_cast Nat.factorial_pos (K_of A)
            exact h1.trans ((le_div_iff₀' hfpos).mpr h2)
        _ ≤ ∑ A ∈ S_lt.powerset.filter (fun A => A.card ≤ Tdeg j),
              w A * (X_j ^ (Tdeg j - A.card) / ((Tdeg j - A.card).factorial : ℚ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun A hA _ => ?_
            · intro A hA
              have hA_sub : A ⊆ S_lt := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
              have hA_le : A.card ≤ Tdeg j := by
                by_cases hj0 : j.val = 0
                · have hSlt_e : S_lt = ∅ := by
                    rw [Finset.eq_empty_iff_forall_notMem]; intro x hx
                    obtain ⟨i, hi, _⟩ := Finset.mem_biUnion.mp hx
                    exact not_lt_of_ge (by omega : j.val ≤ i.val) (Finset.mem_filter.mp hi).2
                  have hAe : A = ∅ := Finset.subset_empty.mp (hSlt_e ▸ hA_sub)
                  rw [hAe]; simp
                · let jm : Fin J := ⟨j.val - 1, by omega⟩
                  have hjm_lt : jm < j := by change j.val - 1 < j.val; omega
                  have hgood := (Finset.mem_filter.mp hA).2 jm hjm_lt
                  have hsub : Finset.univ.filter (· ≤ jm) = Finset.univ.filter (· < j) := by
                    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    change i.val ≤ j.val - 1 ↔ i.val < j.val; omega
                  have hcard_eq : pref A jm = A.card := by
                    simp only [pref, hsub]; exact hpref_lt_eq_card A hA_sub
                  rw [hcard_eq] at hgood
                  dsimp [Tdeg, thresh, jm] at hgood ⊢; omega
              exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA_sub, hA_le⟩
            · exact mul_nonneg (hw_nn A (Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1))
                (div_nonneg (pow_nonneg hX_nn _) (by exact_mod_cast (Nat.factorial_pos _).le))
        _ = ∑ m ∈ Finset.range (Tdeg j + 1),
              (∑ A ∈ S_lt.powerset.filter (fun A => A.card = m), w A) *
                (X_j ^ (Tdeg j - m) / ((Tdeg j - m).factorial : ℚ)) := by
            have hbi : S_lt.powerset.filter (fun A => A.card ≤ Tdeg j) =
                (Finset.range (Tdeg j + 1)).biUnion
                  (fun m => S_lt.powerset.filter (fun A => A.card = m)) := by
              ext A; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
                Finset.mem_range]
              exact ⟨fun ⟨hA, hle⟩ => ⟨A.card, by omega, hA, rfl⟩,
                fun ⟨m, hm, hA, hcard⟩ => ⟨hA, by omega⟩⟩
            have hd_m : Set.PairwiseDisjoint (Finset.range (Tdeg j + 1) : Finset ℕ)
                (fun m => S_lt.powerset.filter (fun A => A.card = m)) := by
              intro m₁ _ m₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]; intro A h1 h2
              exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
            rw [hbi, Finset.sum_biUnion hd_m]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun A hA => by rw [(Finset.mem_filter.mp hA).2]
        _ ≤ ∑ m ∈ Finset.range (Tdeg j + 1),
              (S_lt_sum ^ m / (m.factorial : ℚ)) *
                (X_j ^ (Tdeg j - m) / ((Tdeg j - m).factorial : ℚ)) := by
            refine Finset.sum_le_sum fun m _ => ?_
            refine mul_le_mul_of_nonneg_right ?_
              (div_nonneg (pow_nonneg hX_nn _) (by exact_mod_cast (Nat.factorial_pos _).le))
            have hfpos : (0 : ℚ) < (m.factorial : ℚ) := by exact_mod_cast Nat.factorial_pos m
            exact (le_div_iff₀' hfpos).mpr (brun_esym_le_pow_div_fact S_lt p hp_lt m)
        _ = S_pref j ^ Tdeg j / ((Tdeg j).factorial : ℚ) := by
            rw [hSpref_eq, add_pow]
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hle : m ≤ Tdeg j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            have hch : m.factorial * (Tdeg j - m).factorial * (Tdeg j).choose m =
                (Tdeg j).factorial := by
              have := Nat.choose_mul_factorial_mul_factorial hle
              linarith
            have hch_q : (m.factorial : ℚ) * ((Tdeg j - m).factorial : ℚ) *
                ((Tdeg j).choose m : ℚ) = ((Tdeg j).factorial : ℚ) := by exact_mod_cast hch
            have hf1 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
            have hf2 : ((Tdeg j - m).factorial : ℚ) ≠ 0 := by
              exact_mod_cast Nat.factorial_ne_zero (Tdeg j - m)
            have hf3 : ((Tdeg j).factorial : ℚ) ≠ 0 := by
              exact_mod_cast Nat.factorial_ne_zero (Tdeg j)
            field_simp [hf1, hf2, hf3]
            linear_combination S_lt_sum ^ m * X_j ^ (Tdeg j - m) * hch_q.symm
  exact ⟨Finset.sum_nonneg fun j _ => (hblock j).1,
    Finset.sum_le_sum fun j _ => (hblock j).2⟩

/-- Residue-class count in `[1, M]` (Wave 14): for any `q > 0` and `r : ℕ`,
`#{k ∈ [1, M] : k % q = r} ≤ M / q + 1`. -/
theorem card_Icc_mod_eq_le (M q r : ℕ) (_hq : 0 < q) :
    ((Finset.Icc 1 M).filter fun k => k % q = r).card ≤ M / q + 1 := by
  have hinj : Set.InjOn (fun k => k / q)
      (((Finset.Icc 1 M).filter fun k => k % q = r) : Set ℕ) := by
    intro a ha b hb heq
    have ra : a % q = r := (Finset.mem_filter.mp ha).2
    have rb : b % q = r := (Finset.mem_filter.mp hb).2
    dsimp only at heq
    have ea := Nat.div_add_mod a q
    have eb := Nat.div_add_mod b q
    rw [heq] at ea
    omega
  have hsub : ((Finset.Icc 1 M).filter fun k => k % q = r).image (fun k => k / q) ⊆
      Finset.range (M / q + 1) := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    have hkM : k ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hkM))
  calc ((Finset.Icc 1 M).filter fun k => k % q = r).card
      = (((Finset.Icc 1 M).filter fun k => k % q = r).image (fun k => k / q)).card :=
          (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (M / q + 1)).card := Finset.card_le_card hsub
    _ = M / q + 1 := Finset.card_range _

/-- Small-vs-large covering tradeoff inequality (Wave 14):
for any covering of `S` by `Q_ram`, `Q_small`, and `Q_large` with hit bounds
`N/(2q)+1`, `2*(N/(2q)+1)`, and `2` respectively,
`|S| ≤ ∑_{Q_ram} (N/(2q)+1) + ∑_{Q_small} 2(N/(2q)+1) + 2|Q_large|`. -/
theorem union_bound_covering_tradeoff {N : ℕ}
    (S Q_ram Q_small Q_large : Finset ℕ) (hit : ℕ → Finset ℕ)
    (hcov : S ⊆ (Q_ram.biUnion hit) ∪ (Q_small.biUnion hit) ∪ (Q_large.biUnion hit))
    (hram : ∀ q ∈ Q_ram, (hit q).card ≤ N / (2 * q) + 1)
    (hsm : ∀ q ∈ Q_small, (hit q).card ≤ 2 * (N / (2 * q) + 1))
    (hlg : ∀ q ∈ Q_large, (hit q).card ≤ 2) :
    S.card ≤
      (∑ q ∈ Q_ram, (N / (2 * q) + 1)) +
      (∑ q ∈ Q_small, 2 * (N / (2 * q) + 1)) +
      2 * Q_large.card := by
  calc S.card
      ≤ ((Q_ram.biUnion hit) ∪ (Q_small.biUnion hit) ∪ (Q_large.biUnion hit)).card :=
          Finset.card_le_card hcov
    _ ≤ (Q_ram.biUnion hit).card + (Q_small.biUnion hit).card + (Q_large.biUnion hit).card := by
          have h1 := Finset.card_union_le ((Q_ram.biUnion hit) ∪ (Q_small.biUnion hit))
            (Q_large.biUnion hit)
          have h2 := Finset.card_union_le (Q_ram.biUnion hit) (Q_small.biUnion hit)
          omega
    _ ≤ (∑ q ∈ Q_ram, (hit q).card) + (∑ q ∈ Q_small, (hit q).card) +
          (∑ q ∈ Q_large, (hit q).card) := by
          have h1 := Finset.card_biUnion_le (s := Q_ram) (t := hit)
          have h2 := Finset.card_biUnion_le (s := Q_small) (t := hit)
          have h3 := Finset.card_biUnion_le (s := Q_large) (t := hit)
          omega
    _ ≤ (∑ q ∈ Q_ram, (N / (2 * q) + 1)) +
        (∑ q ∈ Q_small, 2 * (N / (2 * q) + 1)) +
        (∑ _q ∈ Q_large, 2) := by
          have h1 := Finset.sum_le_sum hram
          have h2 := Finset.sum_le_sum hsm
          have h3 := Finset.sum_le_sum hlg
          omega
    _ = (∑ q ∈ Q_ram, (N / (2 * q) + 1)) +
        (∑ q ∈ Q_small, 2 * (N / (2 * q) + 1)) +
        2 * Q_large.card := by
          simp [mul_comm]

/-- Two-class interval hit bound for `q ∣ P n k` (Wave 14):
whenever every `k ∈ [1, n / 2]` with `q ∣ P n k` lies in at most two residue classes `r₁, r₂`
mod `q` (`0 < q`), at most `2 * (n / (2 * q) + 1)` indices are hit. -/
theorem card_dvd_P_le_interval_bound {n q : ℕ} (hq : 0 < q)
    (hroots : ∃ r₁ r₂, ∀ k ∈ Finset.Icc 1 (n / 2), q ∣ P n k → k % q = r₁ ∨ k % q = r₂) :
    ((Finset.Icc 1 (n / 2)).filter fun k => q ∣ P n k).card ≤ 2 * (n / (2 * q) + 1) := by
  obtain ⟨r₁, r₂, hr⟩ := hroots
  have hsub : (Finset.Icc 1 (n / 2)).filter (fun k => q ∣ P n k) ⊆
      ((Finset.Icc 1 (n / 2)).filter fun k => k % q = r₁) ∪
      ((Finset.Icc 1 (n / 2)).filter fun k => k % q = r₂) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
    rcases hr k hk.1 hk.2 with h | h
    · exact Or.inl ⟨hk.1, h⟩
    · exact Or.inr ⟨hk.1, h⟩
  calc ((Finset.Icc 1 (n / 2)).filter fun k => q ∣ P n k).card
      ≤ (((Finset.Icc 1 (n / 2)).filter fun k => k % q = r₁) ∪
          ((Finset.Icc 1 (n / 2)).filter fun k => k % q = r₂)).card := Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 (n / 2)).filter fun k => k % q = r₁).card +
          ((Finset.Icc 1 (n / 2)).filter fun k => k % q = r₂).card := Finset.card_union_le _ _
    _ ≤ (n / 2 / q + 1) + (n / 2 / q + 1) :=
          Nat.add_le_add (card_Icc_mod_eq_le _ q r₁ hq) (card_Icc_mod_eq_le _ q r₂ hq)
    _ = 2 * (n / (2 * q) + 1) := by
          rw [Nat.div_div_eq_div_mul]; ring

/-- Exact conic point count over `ZMod q` (Wave 15): for any odd prime `q > 2` and `c ≠ 0`,
`#{(x, y) ∈ (ZMod q)² : x² - y² = c} = q - 1`. Applied to `x = N, y = r, c = -4`, this
quantifies the exact CRT conic freedom at each prime `q`. -/
theorem conic_mod_prime_card (q : ℕ) [Fact q.Prime] (hq : 2 < q)
    (c : ZMod q) (hc : c ≠ 0) :
    ((Finset.univ : Finset (ZMod q × ZMod q)).filter
      (fun p => p.1 ^ 2 - p.2 ^ 2 = c)).card = q - 1 := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    rw [show (2 : ZMod q) = ((2 : ℕ) : ZMod q) by norm_num, Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have hA : ((Finset.univ : Finset (ZMod q × ZMod q)).filter
      (fun p => p.1 ^ 2 - p.2 ^ 2 = c)).card =
      ((Finset.univ : Finset (ZMod q × ZMod q)).filter
        (fun p => p.1 * p.2 = c)).card := by
    refine Finset.card_bij (fun p _ => (p.1 - p.2, p.1 + p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← hp]; ring
    · intro p _ r _ h
      simp only [Prod.mk.injEq] at h
      ext
      · have : (2 : ZMod q) * p.1 = (2 : ZMod q) * r.1 := by linear_combination h.1 + h.2
        exact mul_left_cancel₀ h2 this
      · have : (2 : ZMod q) * p.2 = (2 : ZMod q) * r.2 := by linear_combination h.2 - h.1
        exact mul_left_cancel₀ h2 this
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨((p.1 + p.2) * (2 : ZMod q)⁻¹, (p.2 - p.1) * (2 : ZMod q)⁻¹), ?_, ?_⟩
      · have hxy :
          (((p.1 + p.2) * (2 : ZMod q)⁻¹ - (p.2 - p.1) * (2 : ZMod q)⁻¹) *
           ((p.1 + p.2) * (2 : ZMod q)⁻¹ + (p.2 - p.1) * (2 : ZMod q)⁻¹)) = p.1 * p.2 := by
          field_simp [h2]; ring
        have hsq :
          (((p.1 + p.2) * (2 : ZMod q)⁻¹) ^ 2 - ((p.2 - p.1) * (2 : ZMod q)⁻¹) ^ 2) =
            p.1 * p.2 := by
          rw [← hxy]; ring
        rw [hsq, hp]
      · ext <;> field_simp [h2] <;> ring
  rw [hA]
  have hB : ((Finset.univ : Finset (ZMod q × ZMod q)).filter
      (fun p => p.1 * p.2 = c)).card =
      ((Finset.univ : Finset (ZMod q)).filter (fun u => u ≠ 0)).card := by
    refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro h0
      exact hc (by rw [← hp, h0, zero_mul])
    · intro p hp r hr h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hr h
      have h0 : p.1 ≠ 0 := by intro h0; exact hc (by rw [← hp, h0, zero_mul])
      have hmul : p.1 * p.2 = p.1 * r.2 := by rw [hp, h, hr]
      exact Prod.ext h (mul_left_cancel₀ h0 hmul)
    · intro u hu
      refine ⟨(u, c * u⁻¹), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      calc u * (c * u⁻¹) = c * (u * u⁻¹) := by ring
        _ = c := by rw [mul_inv_cancel₀ hu, mul_one]
  rw [hB]
  have hset : (Finset.univ.filter (fun u : ZMod q => u ≠ 0)) = Finset.univ.erase 0 := by
    ext u; simp [Finset.mem_erase]
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]

open Classical in
/-- Window-cover survivor lower bound (Wave 15): if every block `[a + 1, a + W]` (`W > 0`)
contains a survivor avoiding `hit`, then `[1, N / 2]` contains at least `(N / 2) / W`
survivors. Applied to `Q_in ∪ Q_ram` with Jacobsthal bound `W`, this lower-bounds the
number of elements of `[1, ⌊N/2⌋]` that `Q_out` must cover. -/
theorem survivors_ge_div_of_window_cover (N W : ℕ) (_hW : 0 < W)
    (hit : ℕ → Prop)
    (hcover : ∀ a, ∃ k ∈ Finset.Icc (a + 1) (a + W), ¬ hit k) :
    (N / 2) / W ≤ ((Finset.Icc 1 (N / 2)).filter (fun k => ¬ hit k)).card := by
  let k : ℕ → ℕ := fun j => Classical.choose (hcover (j * W))
  have hk : ∀ j, k j ∈ Finset.Icc (j * W + 1) (j * W + W) ∧ ¬ hit (k j) :=
    fun j => Classical.choose_spec (hcover (j * W))
  let S := Finset.range ((N / 2) / W)
  have hmem : ∀ j ∈ S, k j ∈ (Finset.Icc 1 (N / 2)).filter (fun k => ¬ hit k) := by
    intro j hj
    simp only [S, Finset.mem_range] at hj
    obtain ⟨hkI, hnh⟩ := hk j
    simp only [Finset.mem_filter, Finset.mem_Icc] at hkI ⊢
    refine ⟨⟨by omega, ?_⟩, hnh⟩
    have h1 : j + 1 ≤ (N / 2) / W := Nat.succ_le_of_lt hj
    calc k j ≤ j * W + W := hkI.2
      _ = (j + 1) * W := by ring
      _ ≤ (N / 2) / W * W := Nat.mul_le_mul_right W h1
      _ ≤ N / 2 := Nat.div_mul_le_self _ _
  have hinj : Function.Injective k := by
    intro i j hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : (i + 1) * W ≤ j * W := Nat.mul_le_mul_right W (by omega)
      have hi := (hk i).1; have hj := (hk j).1
      simp only [Finset.mem_Icc] at hi hj
      rw [Nat.succ_mul] at h1
      omega
    · have h1 : (j + 1) * W ≤ i * W := Nat.mul_le_mul_right W (by omega)
      have hi := (hk i).1; have hj := (hk j).1
      simp only [Finset.mem_Icc] at hi hj
      rw [Nat.succ_mul] at h1
      omega
  have hsub : S.image k ⊆ (Finset.Icc 1 (N / 2)).filter (fun k => ¬ hit k) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact hmem j hj
  have hcard : (S.image k).card = S.card := Finset.card_image_of_injective S hinj
  have hle := Finset.card_le_card hsub
  rw [hcard] at hle
  simpa [S] using hle

/-- Every prime in `Q_out` is at least `7` (Wave 15): for `q ∈ {2, 3, 5}`, any divisor
`q ∣ P n k` must divide either `n` (`Q_in`) or `n ^ 2 + 4` (`Q_ram`). -/
theorem Q_out_prime_ge_seven {q n k : ℕ} (hq : q.Prime) (hk : k ≤ n)
    (hdvd : q ∣ P n k) (hnin : ¬ q ∣ n) (hnram : ¬ q ∣ n ^ 2 + 4) : 7 ≤ q := by
  by_contra hlt
  have hq235 : q = 2 ∨ q = 3 ∨ q = 5 := by
    have := hq.two_le
    interval_cases q
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exfalso; exact absurd hq (by decide)
    · exact Or.inr (Or.inr rfl)
    · exfalso; exact absurd hq (by decide)
  have hz : (k : ZMod q) * ((n : ZMod q) - (k : ZMod q)) + 1 = 0 := by
    have h0 : ((P n k : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (P n k) q).mpr hdvd
    unfold P at h0
    push_cast [Nat.cast_sub hk] at h0
    exact h0
  have hn0 : (n : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hd0 : (n : ZMod q) ^ 2 + 4 ≠ 0 := by
    intro h
    apply hnram
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact h
  rcases hq235 with rfl | rfl | rfl
  · have : ∀ a b : ZMod 2, b * (a - b) + 1 = 0 → a = 0 ∨ a ^ 2 + 4 = 0 := by decide
    exact (this (n : ZMod 2) (k : ZMod 2) hz).elim hn0 hd0
  · have : ∀ a b : ZMod 3, b * (a - b) + 1 = 0 → a = 0 ∨ a ^ 2 + 4 = 0 := by decide
    exact (this (n : ZMod 3) (k : ZMod 3) hz).elim hn0 hd0
  · have : ∀ a b : ZMod 5, b * (a - b) + 1 = 0 → a = 0 ∨ a ^ 2 + 4 = 0 := by decide
    exact (this (n : ZMod 5) (k : ZMod 5) hz).elim hn0 hd0

/-- Norm form of `a - b * ε` in `ℚ(√(N² + 4))` where `ε = (N + √(N² + 4)) / 2` (Wave 16). -/
def quadNorm (N a b : ℤ) : ℤ := a ^ 2 - a * b * N - b ^ 2

/-- Specialization to `b = 1` recovers `-P_N(a)` identically (Wave 16). -/
theorem quadNorm_one (N a : ℤ) : quadNorm N a 1 = -(a * (N - a) + 1) := by
  unfold quadNorm; ring

/-- Multiplication by the fundamental unit `ε` (`N(ε) = -1`) maps `(a, b) ↦ (-b, b*N - a)`
and negates the norm (Wave 16). -/
theorem quadNorm_step (N a b : ℤ) :
    quadNorm N (-b) (b * N - a) = -quadNorm N a b := by
  unfold quadNorm; ring

/-- Associate `b`-coefficient recurrence and gcd invariance (Wave 16, auditing W15 A1):
`b₂ = N * b₁ + b₀` and `gcd(b₀, b₁) = gcd(a₀, b₀)` (so always `1` for prime elements). -/
theorem quadNorm_b_recurrence_and_gcd (N a₀ b₀ : ℤ) :
    ((b₀ * N - a₀) * N - (-b₀) = N * (b₀ * N - a₀) + b₀) ∧
    Int.gcd b₀ (b₀ * N - a₀) = Int.gcd a₀ b₀ := by
  refine ⟨by ring, ?_⟩
  have h1 : b₀ * N - a₀ = -a₀ + b₀ * N := by ring
  rw [h1, Int.gcd_add_mul_left_right, Int.gcd_neg, Int.gcd_comm]

/-- Exact multiplicative survivor factor `N_n = n ∏_{p ∣ n} (1 - ν_p / p)` (Wave 16). -/
def survFactor (n : ℕ) : ℕ :=
  (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
    ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p - 1) * (p - 2)

private lemma one_le_survTwoPart (n : ℕ) :
    1 ≤ (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) := by
  split_ifs with h
  · exact Nat.one_le_pow _ _ (by norm_num)
  · exact le_rfl

private lemma one_le_survOddProd (n : ℕ) (S : Finset ℕ) (hS : S ⊆ n.primeFactors.erase 2) :
    1 ≤ ∏ q ∈ S, q ^ (n.factorization q - 1) * (q - 2) := by
  refine Finset.one_le_prod fun q hq => ?_
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase (hS hq))
  have hq2 : q ≠ 2 := Finset.ne_of_mem_erase (hS hq)
  have hb : 1 ≤ q - 2 := by have := hqp.two_le; omega
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ hqp.ne_zero) (by omega))

private lemma survFactor_split_odd (n p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    survFactor n = (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
      (p ^ (n.factorization p - 1) * (p - 2)) *
      ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ (n.factorization q - 1) * (q - 2) := by
  unfold survFactor
  have hmem : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hp⟩
  have hprod := (Finset.mul_prod_erase (n.primeFactors.erase 2)
    (fun q => q ^ (n.factorization q - 1) * (q - 2)) hmem).symm
  rw [hprod]; ring

private lemma survOdd_term_le_survFactor (n p : ℕ) (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    p ^ (n.factorization p - 1) * (p - 2) ≤ survFactor n := by
  rw [survFactor_split_odd n p hp hp2]
  have h1 := one_le_survTwoPart n
  have h2 := one_le_survOddProd n ((n.primeFactors.erase 2).erase p)
    (fun q hq => (Finset.mem_erase.mp hq).2)
  calc p ^ (n.factorization p - 1) * (p - 2)
      = 1 * (p ^ (n.factorization p - 1) * (p - 2)) * 1 := by ring
    _ ≤ (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
          (p ^ (n.factorization p - 1) * (p - 2)) *
          ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ (n.factorization q - 1) * (q - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) h2

/-- Unconditional prime and valuation bounds for `survFactor n ≤ 9` (Wave 16):
every prime dividing `n` is `≤ 11`, with `v₂ ≤ 4, v₃ ≤ 3, v₅ ≤ 1, v₇ ≤ 1, v₁₁ ≤ 1`. -/
theorem N_surv_dvd_factor_bounds (n : ℕ) (hn : survFactor n ≤ 9) :
    (∀ p ∈ n.primeFactors, p ≤ 11) ∧ n.factorization 2 ≤ 4 ∧
    n.factorization 3 ≤ 3 ∧ n.factorization 5 ≤ 1 ∧
    n.factorization 7 ≤ 1 ∧ n.factorization 11 ≤ 1 := by
  by_cases h0 : n = 0
  · subst h0; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hp2 : p = 2
    · omega
    · have hle := (survOdd_term_le_survFactor n p hp hp2).trans hn
      have hqp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have h1 : 1 ≤ p ^ (n.factorization p - 1) := Nat.one_le_pow _ _ hqp.pos
      have : p - 2 ≤ 9 := le_trans (by nlinarith) hle
      omega
  · by_cases h2 : 2 ∈ n.primeFactors
    · have hd2 : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2
      have hprod1 := one_le_survOddProd n (n.primeFactors.erase 2) (fun _ h => h)
      have hle : 2 ^ (n.factorization 2 - 1) ≤ 9 := by
        unfold survFactor at hn
        rw [ite_eq_left hd2] at hn
        exact le_trans (by
          calc 2 ^ (n.factorization 2 - 1) = 2 ^ (n.factorization 2 - 1) * 1 := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hprod1) hn
      by_contra hgt
      have hge : 4 ≤ n.factorization 2 - 1 := by omega
      have h16 : 2 ^ 4 ≤ 2 ^ (n.factorization 2 - 1) := Nat.pow_le_pow_right (by norm_num) hge
      omega
    · have hnd : ¬ 2 ∣ n := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, h0⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]; omega
  · by_cases h3 : 3 ∈ n.primeFactors
    · have hle := (survOdd_term_le_survFactor n 3 h3 (by norm_num)).trans hn
      by_contra hgt
      have hge : 3 ≤ n.factorization 3 - 1 := by omega
      have h27 : 3 ^ 3 ≤ 3 ^ (n.factorization 3 - 1) := Nat.pow_le_pow_right (by norm_num) hge
      omega
    · have hnd : ¬ 3 ∣ n := fun hd => h3 (Nat.mem_primeFactors.mpr ⟨by decide, hd, h0⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]; omega
  · by_cases h5 : 5 ∈ n.primeFactors
    · have hle := (survOdd_term_le_survFactor n 5 h5 (by norm_num)).trans hn
      by_contra hgt
      have hge : 1 ≤ n.factorization 5 - 1 := by omega
      have h5p : 5 ^ 1 ≤ 5 ^ (n.factorization 5 - 1) := Nat.pow_le_pow_right (by norm_num) hge
      omega
    · have hnd : ¬ 5 ∣ n := fun hd => h5 (Nat.mem_primeFactors.mpr ⟨by decide, hd, h0⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]; omega
  · by_cases h7 : 7 ∈ n.primeFactors
    · have hle := (survOdd_term_le_survFactor n 7 h7 (by norm_num)).trans hn
      by_contra hgt
      have hge : 1 ≤ n.factorization 7 - 1 := by omega
      have h7p : 7 ^ 1 ≤ 7 ^ (n.factorization 7 - 1) := Nat.pow_le_pow_right (by norm_num) hge
      omega
    · have hnd : ¬ 7 ∣ n := fun hd => h7 (Nat.mem_primeFactors.mpr ⟨by decide, hd, h0⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]; omega
  · by_cases h11 : 11 ∈ n.primeFactors
    · have hle := (survOdd_term_le_survFactor n 11 h11 (by norm_num)).trans hn
      by_contra hgt
      have hge : 1 ≤ n.factorization 11 - 1 := by omega
      have h11p : 11 ^ 1 ≤ 11 ^ (n.factorization 11 - 1) := Nat.pow_le_pow_right (by norm_num) hge
      omega
    · have hnd : ¬ 11 ∣ n := fun hd => h11 (Nat.mem_primeFactors.mpr ⟨by decide, hd, h0⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]; omega

/-- Unconditional upper bound `n ≤ 90` for all `n ≥ 1` with `survFactor n ≤ 9` (Wave 16):
combined with the 31-element classification of `n ≤ 90`, every additional zero of A109905
outside `{1, 6, 30, 54}` satisfies `survFactor N ≥ 10` (equivalently `|S(N)| ≥ 5`). -/
theorem survFactor_le_nine_imp_le_ninety (n : ℕ) (hn0 : 0 < n) (hn : survFactor n ≤ 9) :
    n ≤ 90 := by
  obtain ⟨hp_le, hv2, hv3, hv5, hv7, hv11⟩ := N_surv_dvd_factor_bounds n hn
  have hsub : n.primeFactors ⊆ {2, 3, 5, 7, 11} := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hle := hp_le p hp
    have hge := hprime.two_le
    interval_cases p
    · decide
    · decide
    · exfalso; exact absurd hprime (by decide)
    · decide
    · exfalso; exact absurd hprime (by decide)
    · decide
    · exfalso; exact absurd hprime (by decide)
    · exfalso; exact absurd hprime (by decide)
    · exfalso; exact absurd hprime (by decide)
    · decide
  have hn_eq : n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 *
      5 ^ n.factorization 5 * 7 ^ n.factorization 7 * 11 ^ n.factorization 11 := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsup : n.factorization.support = n.primeFactors := Nat.support_factorization n
    rw [Finsupp.prod, hsup] at hprod
    have hext : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
        ∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), p ^ n.factorization p := by
      refine Finset.prod_subset hsub fun p _ hp => ?_
      have h0 : n.factorization p = 0 := by
        rwa [← Finsupp.notMem_support_iff, hsup]
      simp [h0]
    rw [hext] at hprod
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton] at hprod
    linarith [hprod]
  have hodd_pair : ∀ p q : ℕ, p ∈ n.primeFactors → q ∈ n.primeFactors →
      p ≠ 2 → q ≠ 2 → p ≠ q → (p - 2) * (q - 2) ≤ 9 := by
    intro p q hp hq hp2 hq2 hpq
    rw [survFactor_split_odd n p hp hp2] at hn
    have hq_in : q ∈ (n.primeFactors.erase 2).erase p :=
      Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_erase.mpr ⟨hq2, hq⟩⟩
    have hrest := (Finset.mul_prod_erase ((n.primeFactors.erase 2).erase p)
      (fun r => r ^ (n.factorization r - 1) * (r - 2)) hq_in).symm
    rw [hrest] at hn
    have h1 := one_le_survTwoPart n
    have h2 := one_le_survOddProd n (((n.primeFactors.erase 2).erase p).erase q)
      (fun r hr => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2)
    have hpp : 1 ≤ p ^ (n.factorization p - 1) :=
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    have hqq : 1 ≤ q ^ (n.factorization q - 1) :=
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos
    exact le_trans (by
      calc (p - 2) * (q - 2)
          = 1 * (1 * (p - 2)) * ((1 * (q - 2)) * 1) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ hpp))
            (Nat.mul_le_mul (Nat.mul_le_mul_right _ hqq) h2)) hn
  have he57 : n.factorization 5 = 0 ∨ n.factorization 7 = 0 := by
    by_contra h; push Not at h
    have h5 : 5 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.1
    have h7 : 7 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.2
    have := hodd_pair 5 7 h5 h7 (by norm_num) (by norm_num) (by norm_num)
    omega
  have he511 : n.factorization 5 = 0 ∨ n.factorization 11 = 0 := by
    by_contra h; push Not at h
    have h5 : 5 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.1
    have h11 : 11 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.2
    have := hodd_pair 5 11 h5 h11 (by norm_num) (by norm_num) (by norm_num)
    omega
  have he711 : n.factorization 7 = 0 ∨ n.factorization 11 = 0 := by
    by_contra h; push Not at h
    have h7 : 7 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.1
    have h11 : 11 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.2
    have := hodd_pair 7 11 h7 h11 (by norm_num) (by norm_num) (by norm_num)
    omega
  have h23_le : ∀ {p : ℕ} (hp : p ∈ ({5, 7, 11} : Finset ℕ)),
      n.factorization p ≠ 0 →
      (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
        3 ^ (n.factorization 3 - 1) * (p - 2) ≤ 9 := by
    intro p hp hfp
    have hpm : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hfp
    have hp2 : p ≠ 2 := by fin_cases hp <;> norm_num
    have hpp : 1 ≤ p ^ (n.factorization p - 1) :=
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hpm).pos
    rw [survFactor_split_odd n p hpm hp2] at hn
    by_cases h3 : 3 ∈ n.primeFactors
    · have h3m : 3 ∈ (n.primeFactors.erase 2).erase p :=
        Finset.mem_erase.mpr ⟨by fin_cases hp <;> norm_num, Finset.mem_erase.mpr ⟨by norm_num, h3⟩⟩
      have hrest := (Finset.mul_prod_erase ((n.primeFactors.erase 2).erase p)
        (fun r => r ^ (n.factorization r - 1) * (r - 2)) h3m).symm
      rw [hrest] at hn
      have hrest1 := one_le_survOddProd n (((n.primeFactors.erase 2).erase p).erase 3)
        (fun r hr => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2)
      exact le_trans (by
        calc (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
                3 ^ (n.factorization 3 - 1) * (p - 2)
            = (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) * (1 * (p - 2)) *
                (3 ^ (n.factorization 3 - 1) * (3 - 2) * 1) := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpp))
              (Nat.mul_le_mul_left _ hrest1)) hn
    · have hnd3 : ¬ 3 ∣ n := fun hd => h3 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hn0.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd3]
      have hrest1 := one_le_survOddProd n ((n.primeFactors.erase 2).erase p)
        (fun r hr => (Finset.mem_erase.mp hr).2)
      simp only [Nat.zero_sub, pow_zero, mul_one]
      exact le_trans (by
        calc (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) * (p - 2)
            = (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) * (1 * (p - 2)) * 1 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpp)) hrest1) hn
  have h2_le_of_3 : (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
      3 ^ (n.factorization 3 - 1) ≤ 9 := by
    by_cases h3 : 3 ∈ n.primeFactors
    · rw [survFactor_split_odd n 3 h3 (by norm_num)] at hn
      have hrest1 := one_le_survOddProd n ((n.primeFactors.erase 2).erase 3)
        (fun r hr => (Finset.mem_erase.mp hr).2)
      exact le_trans (by
        calc (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) * 3 ^ (n.factorization 3 - 1)
            = (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
                (3 ^ (n.factorization 3 - 1) * (3 - 2)) * 1 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hrest1) hn
    · have hnd3 : ¬ 3 ∣ n := fun hd => h3 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hn0.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd3]
      unfold survFactor at hn
      have hrest1 := one_le_survOddProd n (n.primeFactors.erase 2) (fun _ h => h)
      simp only [Nat.zero_sub, pow_zero, mul_one]
      exact le_trans (by
        calc (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1)
            = (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) * 1 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hrest1) hn
  have h2_iff : 2 ∣ n ↔ n.factorization 2 ≠ 0 :=
    ⟨fun hd => by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0.ne'⟩,
     fun hne => Nat.dvd_of_mem_primeFactors (by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)⟩
  have hval_le : ∀ {p : ℕ}, p ∈ ({5, 7, 11} : Finset ℕ) → n.factorization p = 1 →
      (if n.factorization 2 ≠ 0 then 2 ^ (n.factorization 2 - 1) else 1) *
        3 ^ (n.factorization 3 - 1) * (p - 2) ≤ 9 := by
    intro p hp hfp
    have h := h23_le hp (by omega)
    simpa [h2_iff] using h
  have h23_nat : (if n.factorization 2 ≠ 0 then 2 ^ (n.factorization 2 - 1) else 1) *
      3 ^ (n.factorization 3 - 1) ≤ 9 := by simpa [h2_iff] using h2_le_of_3
  rw [hn_eq]
  have hcase : n.factorization 5 = 0 ∧ n.factorization 7 = 0 ∧ n.factorization 11 = 0 ∨
      n.factorization 5 = 1 ∧ n.factorization 7 = 0 ∧ n.factorization 11 = 0 ∨
      n.factorization 5 = 0 ∧ n.factorization 7 = 1 ∧ n.factorization 11 = 0 ∨
      n.factorization 5 = 0 ∧ n.factorization 7 = 0 ∧ n.factorization 11 = 1 := by
    omega
  have hbnd : ∀ (a b c : ℕ), a ≤ 4 → b ≤ 3 →
      (c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 9) →
      (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) * c ≤ 9 →
      2 ^ a * 3 ^ b * (if c = 1 then 1 else c + 2) ≤ 90 := by
    intro a b c ha hb hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      interval_cases a <;> interval_cases b <;> decide
  rcases hcase with ⟨e5, e7, e11⟩ | ⟨e5, e7, e11⟩ | ⟨e5, e7, e11⟩ | ⟨e5, e7, e11⟩
  · rw [e5, e7, e11]; simpa using hbnd _ _ 1 hv2 hv3 (Or.inl rfl) (by simpa using h23_nat)
  · rw [e5, e7, e11]
    have h5 := hval_le (p := 5) (by decide) e5
    simpa using hbnd _ _ 3 hv2 hv3 (Or.inr (Or.inl rfl)) (by simpa using h5)
  · rw [e5, e7, e11]
    have h7 := hval_le (p := 7) (by decide) e7
    simpa using hbnd _ _ 5 hv2 hv3 (Or.inr (Or.inr (Or.inl rfl))) (by simpa using h7)
  · rw [e5, e7, e11]
    have h11 := hval_le (p := 11) (by decide) e11
    simpa using hbnd _ _ 9 hv2 hv3 (Or.inr (Or.inr (Or.inr rfl))) (by simpa using h11)

/-- Exact 31-element classification of `n ≥ 1` with `survFactor n ≤ 9` (Wave 17). -/
theorem survFactor_le_nine_mem_finset (n : ℕ) (hn0 : 0 < n) (hn : survFactor n ≤ 9) :
    n ∈ ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18,
          20, 21, 22, 24, 27, 30, 33, 36, 42, 45, 48, 54, 60, 66, 90} : Finset ℕ) := by
  obtain ⟨hp_le, hv2, hv3, hv5, hv7, hv11⟩ := N_surv_dvd_factor_bounds n hn
  have hsub : n.primeFactors ⊆ {2, 3, 5, 7, 11} := by
    intro p hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hle := hp_le p hp
    have hge := hprime.two_le
    interval_cases p
    · decide
    · decide
    · exfalso; exact absurd hprime (by decide)
    · decide
    · exfalso; exact absurd hprime (by decide)
    · decide
    · exfalso; exact absurd hprime (by decide)
    · exfalso; exact absurd hprime (by decide)
    · exfalso; exact absurd hprime (by decide)
    · decide
  have hn_eq : n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 *
      5 ^ n.factorization 5 * 7 ^ n.factorization 7 * 11 ^ n.factorization 11 := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0.ne'
    have hsup : n.factorization.support = n.primeFactors := Nat.support_factorization n
    rw [Finsupp.prod, hsup] at hprod
    have hext : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
        ∏ p ∈ ({2, 3, 5, 7, 11} : Finset ℕ), p ^ n.factorization p := by
      refine Finset.prod_subset hsub fun p _ hp => ?_
      have h0 : n.factorization p = 0 := by rwa [← Finsupp.notMem_support_iff, hsup]
      simp [h0]
    rw [hext] at hprod
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton] at hprod
    linarith [hprod]
  have hodd_pair : ∀ p q : ℕ, p ∈ n.primeFactors → q ∈ n.primeFactors →
      p ≠ 2 → q ≠ 2 → p ≠ q → (p - 2) * (q - 2) ≤ 9 := by
    intro p q hp hq hp2 hq2 hpq
    rw [survFactor_split_odd n p hp hp2] at hn
    have hq_in : q ∈ (n.primeFactors.erase 2).erase p :=
      Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_erase.mpr ⟨hq2, hq⟩⟩
    have hrest := (Finset.mul_prod_erase ((n.primeFactors.erase 2).erase p)
      (fun r => r ^ (n.factorization r - 1) * (r - 2)) hq_in).symm
    rw [hrest] at hn
    have h1 := one_le_survTwoPart n
    have h2 := one_le_survOddProd n (((n.primeFactors.erase 2).erase p).erase q)
      (fun r hr => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2)
    have hpp : 1 ≤ p ^ (n.factorization p - 1) :=
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
    have hqq : 1 ≤ q ^ (n.factorization q - 1) :=
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hq).pos
    exact le_trans (by
      calc (p - 2) * (q - 2)
          = 1 * (1 * (p - 2)) * ((1 * (q - 2)) * 1) := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul h1 (Nat.mul_le_mul_right _ hpp))
            (Nat.mul_le_mul (Nat.mul_le_mul_right _ hqq) h2)) hn
  have h23_le : ∀ {p : ℕ} (hp : p ∈ ({5, 7, 11} : Finset ℕ)),
      n.factorization p ≠ 0 →
      (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
        3 ^ (n.factorization 3 - 1) * (p - 2) ≤ 9 := by
    intro p hp hfp
    have hpm : p ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hfp
    have hp2 : p ≠ 2 := by fin_cases hp <;> norm_num
    have hpp : 1 ≤ p ^ (n.factorization p - 1) :=
      Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hpm).pos
    rw [survFactor_split_odd n p hpm hp2] at hn
    by_cases h3 : 3 ∈ n.primeFactors
    · have h3m : 3 ∈ (n.primeFactors.erase 2).erase p :=
        Finset.mem_erase.mpr ⟨by fin_cases hp <;> norm_num, Finset.mem_erase.mpr ⟨by norm_num, h3⟩⟩
      have hrest := (Finset.mul_prod_erase ((n.primeFactors.erase 2).erase p)
        (fun r => r ^ (n.factorization r - 1) * (r - 2)) h3m).symm
      rw [hrest] at hn
      have hrest1 := one_le_survOddProd n (((n.primeFactors.erase 2).erase p).erase 3)
        (fun r hr => (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).2)
      exact le_trans (by
        calc (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
                3 ^ (n.factorization 3 - 1) * (p - 2)
            = (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) * (1 * (p - 2)) *
                (3 ^ (n.factorization 3 - 1) * (3 - 2) * 1) := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpp))
              (Nat.mul_le_mul_left _ hrest1)) hn
    · have hnd3 : ¬ 3 ∣ n := fun hd => h3 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hn0.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd3]
      have hrest1 := one_le_survOddProd n ((n.primeFactors.erase 2).erase p)
        (fun r hr => (Finset.mem_erase.mp hr).2)
      simp only [Nat.zero_sub, pow_zero, mul_one]
      exact le_trans (by
        calc (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) * (p - 2)
            = (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) * (1 * (p - 2)) * 1 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpp)) hrest1) hn
  have h2_le_of_3 : (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
      3 ^ (n.factorization 3 - 1) ≤ 9 := by
    by_cases h3 : 3 ∈ n.primeFactors
    · rw [survFactor_split_odd n 3 h3 (by norm_num)] at hn
      have hrest1 := one_le_survOddProd n ((n.primeFactors.erase 2).erase 3)
        (fun r hr => (Finset.mem_erase.mp hr).2)
      exact le_trans (by
        calc (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) * 3 ^ (n.factorization 3 - 1)
            = (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
                (3 ^ (n.factorization 3 - 1) * (3 - 2)) * 1 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hrest1) hn
    · have hnd3 : ¬ 3 ∣ n := fun hd => h3 (Nat.mem_primeFactors.mpr ⟨by decide, hd, hn0.ne'⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd3]
      unfold survFactor at hn
      have hrest1 := one_le_survOddProd n (n.primeFactors.erase 2) (fun _ h => h)
      simp only [Nat.zero_sub, pow_zero, mul_one]
      exact le_trans (by
        calc (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1)
            = (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) * 1 := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hrest1) hn
  have h2_iff : 2 ∣ n ↔ n.factorization 2 ≠ 0 :=
    ⟨fun hd => by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0.ne'⟩,
     fun hne => Nat.dvd_of_mem_primeFactors (by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne)⟩
  have he57 : n.factorization 5 = 0 ∨ n.factorization 7 = 0 := by
    by_contra h; push Not at h
    have := hodd_pair 5 7
      (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.1)
      (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.2)
      (by norm_num) (by norm_num) (by norm_num)
    omega
  have he511 : n.factorization 5 = 0 ∨ n.factorization 11 = 0 := by
    by_contra h; push Not at h
    have := hodd_pair 5 11
      (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.1)
      (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.2)
      (by norm_num) (by norm_num) (by norm_num)
    omega
  have he711 : n.factorization 7 = 0 ∨ n.factorization 11 = 0 := by
    by_contra h; push Not at h
    have := hodd_pair 7 11
      (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.1)
      (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact h.2)
      (by norm_num) (by norm_num) (by norm_num)
    omega
  have hmem : ∀ (a b c : ℕ), a ≤ 4 → b ≤ 3 →
      (c = 1 ∨ c = 3 ∨ c = 5 ∨ c = 9) →
      (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) * c ≤ 9 →
      2 ^ a * 3 ^ b * (if c = 1 then 1 else c + 2) ∈
        ({1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 18,
          20, 21, 22, 24, 27, 30, 33, 36, 42, 45, 48, 54, 60, 66, 90} : Finset ℕ) := by
    intro a b c ha hb hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      interval_cases a <;> interval_cases b <;> decide
  have hcase : n.factorization 5 = 0 ∧ n.factorization 7 = 0 ∧ n.factorization 11 = 0 ∨
      n.factorization 5 = 1 ∧ n.factorization 7 = 0 ∧ n.factorization 11 = 0 ∨
      n.factorization 5 = 0 ∧ n.factorization 7 = 1 ∧ n.factorization 11 = 0 ∨
      n.factorization 5 = 0 ∧ n.factorization 7 = 0 ∧ n.factorization 11 = 1 := by
    omega
  have h23_nat : (if n.factorization 2 ≠ 0 then 2 ^ (n.factorization 2 - 1) else 1) *
      3 ^ (n.factorization 3 - 1) ≤ 9 := by simpa [h2_iff] using h2_le_of_3
  have hval_le : ∀ {p : ℕ}, p ∈ ({5, 7, 11} : Finset ℕ) → n.factorization p = 1 →
      (if n.factorization 2 ≠ 0 then 2 ^ (n.factorization 2 - 1) else 1) *
        3 ^ (n.factorization 3 - 1) * (p - 2) ≤ 9 := by
    intro p hp hfp
    have h := h23_le hp (by omega)
    simpa [h2_iff] using h
  rw [hn_eq]
  rcases hcase with ⟨e5, e7, e11⟩ | ⟨e5, e7, e11⟩ | ⟨e5, e7, e11⟩ | ⟨e5, e7, e11⟩
  · rw [e5, e7, e11]; simpa using hmem _ _ 1 hv2 hv3 (Or.inl rfl) (by simpa using h23_nat)
  · rw [e5, e7, e11]
    have h5 := hval_le (p := 5) (by decide) e5
    simpa using hmem _ _ 3 hv2 hv3 (Or.inr (Or.inl rfl)) (by simpa using h5)
  · rw [e5, e7, e11]
    have h7 := hval_le (p := 7) (by decide) e7
    simpa using hmem _ _ 5 hv2 hv3 (Or.inr (Or.inr (Or.inl rfl))) (by simpa using h7)
  · rw [e5, e7, e11]
    have h11 := hval_le (p := 11) (by decide) e11
    simpa using hmem _ _ 9 hv2 hv3 (Or.inr (Or.inr (Or.inr rfl))) (by simpa using h11)

/-- First unconditional infinite-family elimination in Lean 4 (Wave 17):
every positive zero of A109905 outside `{1, 6, 30, 54}` satisfies `survFactor n ≥ 10`. -/
theorem no_zero_with_survFactor_le_nine {n : ℕ} (hn0 : 0 < n) (hz : a n = 0)
    (hnot : n ∉ ({1, 6, 30, 54} : Finset ℕ)) : 10 ≤ survFactor n := by
  by_contra hlt
  have hmem := survFactor_le_nine_mem_finset n hn0 (by omega)
  have hpos : ∀ {m k : ℕ}, 1 ≤ k → 2 * k ≤ m → (k * (m - k) + 1).Prime → a m ≠ 0 := by
    intro m k hk1 hk2 hp
    have : 0 < a m := (a_pos_iff m).mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hp⟩
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
  · exact hnot (by decide)
  · exact hpos (k := 1) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 1) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 1) (by omega) (by omega) (by norm_num) hz
  · exact hnot (by decide)
  · exact hpos (k := 1) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 3) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 1) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 4) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 3) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 9) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 3) (by omega) (by omega) (by norm_num) hz
  · exact hnot (by decide)
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 18) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 3) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 12) (by omega) (by omega) (by norm_num) hz
  · exact hnot (by decide)
  · exact hpos (k := 12) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 24) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 12) (by omega) (by omega) (by norm_num) hz

/-- Parity characterization of `survFactor n` (Wave 18):
for every `n > 0`, `survFactor n` is even iff `4 ∣ n` (since every odd prime `p ≥ 3`
contributes the odd integer `p^(v_p - 1) * (p - 2)`). -/
theorem survFactor_even_iff_four_dvd {n : ℕ} (hn0 : 0 < n) :
    Even (survFactor n) ↔ 4 ∣ n := by
  have hodd_prod : Odd (∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p - 1) * (p - 2)) := by
    refine Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hodd_p : Odd p := hprime.odd_of_ne_two hp2
    have hodd_sub : Odd (p - 2) := by
      rcases hodd_p with ⟨t, ht⟩
      have hp3 : 3 ≤ p := by have := hprime.two_le; omega
      exact ⟨t - 1, by omega⟩
    exact (hodd_p.pow).mul hodd_sub
  unfold survFactor
  rw [Nat.even_mul, eq_false (Nat.not_even_iff_odd.mpr hodd_prod), or_false]
  constructor
  · intro hev
    split_ifs at hev with h2
    · have hge1 : 1 ≤ n.factorization 2 - 1 := by
        by_contra hlt
        have h0 : n.factorization 2 - 1 = 0 := by omega
        rw [h0, pow_zero] at hev
        exact (by decide : ¬ Even 1) hev
      have hge2 : 2 ≤ n.factorization 2 := by omega
      have h4pow : (2 : ℕ) ^ 2 ∣ 2 ^ n.factorization 2 := Nat.pow_dvd_pow 2 hge2
      exact h4pow.trans (Nat.ordProj_dvd n 2)
    · exact ((by decide : ¬ Even 1) hev).elim
  · intro h4
    have h2 : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) h4
    rw [ite_eq_left h2]
    have hge2 : 2 ≤ n.factorization 2 := by
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn0.ne').mp
        (show (2 : ℕ) ^ 2 ∣ n from h4)
      exact this
    have hne : n.factorization 2 - 1 ≠ 0 := by omega
    exact even_iff_two_dvd.mpr (dvd_pow_self 2 hne)

/-- End-to-end unconditional lower bound on the half-interval survivor count (Wave 18):
every positive zero of A109905 outside `{1, 6, 30, 54}` has
`(survFactor n - 1 + 1_{4 ∣ n}) / 2 ≥ 5`. -/
theorem no_zero_with_surv_half_lt_five {n : ℕ} (hn0 : 0 < n) (hz : a n = 0)
    (hnot : n ∉ ({1, 6, 30, 54} : Finset ℕ)) :
    5 ≤ (survFactor n - 1 + if 4 ∣ n then 1 else 0) / 2 := by
  have hge10 : 10 ≤ survFactor n := no_zero_with_survFactor_le_nine hn0 hz hnot
  by_cases h4 : 4 ∣ n
  · rw [ite_eq_left h4]; omega
  · rw [ite_eq_right h4]
    have hodd : ¬ Even (survFactor n) := by
      rwa [survFactor_even_iff_four_dvd hn0]
    have hne10 : survFactor n ≠ 10 := by
      intro h10; apply hodd; rw [h10]; decide
    omega

/-- Primorial tightening of Horn I-bis (Wave 18):
for any `Q_in ⊆ N.primeFactors` and `Q_ram ⊆ (N ^ 2 + 4).primeFactors` (`N > 0`),
`(∏_{p ∈ Q_in} p) * (∏_{q ∈ Q_ram} q) ≤ N * (N ^ 2 + 4)`. -/
theorem primorial_horn_one_bis {N : ℕ} (hN : 0 < N) {Q_in Q_ram : Finset ℕ}
    (hin : Q_in ⊆ N.primeFactors) (hram : Q_ram ⊆ (N ^ 2 + 4).primeFactors) :
    (∏ p ∈ Q_in, p) * (∏ q ∈ Q_ram, q) ≤ N * (N ^ 2 + 4) := by
  have h1 : ∏ p ∈ Q_in, p ≤ N :=
    Nat.le_of_dvd hN (Finset.prod_dvd_prod_of_subset _ _ _ hin |>.trans
      (Nat.prod_primeFactors_dvd N))
  have h2 : ∏ q ∈ Q_ram, q ≤ N ^ 2 + 4 :=
    Nat.le_of_dvd (by omega) (Finset.prod_dvd_prod_of_subset _ _ _ hram |>.trans
      (Nat.prod_primeFactors_dvd (N ^ 2 + 4)))
  exact Nat.mul_le_mul h1 h2

private lemma card_filter_mod_mul_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ x y, x % a = y % a → (P x ↔ P y))
    (hQ : ∀ x y, x % b = y % b → (Q x ↔ Q y)) :
    ((Finset.range (a * b)).filter (fun k => P k ∧ Q k)).card =
      ((Finset.range a).filter P).card * ((Finset.range b).filter Q).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun k _ => (k % a, k % b)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hk ⊢
    exact ⟨⟨Nat.mod_lt _ ha, (hP k (k % a) (Nat.mod_mod k a).symm).mp hk.2.1⟩,
           ⟨Nat.mod_lt _ hb, (hQ k (k % b) (Nat.mod_mod k b).symm).mp hk.2.2⟩⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    simp only [Prod.mk.injEq] at heq
    have hmod_a : k₁ ≡ k₂ [MOD a] := heq.1
    have hmod_b : k₁ ≡ k₂ [MOD b] := heq.2
    have hmod_ab : k₁ ≡ k₂ [MOD a * b] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_a, hmod_b⟩
    exact hmod_ab.eq_of_lt_of_lt hk₁.1 hk₂.1
  · intro ⟨u, v⟩ huv
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at huv
    obtain ⟨⟨hu, hPu⟩, ⟨hv, hQv⟩⟩ := huv
    let x := Nat.chineseRemainder hcop u v
    have hlt : x.val < a * b := Nat.chineseRemainder_lt_mul hcop u v ha.ne' hb.ne'
    have hxa : x.val % a = u := by
      calc x.val % a = u % a := x.property.1
        _ = u := Nat.mod_eq_of_lt hu
    have hxb : x.val % b = v := by
      calc x.val % b = v % b := x.property.2
        _ = v := Nat.mod_eq_of_lt hv
    refine ⟨x.val, ?_, Prod.ext hxa hxb⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨hlt, (hP u x.val (by rw [Nat.mod_eq_of_lt hu, hxa])).mp hPu,
                (hQ v x.val (by rw [Nat.mod_eq_of_lt hv, hxb])).mp hQv⟩

private lemma card_filter_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (P : ℕ → Prop) [DecidablePred P] (hP : ∀ x y, x % p = y % p → (P x ↔ P y)) :
    ((Finset.range (p ^ e)).filter P).card = p ^ (e - 1) * ((Finset.range p).filter P).card := by
  have hpe : p ^ e = p ^ (e - 1) * p := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ]
  rw [← Finset.card_range (p ^ (e - 1)), ← Finset.card_product]
  refine Finset.card_bij (fun k _ => (k / p, k % p)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hk ⊢
    refine ⟨?_, Nat.mod_lt _ hp.pos, (hP k (k % p) (Nat.mod_mod k p).symm).mp hk.2⟩
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hpe]; exact hk.1)
  · intro k₁ _ k₂ _ heq
    simp only [Prod.mk.injEq] at heq
    have e1 := Nat.div_add_mod k₁ p
    have e2 := Nat.div_add_mod k₂ p
    rw [heq.1, heq.2] at e1
    omega
  · intro ⟨q, r⟩ hqr
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter] at hqr
    obtain ⟨hq, hr, hPr⟩ := hqr
    refine ⟨p * q + r, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, (hP r (p * q + r) (by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr])).mp hPr⟩
      have h1 : p * q + r < p * (q + 1) := by rw [mul_add, mul_one]; omega
      have h2 : p * (q + 1) ≤ p * p ^ (e - 1) := Nat.mul_le_mul_left p (by omega)
      rw [mul_comm p (p ^ (e - 1)), ← hpe] at h2
      omega
    · refine Prod.ext ?_ ?_
      · rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hr, add_zero]
      · rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma card_filter_mod_prime_ne {p : ℕ} (hp : p.Prime) :
    ((Finset.range p).filter (fun k => if p = 2 then Even k else k % p ≠ 1 ∧ k % p ≠ p - 1)).card =
      if p = 2 then 1 else p - 2 := by
  split_ifs with hp2
  · subst hp2
    decide
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have hset : ((Finset.range p).filter (fun k => k % p ≠ 1 ∧ k % p ≠ p - 1)) =
        ((Finset.range p).erase 1).erase (p - 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
      constructor
      · rintro ⟨hk, h1, h2⟩
        rw [Nat.mod_eq_of_lt hk] at h1 h2
        exact ⟨h2, h1, hk⟩
      · rintro ⟨h2, h1, hk⟩
        rw [Nat.mod_eq_of_lt hk]
        exact ⟨hk, h1, h2⟩
    rw [hset, Finset.card_erase_of_mem, Finset.card_erase_of_mem, Finset.card_range]
    · omega
    · simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_erase, Finset.mem_range]; omega

open Classical in
/-- Exact CRT equality `survFactor n = N_n` (Wave 19):
for every `n ≥ 1`, the multiplicative product `survFactor n` equals the exact count
of residues `k ∈ [0, n)` avoiding divisibility of `P n k` by every prime `p ∣ n`. -/
theorem survFactor_eq_card_survivors {n : ℕ} (hn : 1 ≤ n) :
    survFactor n =
      ((Finset.range n).filter fun k =>
        ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card := by
  let loc : ℕ → ℕ → Prop := fun p k =>
    if p = 2 then Even k else k % p ≠ 1 ∧ k % p ≠ p - 1
  have hloc_mod : ∀ p x y, p.Prime → x % p = y % p → (loc p x ↔ loc p y) := by
    intro p x y hp hxy
    simp only [loc]
    split_ifs with hp2
    · subst hp2; simp [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero, hxy]
    · rw [hxy]
  have hpred_iff : ∀ k ∈ Finset.range n,
      (∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k) ↔
      (∀ p ∈ n.primeFactors, loc p k) := by
    intro k hk
    have hkn : k ≤ n := le_of_lt (Finset.mem_range.mp hk)
    constructor
    · intro h p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hpl := Nat.le_of_dvd (by omega) hpd
      exact (not_dvd_P_iff_survivor_of_prime_dvd hpr hpd hkn).mp
        (h p (Finset.mem_Icc.mpr ⟨hpr.pos, hpl⟩) hpr hpd)
    · intro h p _ hpr hpd
      exact (not_dvd_P_iff_survivor_of_prime_dvd hpr hpd hkn).mpr
        (h p (Nat.mem_primeFactors.mpr ⟨hpr, hpd, by omega⟩))
  have hcard_eq :
      ((Finset.range n).filter fun k =>
        ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card =
      ((Finset.range n).filter fun k => ∀ p ∈ n.primeFactors, loc p k).card := by
    congr 1; ext k
    simp only [Finset.mem_filter]
    exact and_congr_right fun hk => hpred_iff k hk
  rw [hcard_eq]
  have hcrt : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ p ∣ n) →
      ((Finset.range (∏ p ∈ S, p ^ n.factorization p)).filter
        (fun k => ∀ p ∈ S, loc p k)).card =
      ∏ p ∈ S, (if p = 2 then 2 ^ (n.factorization 2 - 1)
                else p ^ (n.factorization p - 1) * (p - 2)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert q T hqT ih =>
      intro hS
      have ⟨hqpr, hqdvd⟩ := hS q (Finset.mem_insert_self q T)
      have hT : ∀ p ∈ T, p.Prime ∧ p ∣ n := fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hqe : 1 ≤ n.factorization q :=
        (Nat.Prime.dvd_iff_one_le_factorization hqpr (by omega)).mp hqdvd
      have hcop : Nat.Coprime (q ^ n.factorization q) (∏ p ∈ T, p ^ n.factorization p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : q ≠ p := fun heq => hqT (heq ▸ hp)
        exact ((Nat.coprime_primes hqpr (hT p hp).1).mpr hne).pow _ _
      have ha_pos : 0 < q ^ n.factorization q := pow_pos hqpr.pos _
      have hb_pos : 0 < ∏ p ∈ T, p ^ n.factorization p :=
        Finset.prod_pos fun p hp => pow_pos (hT p hp).1.pos _
      rw [Finset.prod_insert hqT, Finset.prod_insert hqT]
      have hceq : ((Finset.range (q ^ n.factorization q * ∏ p ∈ T, p ^ n.factorization p)).filter
            (fun k => ∀ p ∈ insert q T, loc p k)) =
          ((Finset.range (q ^ n.factorization q * ∏ p ∈ T, p ^ n.factorization p)).filter
            (fun k => loc q k ∧ ∀ p ∈ T, loc p k)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
      rw [hceq]
      have hmodT : ∀ x y, x % (∏ p ∈ T, p ^ n.factorization p) =
          y % (∏ p ∈ T, p ^ n.factorization p) →
          ((∀ p ∈ T, loc p x) ↔ (∀ p ∈ T, loc p y)) := by
        intro x y hxy
        refine forall₂_congr fun p hp => ?_
        have ⟨hpr, hpd⟩ := hT p hp
        have hpe : 1 ≤ n.factorization p :=
          (Nat.Prime.dvd_iff_one_le_factorization hpr (by omega)).mp hpd
        have hpdvd : p ∣ ∏ r ∈ T, r ^ n.factorization r :=
          (dvd_pow_self p (by omega)).trans (Finset.dvd_prod_of_mem _ hp)
        refine hloc_mod p x y hpr ?_
        have h1 : x % p = (x % ∏ r ∈ T, r ^ n.factorization r) % p :=
          (Nat.mod_mod_of_dvd x hpdvd).symm
        have h2 : y % p = (y % ∏ r ∈ T, r ^ n.factorization r) % p :=
          (Nat.mod_mod_of_dvd y hpdvd).symm
        rw [h1, h2, hxy]
      have hmodq : ∀ x y, x % q ^ n.factorization q = y % q ^ n.factorization q →
          (loc q x ↔ loc q y) := by
        intro x y hxy
        refine hloc_mod q x y hqpr ?_
        have hqd : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
        rw [← Nat.mod_mod_of_dvd x hqd, ← Nat.mod_mod_of_dvd y hqd, hxy]
      rw [card_filter_mod_mul_coprime ha_pos hb_pos hcop _ _ hmodq hmodT, ih hT,
          card_filter_prime_pow hqpr hqe (loc q) (fun x y => hloc_mod q x y hqpr),
          card_filter_mod_prime_ne hqpr]
      split_ifs with hq2
      · subst hq2; ring
      · rfl
  have hprod_eq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have := Nat.prod_factorization_pow_eq_self (n := n) (by omega)
    rwa [Finsupp.prod, Nat.support_factorization] at this
  have hcrt_n := hcrt n.primeFactors fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩
  rw [hprod_eq] at hcrt_n
  rw [hcrt_n]
  unfold survFactor
  by_cases h2 : 2 ∈ n.primeFactors
  · have hd2 : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2
    rw [ite_eq_left hd2]
    have hsplit := (Finset.mul_prod_erase n.primeFactors
      (fun p => if p = 2 then 2 ^ (n.factorization 2 - 1)
                else p ^ (n.factorization p - 1) * (p - 2)) h2).symm
    rw [hsplit, ite_eq_left rfl]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [ite_eq_right (Finset.ne_of_mem_erase hp)]
  · have hnd2 : ¬ 2 ∣ n := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, by omega⟩)
    rw [ite_eq_right hnd2, one_mul, Finset.erase_eq_of_notMem h2]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
    rw [ite_eq_right hp2]

open Classical in
/-- Complete end-to-end unconditional lower bound on the actual survivor set `S(n)` (Wave 19):
for every positive zero `n` of A109905 outside `{1, 6, 30, 54}`, `5 ≤ |S(n)|`. -/
theorem no_zero_with_card_S_lt_five {n : ℕ} (hn0 : 0 < n) (hz : a n = 0)
    (hnot : n ∉ ({1, 6, 30, 54} : Finset ℕ)) :
    5 ≤ ((Finset.Icc 1 (n / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have : n = 1 := by omega
    subst this; exact hnot (by decide)
  have hsym := surv_half_card_eq hn2
  rw [← survFactor_eq_card_survivors hn0] at hsym
  have hge := no_zero_with_surv_half_lt_five hn0 hz hnot
  omega

/-- Universal ramification at `q = 5` for the `N = 2 * 3^(2t+1)` family (Wave 19):
generalizes `N = 6` (`t = 0`) and `N = 54` (`t = 1`). -/
theorem two_mul_three_pow_odd_ram_five (t : ℕ) :
    5 ∣ (2 * 3 ^ (2 * t + 1)) ^ 2 + 4 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h9 : ((9 : ZMod 5)) = -1 := by decide
  have h1 : (3 : ZMod 5) ^ (2 * t + 1) = (3 : ZMod 5) * (-1 : ZMod 5) ^ t := by
    rw [pow_succ, pow_mul, show (3 : ZMod 5) ^ 2 = (9 : ZMod 5) by norm_num, h9]; ring
  rw [mul_pow, h1]
  have h2 : ((3 : ZMod 5) * (-1 : ZMod 5) ^ t) ^ 2 = (9 : ZMod 5) * ((-1 : ZMod 5) ^ 2) ^ t := by
    rw [mul_pow, ← pow_mul, mul_comm t 2, pow_mul]; ring
  rw [h2, h9]; norm_num

/-- Universal ramification at `q = 73` for `N = 2 * 3^(6t+3)` (`t ≡ 1 mod 3`, incl. `N = 54`,
Wave 19). -/
theorem two_mul_three_pow_six_add_three_ram_seventy_three (t : ℕ) :
    73 ∣ (2 * 3 ^ (6 * t + 3)) ^ 2 + 4 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h729 : ((3 : ZMod 73)) ^ 6 = -1 := by decide
  have h1 : (3 : ZMod 73) ^ (6 * t + 3) = (-1 : ZMod 73) ^ t * (3 : ZMod 73) ^ 3 := by
    rw [pow_add, pow_mul, h729]
  rw [mul_pow, h1, mul_pow, ← pow_mul, mul_comm t 2, pow_mul]
  have hm1 : (-1 : ZMod 73) ^ 2 = 1 := by norm_num
  rw [hm1, one_pow, one_mul]
  decide

/-- Exact residue class mod `5` killed by `5 ∈ Q_ram` on `S(2 * 3^(2t+1))` (Wave 19). -/
theorem two_mul_three_pow_odd_ram_five_j (t j : ℕ) (hj : j ≤ 3 ^ (2 * t)) :
    5 ∣ P (2 * 3 ^ (2 * t + 1)) (6 * j) ↔ j % 5 = (3 * 3 ^ (2 * t)) % 5 := by
  have hmod : (j % 5 = (3 * 3 ^ (2 * t)) % 5) ↔ (j : ZMod 5) = ((3 * 3 ^ (2 * t) : ℕ) : ZMod 5) :=
    (ZMod.natCast_eq_natCast_iff j (3 * 3 ^ (2 * t)) 5).symm
  rw [← ZMod.natCast_eq_zero_iff, hmod]
  unfold P
  have h6j : 6 * j ≤ 2 * 3 ^ (2 * t + 1) := by
    rw [pow_succ]; linarith
  push_cast [Nat.cast_sub h6j]
  have hcast : (2 * (3 : ZMod 5) ^ (2 * t + 1) - 6 * (j : ZMod 5)) =
      6 * ((3 : ZMod 5) ^ (2 * t) - (j : ZMod 5)) := by
    rw [pow_succ]; ring
  rw [hcast]
  have h36 : (6 : ZMod 5) * (6 : ZMod 5) = 1 := by decide
  have hsq : (6 : ZMod 5) * (j : ZMod 5) * (6 * ((3 : ZMod 5) ^ (2 * t) - (j : ZMod 5))) + 1 =
      (j : ZMod 5) * ((3 : ZMod 5) ^ (2 * t) - (j : ZMod 5)) + 1 := by
    calc _ = (6 * 6 : ZMod 5) * ((j : ZMod 5) * ((3 : ZMod 5) ^ (2 * t) - (j : ZMod 5))) + 1 := by
          ring
      _ = _ := by rw [h36, one_mul]
  rw [hsq]
  have hpow : ((3 : ZMod 5) ^ (2 * t)) = 1 ∨ ((3 : ZMod 5) ^ (2 * t)) = -1 := by
    rw [pow_mul, show (3 : ZMod 5) ^ 2 = -1 by decide]
    exact neg_one_pow_eq_or (ZMod 5) t
  have hdec : ∀ x a : ZMod 5, (a = 1 ∨ a = -1) → (x * (a - x) + 1 = 0 ↔ x = 3 * a) := by decide
  rw [hdec (j : ZMod 5) ((3 : ZMod 5) ^ (2 * t)) hpow]

private lemma val_le_of_not_dvd {n p : ℕ} (hn0 : 0 < n) (hp : p.Prime)
    (hnp : p ∉ n.primeFactors) : n.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd fun hd =>
    hnp (Nat.mem_primeFactors.mpr ⟨hp, hd, hn0.ne'⟩)

/-- Unconditional prime and valuation bounds for `survFactor n ≤ 15` (Wave 20). -/
theorem N_surv_dvd_factor_bounds_fifteen (n : ℕ) (hn : survFactor n ≤ 15) :
    (∀ p ∈ n.primeFactors, p ≤ 17) ∧ n.factorization 2 ≤ 4 ∧
    n.factorization 3 ≤ 3 ∧ n.factorization 5 ≤ 2 ∧
    n.factorization 7 ≤ 1 ∧ n.factorization 11 ≤ 1 ∧
    n.factorization 13 ≤ 1 ∧ n.factorization 17 ≤ 1 := by
  by_cases h0 : n = 0
  · subst h0; simp
  have hn0 : 0 < n := Nat.pos_of_ne_zero h0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hp2 : p = 2
    · omega
    · have hle := (survOdd_term_le_survFactor n p hp hp2).trans hn
      have h1 : 1 ≤ p ^ (n.factorization p - 1) :=
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
      have : p - 2 ≤ 15 := le_trans (by nlinarith) hle
      omega
  · by_cases h2 : 2 ∈ n.primeFactors
    · have hd2 : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2
      have hprod1 := one_le_survOddProd n (n.primeFactors.erase 2) (fun _ h => h)
      have hle : 2 ^ (n.factorization 2 - 1) ≤ 15 := by
        unfold survFactor at hn; rw [ite_eq_left hd2] at hn
        exact le_trans (by
          calc 2 ^ (n.factorization 2 - 1) = 2 ^ (n.factorization 2 - 1) * 1 := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hprod1) hn
      by_contra hgt
      have h16 : 2 ^ 4 ≤ 2 ^ (n.factorization 2 - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [val_le_of_not_dvd hn0 Nat.prime_two h2]; omega
  · by_cases h3 : 3 ∈ n.primeFactors
    · have hle := (survOdd_term_le_survFactor n 3 h3 (by norm_num)).trans hn
      by_contra hgt
      have h27 : 3 ^ 3 ≤ 3 ^ (n.factorization 3 - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [val_le_of_not_dvd hn0 (by decide) h3]; omega
  · by_cases h5 : 5 ∈ n.primeFactors
    · have hle := (survOdd_term_le_survFactor n 5 h5 (by norm_num)).trans hn
      by_contra hgt
      have h25 : 5 ^ 2 ≤ 5 ^ (n.factorization 5 - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [val_le_of_not_dvd hn0 (by decide) h5]; omega
  · by_cases h7 : 7 ∈ n.primeFactors
    · have hle := (survOdd_term_le_survFactor n 7 h7 (by norm_num)).trans hn
      by_contra hgt
      have h7p : 7 ^ 1 ≤ 7 ^ (n.factorization 7 - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [val_le_of_not_dvd hn0 (by decide) h7]; omega
  · by_cases h11 : 11 ∈ n.primeFactors
    · have hle := (survOdd_term_le_survFactor n 11 h11 (by norm_num)).trans hn
      by_contra hgt
      have hp : 11 ^ 1 ≤ 11 ^ (n.factorization 11 - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [val_le_of_not_dvd hn0 (by decide) h11]; omega
  · by_cases h13 : 13 ∈ n.primeFactors
    · have hle := (survOdd_term_le_survFactor n 13 h13 (by norm_num)).trans hn
      by_contra hgt
      have hp : 13 ^ 1 ≤ 13 ^ (n.factorization 13 - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [val_le_of_not_dvd hn0 (by decide) h13]; omega
  · by_cases h17 : 17 ∈ n.primeFactors
    · have hle := (survOdd_term_le_survFactor n 17 h17 (by norm_num)).trans hn
      by_contra hgt
      have hp : 17 ^ 1 ≤ 17 ^ (n.factorization 17 - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [val_le_of_not_dvd hn0 (by decide) h17]; omega

private lemma surv_sf_low (a b c : ℕ) (ha : a ≤ 4) (hb : b ≤ 3) (hc : c ≤ 2)
    (h10 : 10 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
                (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1))
    (h15 : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
           (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) ≤ 15) :
    2 ^ a * 3 ^ b * 5 ^ c ∈ ({25, 40, 50, 72, 75, 120, 150} : Finset ℕ) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> revert h10 h15 <;> decide

private lemma surv_sf_d1 (a b c : ℕ) (ha : a ≤ 4) (hb : b ≤ 3) (hc : c ≤ 2)
    (h10 : 10 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
                (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) * 5)
    (h15 : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
           (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) * 5 ≤ 15) :
    2 ^ a * 3 ^ b * 5 ^ c * 7 ∈ ({28, 35, 63, 70, 84, 105, 126, 210} : Finset ℕ) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> revert h10 h15 <;> decide

private lemma surv_sf_f1 (a b c : ℕ) (ha : a ≤ 4) (hb : b ≤ 3) (hc : c ≤ 2)
    (h15 : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
           (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) * 11 ≤ 15) :
    2 ^ a * 3 ^ b * 5 ^ c * 13 ∈ ({13, 26, 39, 78} : Finset ℕ) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> revert h15 <;> decide

private lemma surv_sf_g1 (a b c : ℕ) (ha : a ≤ 4) (hb : b ≤ 3) (hc : c ≤ 2)
    (h15 : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
           (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) * 15 ≤ 15) :
    2 ^ a * 3 ^ b * 5 ^ c * 17 ∈ ({17, 34, 51, 102} : Finset ℕ) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> revert h15 <;> decide

private lemma surv_sf_combo (a b c d e f g : ℕ)
    (ha : a ≤ 4) (hb : b ≤ 3) (hc : c ≤ 2) (hd : d ≤ 1) (he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1)
    (h10 : 10 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
                (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) *
                (if d ≠ 0 then 7 ^ (d - 1) * 5 else 1) *
                (if e ≠ 0 then 11 ^ (e - 1) * 9 else 1) *
                (if f ≠ 0 then 13 ^ (f - 1) * 11 else 1) *
                (if g ≠ 0 then 17 ^ (g - 1) * 15 else 1))
    (h15 : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
           (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) *
           (if d ≠ 0 then 7 ^ (d - 1) * 5 else 1) *
           (if e ≠ 0 then 11 ^ (e - 1) * 9 else 1) *
           (if f ≠ 0 then 13 ^ (f - 1) * 11 else 1) *
           (if g ≠ 0 then 17 ^ (g - 1) * 15 else 1) ≤ 15) :
    2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g ∈
      ({13, 17, 25, 26, 28, 34, 35, 39, 40, 50, 51, 63, 70, 72, 75, 78, 84,
        102, 105, 120, 126, 150, 210} : Finset ℕ) := by
  have h1p : ∀ x : ℕ, 1 ≤ (if x ≠ 0 then 2 ^ (x - 1) else 1) := fun x => by
    split_ifs <;> [exact Nat.one_le_pow _ _ (by norm_num); exact le_rfl]
  have h2p : 1 ≤ 3 ^ (b - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h3p : ∀ x : ℕ, 1 ≤ (if x ≠ 0 then 5 ^ (x - 1) * 3 else 1) := fun x => by
    split_ifs <;> [exact Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num); exact le_rfl]
  have h4p : ∀ x : ℕ, 1 ≤ (if x ≠ 0 then 7 ^ (x - 1) * 5 else 1) := fun x => by
    split_ifs <;> [exact Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num); exact le_rfl]
  have h5p : ∀ x : ℕ, 1 ≤ (if x ≠ 0 then 11 ^ (x - 1) * 9 else 1) := fun x => by
    split_ifs <;> [exact Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num); exact le_rfl]
  have h6p : ∀ x : ℕ, 1 ≤ (if x ≠ 0 then 13 ^ (x - 1) * 11 else 1) := fun x => by
    split_ifs <;> [exact Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num); exact le_rfl]
  have h7p : ∀ x : ℕ, 1 ≤ (if x ≠ 0 then 17 ^ (x - 1) * 15 else 1) := fun x => by
    split_ifs <;> [exact Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num); exact le_rfl]
  have hsplit : (d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0) ∨
      (d = 1 ∧ e = 0 ∧ f = 0 ∧ g = 0) ∨
      (d = 0 ∧ e = 1 ∧ f = 0 ∧ g = 0) ∨
      (d = 0 ∧ e = 0 ∧ f = 1 ∧ g = 0) ∨
      (d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 1) := by
    by_contra h
    have hge2 : (d = 1 ∧ e = 1) ∨ (d = 1 ∧ f = 1) ∨ (d = 1 ∧ g = 1) ∨
        (e = 1 ∧ f = 1) ∨ (e = 1 ∧ g = 1) ∨ (f = 1 ∧ g = 1) := by omega
    have hA := h1p a; have hC := h3p c; have hD := h4p d
    have hE := h5p e; have hF := h6p f; have hG := h7p g
    have hprod_ge : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ x * y := fun _ _ hx hy => Nat.mul_le_mul hx hy
    have hp12 : 1 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) := hprod_ge _ _ hA h2p
    have hp123 := hprod_ge _ _ hp12 hC
    have hmul7 : ∀ {x1 x2 x3 x4 x5 x6 x7 y1 y2 y3 y4 y5 y6 y7 : ℕ},
        y1 ≤ x1 → y2 ≤ x2 → y3 ≤ x3 → y4 ≤ x4 → y5 ≤ x5 → y6 ≤ x6 → y7 ≤ x7 →
        y1 * y2 * y3 * y4 * y5 * y6 * y7 ≤ x1 * x2 * x3 * x4 * x5 * x6 * x7 :=
      fun h1 h2 h3 h4 h5 h6 h7 =>
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5) h6) h7
    have h5d : 5 ≤ (if (1 : ℕ) ≠ 0 then 7 ^ (1 - 1) * 5 else 1) := by decide
    have h9e : 9 ≤ (if (1 : ℕ) ≠ 0 then 11 ^ (1 - 1) * 9 else 1) := by decide
    have h11f : 11 ≤ (if (1 : ℕ) ≠ 0 then 13 ^ (1 - 1) * 11 else 1) := by decide
    have h15g : 15 ≤ (if (1 : ℕ) ≠ 0 then 17 ^ (1 - 1) * 15 else 1) := by decide
    rcases hge2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have := hmul7 hA h2p hC h5d h9e hF hG; omega
    · have := hmul7 hA h2p hC h5d hE h11f hG; omega
    · have := hmul7 hA h2p hC h5d hE hF h15g; omega
    · have := hmul7 hA h2p hC hD h9e h11f hG; omega
    · have := hmul7 hA h2p hC hD h9e hF h15g; omega
    · have := hmul7 hA h2p hC hD hE h11f h15g; omega
  rcases hsplit with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · have h10' : 10 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) := by
      simp only [ne_eq, not_true_eq_false, ite_false, mul_one] at h10; exact h10
    have h15' : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) ≤ 15 := by
      simp only [ne_eq, not_true_eq_false, ite_false, mul_one] at h15; exact h15
    have hm := surv_sf_low a b c ha hb hc h10' h15'
    simp only [pow_zero, mul_one]
    exact Finset.mem_of_subset (by decide : ({25, 40, 50, 72, 75, 120, 150} : Finset ℕ) ⊆ _) hm
  · have h10' : 10 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) * 5 := by
      simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
        Nat.sub_self, pow_zero, one_mul, mul_one] at h10; exact h10
    have h15' : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) * 5 ≤ 15 := by
      simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
        Nat.sub_self, pow_zero, one_mul, mul_one] at h15; exact h15
    have hm := surv_sf_d1 a b c ha hb hc h10' h15'
    simp only [pow_zero, pow_one, mul_one]
    exact Finset.mem_of_subset (by decide : ({28, 35, 63, 70, 84, 105, 126, 210} : Finset ℕ) ⊆ _) hm
  · have h10' : 10 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) * 9 := by
      simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
        Nat.sub_self, pow_zero, one_mul, mul_one] at h10; exact h10
    have h15' : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) * 9 ≤ 15 := by
      simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
        Nat.sub_self, pow_zero, one_mul, mul_one] at h15; exact h15
    omega
  · have h15' : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) * 11 ≤ 15 := by
      simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
        Nat.sub_self, pow_zero, one_mul, mul_one] at h15; exact h15
    have hm := surv_sf_f1 a b c ha hb hc h15'
    simp only [pow_zero, pow_one, mul_one]
    exact Finset.mem_of_subset (by decide : ({13, 26, 39, 78} : Finset ℕ) ⊆ _) hm
  · have h15' : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) * 15 ≤ 15 := by
      simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
        Nat.sub_self, pow_zero, one_mul, mul_one] at h15; exact h15
    have hm := surv_sf_g1 a b c ha hb hc h15'
    simp only [pow_zero, pow_one, mul_one]
    exact Finset.mem_of_subset (by decide : ({17, 34, 51, 102} : Finset ℕ) ⊆ _) hm

/-- Upgrading unconditional elimination to `survFactor n ≤ 15` (Wave 20):
every positive zero of A109905 outside `{1, 6, 30, 54}` satisfies `16 ≤ survFactor n`. -/
theorem no_zero_with_survFactor_le_fifteen {n : ℕ} (hn0 : 0 < n) (hz : a n = 0)
    (hnot : n ∉ ({1, 6, 30, 54} : Finset ℕ)) : 16 ≤ survFactor n := by
  by_contra hlt
  have h15 : survFactor n ≤ 15 := by omega
  have h10 : 10 ≤ survFactor n := no_zero_with_survFactor_le_nine hn0 hz hnot
  obtain ⟨hp_le, hv2, hv3, hv5, hv7, hv11, hv13, hv17⟩ := N_surv_dvd_factor_bounds_fifteen n h15
  have hsub : n.primeFactors ⊆ {2, 3, 5, 7, 11, 13, 17} := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hle := hp_le p hp
    have hge := hprime.two_le
    interval_cases p <;> first | decide | (exfalso; exact absurd hprime (by decide))
  have hsup : n.factorization.support = n.primeFactors := Nat.support_factorization n
  have hn_eq : n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 *
      5 ^ n.factorization 5 * 7 ^ n.factorization 7 *
      11 ^ n.factorization 11 * 13 ^ n.factorization 13 * 17 ^ n.factorization 17 := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0.ne'
    rw [Finsupp.prod, hsup] at hprod
    have hext : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ), p ^ n.factorization p := by
      refine Finset.prod_subset hsub fun p _ hp => ?_
      have h0 : n.factorization p = 0 := by rwa [← Finsupp.notMem_support_iff, hsup]
      simp [h0]
    rw [hext] at hprod
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton] at hprod
    linarith [hprod]
  have hsf_eq : survFactor n =
      (if n.factorization 2 ≠ 0 then 2 ^ (n.factorization 2 - 1) else 1) *
      3 ^ (n.factorization 3 - 1) *
      (if n.factorization 5 ≠ 0 then 5 ^ (n.factorization 5 - 1) * 3 else 1) *
      (if n.factorization 7 ≠ 0 then 7 ^ (n.factorization 7 - 1) * 5 else 1) *
      (if n.factorization 11 ≠ 0 then 11 ^ (n.factorization 11 - 1) * 9 else 1) *
      (if n.factorization 13 ≠ 0 then 13 ^ (n.factorization 13 - 1) * 11 else 1) *
      (if n.factorization 17 ≠ 0 then 17 ^ (n.factorization 17 - 1) * 15 else 1) := by
    unfold survFactor
    have h2_iff : 2 ∣ n ↔ n.factorization 2 ≠ 0 :=
      ⟨fun hd => by
        rw [← Finsupp.mem_support_iff, hsup]
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0.ne'⟩,
       fun hne => Nat.dvd_of_mem_primeFactors (by
        rw [← hsup, Finsupp.mem_support_iff]; exact hne)⟩
    have hodd_sub : n.primeFactors.erase 2 ⊆ {3, 5, 7, 11, 13, 17} := by
      intro p hp
      have hm := hsub (Finset.mem_of_mem_erase hp)
      have hne := Finset.ne_of_mem_erase hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      tauto
    have hext : ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p - 1) * (p - 2) =
        ∏ p ∈ ({3, 5, 7, 11, 13, 17} : Finset ℕ),
          (if n.factorization p ≠ 0 then p ^ (n.factorization p - 1) * (p - 2) else 1) := by
      rw [← Finset.prod_subset hodd_sub]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hne : n.factorization p ≠ 0 := by
          rw [← Finsupp.mem_support_iff, hsup]; exact Finset.mem_of_mem_erase hp
        rw [ite_eq_left hne]
      · intro p hp hnotp
        have hp2 : p ≠ 2 := by fin_cases hp <;> norm_num
        have h0 : n.factorization p = 0 := by
          by_contra hne
          exact hnotp (Finset.mem_erase.mpr
            ⟨hp2, by rw [← hsup, Finsupp.mem_support_iff]; exact hne⟩)
        rw [ite_eq_right (not_not.mpr h0)]
    rw [hext]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3term : (if n.factorization 3 ≠ 0 then 3 ^ (n.factorization 3 - 1) * (3 - 2) else 1) =
        3 ^ (n.factorization 3 - 1) := by
      split_ifs with h3
      · ring
      · push Not at h3; simp [h3]
    rw [h3term]; simp only [h2_iff]; ring
  rw [hsf_eq] at h10 h15
  have hmem := surv_sf_combo _ _ _ _ _ _ _ hv2 hv3 hv5 hv7 hv11 hv13 hv17 h10 h15
  rw [← hn_eq] at hmem
  have hpos : ∀ {m k : ℕ}, 1 ≤ k → 2 * k ≤ m → (k * (m - k) + 1).Prime → a m ≠ 0 := by
    intro m k hk1 hk2 hp
    have : 0 < a m := (a_pos_iff m).mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hp⟩
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpos (k := 1) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 1) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 4) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 10) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 3) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 8) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 3) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 12) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 30) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 3) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 12) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 42) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 12) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 12) (by omega) (by omega) (by norm_num) hz

open Classical in
/-- Unconditional lower bound `8 ≤ |S(n)|` for every positive zero outside `{1, 6, 30, 54}`
(Wave 20). -/
theorem no_zero_with_card_S_lt_eight {n : ℕ} (hn0 : 0 < n) (hz : a n = 0)
    (hnot : n ∉ ({1, 6, 30, 54} : Finset ℕ)) :
    8 ≤ ((Finset.Icc 1 (n / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have : n = 1 := by omega
    subst this; exact hnot (by decide)
  have hge16 : 16 ≤ survFactor n := no_zero_with_survFactor_le_fifteen hn0 hz hnot
  have hsym := surv_half_card_eq hn2
  rw [← survFactor_eq_card_survivors hn0] at hsym
  by_cases h4 : 4 ∣ n
  · rw [ite_eq_left h4] at hsym; omega
  · rw [ite_eq_right h4] at hsym
    have hodd : ¬ Even (survFactor n) := by rwa [survFactor_even_iff_four_dvd hn0]
    have hne16 : survFactor n ≠ 16 := fun h => hodd (by rw [h]; decide)
    omega

/-- Unconditional prime and valuation bounds for `survFactor n ≤ 23` (Wave 21). -/
theorem N_surv_dvd_factor_bounds_twentythree (n : ℕ) (hn : survFactor n ≤ 23) :
    (∀ p ∈ n.primeFactors, p ≤ 23) ∧ n.factorization 2 ≤ 5 ∧
    n.factorization 3 ≤ 3 ∧ n.factorization 5 ≤ 2 ∧
    n.factorization 7 ≤ 1 ∧ n.factorization 11 ≤ 1 ∧
    n.factorization 13 ≤ 1 ∧ n.factorization 17 ≤ 1 ∧
    n.factorization 19 ≤ 1 ∧ n.factorization 23 ≤ 1 := by
  by_cases h0 : n = 0
  · subst h0; simp
  have hn0 : 0 < n := Nat.pos_of_ne_zero h0
  have hodd_le : ∀ p, p.Prime → p ≠ 2 → ∀ e, p ∈ n.primeFactors →
      (p - 2) * p ^ (e - 1) > 23 → n.factorization p < e := by
    intro p hp hp2 e hmem hgt
    by_contra hge
    push Not at hge
    have hle := (survOdd_term_le_survFactor n p hmem hp2).trans hn
    have hp_ge : p ^ (e - 1) ≤ p ^ (n.factorization p - 1) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hmul : (p - 2) * p ^ (e - 1) ≤ p ^ (n.factorization p - 1) * (p - 2) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hp_ge
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hp2 : p = 2
    · omega
    · have hle := (survOdd_term_le_survFactor n p hp hp2).trans hn
      have h1 : 1 ≤ p ^ (n.factorization p - 1) :=
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
      have : p - 2 ≤ 23 := le_trans (by nlinarith) hle
      have hprime := Nat.prime_of_mem_primeFactors hp
      by_contra hgt
      have : p = 24 ∨ p = 25 := by omega
      rcases this with rfl | rfl <;> exact absurd hprime (by decide)
  · by_cases h2 : 2 ∈ n.primeFactors
    · have hd2 : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2
      have hprod1 := one_le_survOddProd n (n.primeFactors.erase 2) (fun _ h => h)
      have hle : 2 ^ (n.factorization 2 - 1) ≤ 23 := by
        unfold survFactor at hn; rw [ite_eq_left hd2] at hn
        exact le_trans (by
          calc 2 ^ (n.factorization 2 - 1) = 2 ^ (n.factorization 2 - 1) * 1 := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hprod1) hn
      by_contra hgt
      have h32 : 2 ^ 5 ≤ 2 ^ (n.factorization 2 - 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [val_le_of_not_dvd hn0 Nat.prime_two h2]; omega
  · by_cases h3 : 3 ∈ n.primeFactors
    · have := hodd_le 3 (by decide) (by norm_num) 4 h3 (by norm_num); omega
    · rw [val_le_of_not_dvd hn0 (by decide) h3]; omega
  · by_cases h5 : 5 ∈ n.primeFactors
    · have := hodd_le 5 (by decide) (by norm_num) 3 h5 (by norm_num); omega
    · rw [val_le_of_not_dvd hn0 (by decide) h5]; omega
  · by_cases h7 : 7 ∈ n.primeFactors
    · have := hodd_le 7 (by decide) (by norm_num) 2 h7 (by norm_num); omega
    · rw [val_le_of_not_dvd hn0 (by decide) h7]; omega
  · by_cases h11 : 11 ∈ n.primeFactors
    · have := hodd_le 11 (by decide) (by norm_num) 2 h11 (by norm_num); omega
    · rw [val_le_of_not_dvd hn0 (by decide) h11]; omega
  · by_cases h13 : 13 ∈ n.primeFactors
    · have := hodd_le 13 (by decide) (by norm_num) 2 h13 (by norm_num); omega
    · rw [val_le_of_not_dvd hn0 (by decide) h13]; omega
  · by_cases h17 : 17 ∈ n.primeFactors
    · have := hodd_le 17 (by decide) (by norm_num) 2 h17 (by norm_num); omega
    · rw [val_le_of_not_dvd hn0 (by decide) h17]; omega
  · by_cases h19 : 19 ∈ n.primeFactors
    · have := hodd_le 19 (by decide) (by norm_num) 2 h19 (by norm_num); omega
    · rw [val_le_of_not_dvd hn0 (by decide) h19]; omega
  · by_cases h23 : 23 ∈ n.primeFactors
    · have := hodd_le 23 (by decide) (by norm_num) 2 h23 (by norm_num); omega
    · rw [val_le_of_not_dvd hn0 (by decide) h23]; omega

private lemma surv23_low (a b c : ℕ) (ha : a ≤ 5) (hb : b ≤ 3) (hc : c ≤ 2)
    (h16 : 16 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
                (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1))
    (h23 : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
           (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) ≤ 23) :
    2 ^ a * 3 ^ b * 5 ^ c ∈ ({32, 96, 108, 180} : Finset ℕ) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> revert h16 h23 <;> decide

private lemma surv23_d1 (a b c : ℕ) (ha : a ≤ 5) (hb : b ≤ 3) (hc : c ≤ 2)
    (h16 : 16 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
                (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) * 5)
    (h23 : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
           (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) * 5 ≤ 23) :
    2 ^ a * 3 ^ b * 5 ^ c * 7 ∈ ({56, 168} : Finset ℕ) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> revert h16 h23 <;> decide

private lemma surv23_base_le_two (a b c : ℕ) (ha : a ≤ 5) (hb : b ≤ 3) (hc : c ≤ 2)
    (hle : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
           (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) ≤ 2) :
    2 ^ a * 3 ^ b * 5 ^ c ∈ ({1, 2, 3, 4, 6, 12} : Finset ℕ) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> revert hle <;> decide

private lemma surv23_base_le_one (a b c : ℕ) (ha : a ≤ 5) (hb : b ≤ 3) (hc : c ≤ 2)
    (hle : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
           (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) ≤ 1) :
    2 ^ a * 3 ^ b * 5 ^ c ∈ ({1, 2, 3, 6} : Finset ℕ) := by
  interval_cases a <;> interval_cases b <;> interval_cases c <;> revert hle <;> decide

private lemma surv23_combo (a b c d e f g h i : ℕ)
    (ha : a ≤ 5) (hb : b ≤ 3) (hc : c ≤ 2) (hd : d ≤ 1) (he : e ≤ 1)
    (hf : f ≤ 1) (hg : g ≤ 1) (hh : h ≤ 1) (hi : i ≤ 1)
    (h16 : 16 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
                (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) *
                (if d ≠ 0 then 7 ^ (d - 1) * 5 else 1) *
                (if e ≠ 0 then 11 ^ (e - 1) * 9 else 1) *
                (if f ≠ 0 then 13 ^ (f - 1) * 11 else 1) *
                (if g ≠ 0 then 17 ^ (g - 1) * 15 else 1) *
                (if h ≠ 0 then 19 ^ (h - 1) * 17 else 1) *
                (if i ≠ 0 then 23 ^ (i - 1) * 21 else 1))
    (h23 : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
           (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) *
           (if d ≠ 0 then 7 ^ (d - 1) * 5 else 1) *
           (if e ≠ 0 then 11 ^ (e - 1) * 9 else 1) *
           (if f ≠ 0 then 13 ^ (f - 1) * 11 else 1) *
           (if g ≠ 0 then 17 ^ (g - 1) * 15 else 1) *
           (if h ≠ 0 then 19 ^ (h - 1) * 17 else 1) *
           (if i ≠ 0 then 23 ^ (i - 1) * 21 else 1) ≤ 23) :
    2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d * 11 ^ e * 13 ^ f * 17 ^ g * 19 ^ h * 23 ^ i ∈
      ({19, 23, 32, 38, 44, 46, 52, 56, 57, 69, 96, 108, 114, 132, 138, 156, 168, 180} :
        Finset ℕ) := by
  have h1p : ∀ x : ℕ, 1 ≤ (if x ≠ 0 then 2 ^ (x - 1) else 1) := fun x => by
    split_ifs <;> [exact Nat.one_le_pow _ _ (by norm_num); exact le_rfl]
  have h2p : 1 ≤ 3 ^ (b - 1) := Nat.one_le_pow _ _ (by norm_num)
  have h3p : ∀ x : ℕ, 1 ≤ (if x ≠ 0 then 5 ^ (x - 1) * 3 else 1) := fun x => by
    split_ifs <;> [exact Nat.mul_pos (pow_pos (by norm_num) _) (by norm_num); exact le_rfl]
  have htail_ge : ∀ {k x : ℕ}, 1 ≤ k → 1 ≤ (if x ≠ 0 then k else 1) := by
    intro k x hk; split_ifs <;> omega
  have hsum_le1 : d + e + f + g + h + i ≤ 1 := by
    by_contra hgt
    have hD : (if d ≠ 0 then 7 ^ (d - 1) * 5 else 1) ≥ if d = 1 then 5 else 1 := by
      rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl <;> decide
    have hE : (if e ≠ 0 then 11 ^ (e - 1) * 9 else 1) ≥ if e = 1 then 9 else 1 := by
      rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> decide
    have hF : (if f ≠ 0 then 13 ^ (f - 1) * 11 else 1) ≥ if f = 1 then 11 else 1 := by
      rcases (show f = 0 ∨ f = 1 by omega) with rfl | rfl <;> decide
    have hG : (if g ≠ 0 then 17 ^ (g - 1) * 15 else 1) ≥ if g = 1 then 15 else 1 := by
      rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> decide
    have hH : (if h ≠ 0 then 19 ^ (h - 1) * 17 else 1) ≥ if h = 1 then 17 else 1 := by
      rcases (show h = 0 ∨ h = 1 by omega) with rfl | rfl <;> decide
    have hI : (if i ≠ 0 then 23 ^ (i - 1) * 21 else 1) ≥ if i = 1 then 21 else 1 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> decide
    have hprod_ge : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y → 1 ≤ x * y := fun _ _ hx hy => Nat.mul_le_mul hx hy
    have hbase : 1 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) :=
      hprod_ge _ _ (hprod_ge _ _ (h1p a) h2p) (h3p c)
    have htail : 45 ≤ (if d = 1 then 5 else 1) * (if e = 1 then 9 else 1) *
        (if f = 1 then 11 else 1) * (if g = 1 then 15 else 1) *
        (if h = 1 then 17 else 1) * (if i = 1 then 21 else 1) := by
      revert hgt; interval_cases d <;> interval_cases e <;> interval_cases f <;>
        interval_cases g <;> interval_cases h <;> interval_cases i <;> decide
    have hmul_tail := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul hD hE) hF) hG) hH) hI
    have hfull := Nat.mul_le_mul hbase (htail.trans hmul_tail)
    linarith
  have hcases : (d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0) ∨
      (d = 1 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0) ∨
      (d = 0 ∧ e = 1 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 0) ∨
      (d = 0 ∧ e = 0 ∧ f = 1 ∧ g = 0 ∧ h = 0 ∧ i = 0) ∨
      (d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 1 ∧ h = 0 ∧ i = 0) ∨
      (d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 1 ∧ i = 0) ∨
      (d = 0 ∧ e = 0 ∧ f = 0 ∧ g = 0 ∧ h = 0 ∧ i = 1) := by omega
  rcases hcases with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [ne_eq, not_true_eq_false, ite_false, mul_one, pow_zero] at h16 h23 ⊢
    exact Finset.mem_of_subset (by decide : ({32, 96, 108, 180} : Finset ℕ) ⊆ _)
      (surv23_low a b c ha hb hc h16 h23)
  · simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
      Nat.sub_self, pow_zero, pow_one, one_mul, mul_one] at h16 h23 ⊢
    exact Finset.mem_of_subset (by decide : ({56, 168} : Finset ℕ) ⊆ _)
      (surv23_d1 a b c ha hb hc h16 h23)
  · simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
      Nat.sub_self, pow_zero, pow_one, one_mul, mul_one] at h16 h23 ⊢
    have hle : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) ≤ 2 := by nlinarith
    have hm := surv23_base_le_two a b c ha hb hc hle
    have hge : 2 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) := by nlinarith
    have hm' : 2 ^ a * 3 ^ b * 5 ^ c ∈ ({4, 12} : Finset ℕ) := by
      have : 2 ^ a * 3 ^ b * 5 ^ c ≠ 1 ∧ 2 ^ a * 3 ^ b * 5 ^ c ≠ 2 ∧
          2 ^ a * 3 ^ b * 5 ^ c ≠ 3 ∧ 2 ^ a * 3 ^ b * 5 ^ c ≠ 6 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          (have : (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨
              (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0) := by
              interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
           rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
               ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
             norm_num at hge)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm' ⊢
    rcases hm' with hv | hv <;> rw [hv] <;> norm_num
  · simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
      Nat.sub_self, pow_zero, pow_one, one_mul, mul_one] at h16 h23 ⊢
    have hle : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) ≤ 2 := by nlinarith
    have hge : 2 ≤ (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) := by nlinarith
    have hm := surv23_base_le_two a b c ha hb hc hle
    have hm' : 2 ^ a * 3 ^ b * 5 ^ c ∈ ({4, 12} : Finset ℕ) := by
      have : 2 ^ a * 3 ^ b * 5 ^ c ≠ 1 ∧ 2 ^ a * 3 ^ b * 5 ^ c ≠ 2 ∧
          2 ^ a * 3 ^ b * 5 ^ c ≠ 3 ∧ 2 ^ a * 3 ^ b * 5 ^ c ≠ 6 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          (have : (a = 0 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨
              (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 1 ∧ b = 1 ∧ c = 0) := by
              interval_cases a <;> interval_cases b <;> interval_cases c <;> omega
           rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
               ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
             norm_num at hge)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢; tauto
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm' ⊢
    rcases hm' with hv | hv <;> rw [hv] <;> norm_num
  · simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
      Nat.sub_self, pow_zero, pow_one, one_mul, mul_one] at h16 h23 ⊢; omega
  · simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
      Nat.sub_self, pow_zero, pow_one, one_mul, mul_one] at h16 h23 ⊢
    have hle : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) ≤ 1 := by nlinarith
    have hm := surv23_base_le_one a b c ha hb hc hle
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with hv | hv | hv | hv <;> rw [hv] <;> norm_num
  · simp only [ne_eq, one_ne_zero, not_false_eq_true, not_true_eq_false, ite_true, ite_false,
      Nat.sub_self, pow_zero, pow_one, one_mul, mul_one] at h16 h23 ⊢
    have hle : (if a ≠ 0 then 2 ^ (a - 1) else 1) * 3 ^ (b - 1) *
        (if c ≠ 0 then 5 ^ (c - 1) * 3 else 1) ≤ 1 := by nlinarith
    have hm := surv23_base_le_one a b c ha hb hc hle
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with hv | hv | hv | hv <;> rw [hv] <;> norm_num

/-- Upgrading unconditional elimination to `survFactor n ≤ 23` (Wave 21):
every positive zero of A109905 outside `{1, 6, 30, 54}` satisfies `24 ≤ survFactor n`
(exact 72-element classification, `max n = 210`). -/
theorem no_zero_with_survFactor_le_twentythree {n : ℕ} (hn0 : 0 < n) (hz : a n = 0)
    (hnot : n ∉ ({1, 6, 30, 54} : Finset ℕ)) : 24 ≤ survFactor n := by
  by_contra hlt
  have h23 : survFactor n ≤ 23 := by omega
  have h16 : 16 ≤ survFactor n := no_zero_with_survFactor_le_fifteen hn0 hz hnot
  obtain ⟨hp_le, hv2, hv3, hv5, hv7, hv11, hv13, hv17, hv19, hv23⟩ :=
    N_surv_dvd_factor_bounds_twentythree n h23
  have hsub : n.primeFactors ⊆ {2, 3, 5, 7, 11, 13, 17, 19, 23} := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hle := hp_le p hp
    have hge := hprime.two_le
    interval_cases p <;> first | decide | (exfalso; exact absurd hprime (by decide))
  have hsup : n.factorization.support = n.primeFactors := Nat.support_factorization n
  have hn_eq : n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 *
      5 ^ n.factorization 5 * 7 ^ n.factorization 7 *
      11 ^ n.factorization 11 * 13 ^ n.factorization 13 *
      17 ^ n.factorization 17 * 19 ^ n.factorization 19 * 23 ^ n.factorization 23 := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0.ne'
    rw [Finsupp.prod, hsup] at hprod
    have hext : ∏ p ∈ n.primeFactors, p ^ n.factorization p =
        ∏ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), p ^ n.factorization p := by
      refine Finset.prod_subset hsub fun p _ hp => ?_
      have h0 : n.factorization p = 0 := by rwa [← Finsupp.notMem_support_iff, hsup]
      simp [h0]
    rw [hext] at hprod
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton] at hprod
    linarith [hprod]
  have hsf_eq : survFactor n =
      (if n.factorization 2 ≠ 0 then 2 ^ (n.factorization 2 - 1) else 1) *
      3 ^ (n.factorization 3 - 1) *
      (if n.factorization 5 ≠ 0 then 5 ^ (n.factorization 5 - 1) * 3 else 1) *
      (if n.factorization 7 ≠ 0 then 7 ^ (n.factorization 7 - 1) * 5 else 1) *
      (if n.factorization 11 ≠ 0 then 11 ^ (n.factorization 11 - 1) * 9 else 1) *
      (if n.factorization 13 ≠ 0 then 13 ^ (n.factorization 13 - 1) * 11 else 1) *
      (if n.factorization 17 ≠ 0 then 17 ^ (n.factorization 17 - 1) * 15 else 1) *
      (if n.factorization 19 ≠ 0 then 19 ^ (n.factorization 19 - 1) * 17 else 1) *
      (if n.factorization 23 ≠ 0 then 23 ^ (n.factorization 23 - 1) * 21 else 1) := by
    unfold survFactor
    have h2_iff : 2 ∣ n ↔ n.factorization 2 ≠ 0 :=
      ⟨fun hd => by
        rw [← Finsupp.mem_support_iff, hsup]
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0.ne'⟩,
       fun hne => Nat.dvd_of_mem_primeFactors (by
        rw [← hsup, Finsupp.mem_support_iff]; exact hne)⟩
    have hodd_sub : n.primeFactors.erase 2 ⊆ {3, 5, 7, 11, 13, 17, 19, 23} := by
      intro p hp
      have hm := hsub (Finset.mem_of_mem_erase hp)
      have hne := Finset.ne_of_mem_erase hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      tauto
    have hext : ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p - 1) * (p - 2) =
        ∏ p ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ),
          (if n.factorization p ≠ 0 then p ^ (n.factorization p - 1) * (p - 2) else 1) := by
      rw [← Finset.prod_subset hodd_sub]
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hne : n.factorization p ≠ 0 := by
          rw [← Finsupp.mem_support_iff, hsup]; exact Finset.mem_of_mem_erase hp
        rw [ite_eq_left hne]
      · intro p hp hnotp
        have hp2 : p ≠ 2 := by fin_cases hp <;> norm_num
        have h0 : n.factorization p = 0 := by
          by_contra hne
          exact hnotp (Finset.mem_erase.mpr
            ⟨hp2, by rw [← hsup, Finsupp.mem_support_iff]; exact hne⟩)
        rw [ite_eq_right (not_not.mpr h0)]
    rw [hext]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_singleton]
    have h3term : (if n.factorization 3 ≠ 0 then 3 ^ (n.factorization 3 - 1) * (3 - 2) else 1) =
        3 ^ (n.factorization 3 - 1) := by
      split_ifs with h3
      · ring
      · push Not at h3; simp [h3]
    rw [h3term]; simp only [h2_iff]; ring
  rw [hsf_eq] at h16 h23
  have hmem := surv23_combo _ _ _ _ _ _ _ _ _ hv2 hv3 hv5 hv7 hv11 hv13 hv17 hv19 hv23 h16 h23
  rw [← hn_eq] at hmem
  have hpos : ∀ {m k : ℕ}, 1 ≤ k → 2 * k ≤ m → (k * (m - k) + 1).Prime → a m ≠ 0 := by
    intro m k hk1 hk2 hp
    have : 0 < a m := (a_pos_iff m).mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hp⟩
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpos (k := 1) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 1) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 3) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 3) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 24) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 6) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 18) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 24) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 12) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 12) (by omega) (by omega) (by norm_num) hz

open Classical in
/-- Unconditional lower bound `12 ≤ |S(n)|` for every positive zero outside `{1, 6, 30, 54}`
(Wave 21). -/
theorem no_zero_with_card_S_lt_twelve {n : ℕ} (hn0 : 0 < n) (hz : a n = 0)
    (hnot : n ∉ ({1, 6, 30, 54} : Finset ℕ)) :
    12 ≤ ((Finset.Icc 1 (n / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have : n = 1 := by omega
    subst this; exact hnot (by decide)
  have hge24 : 24 ≤ survFactor n := no_zero_with_survFactor_le_twentythree hn0 hz hnot
  have hsym := surv_half_card_eq hn2
  rw [← survFactor_eq_card_survivors hn0] at hsym
  by_cases h4 : 4 ∣ n
  · rw [ite_eq_left h4] at hsym; omega
  · rw [ite_eq_right h4] at hsym
    have hodd : ¬ Even (survFactor n) := by rwa [survFactor_even_iff_four_dvd hn0]
    have hne24 : survFactor n ≠ 24 := fun h => hodd (by rw [h]; decide)
    omega

/-- Fundamental unit minimality in the order `O_N = ℤ[ω_N]` (Wave 22): for every `N ≥ 1`,
every positive solution `(u, v)` to `u^2 - (N^2 + 4) v^2 = ±4` with `v = 1` satisfies either
`(N = 1 ∧ u = 3)` (i.e., `φ^2` of norm `+1`) or `(u = N ∧ u^2 - (N^2 + 4) v^2 = -4)`
(i.e., `ω_N = (N + √(N^2 + 4))/2` of norm `-1`). Thus `ω_N` is the fundamental unit of `O_N`. -/
theorem omega_N_minimal_unit_int {N : ℕ} (hN : 1 ≤ N) {u v : ℤ}
    (hu : 0 < u) (hv : v = 1)
    (heq : u ^ 2 - ((N : ℤ) ^ 2 + 4) * v ^ 2 = 4 ∨
           u ^ 2 - ((N : ℤ) ^ 2 + 4) * v ^ 2 = -4) :
    (N = 1 ∧ u = 3) ∨ (u = (N : ℤ) ∧ u ^ 2 - ((N : ℤ) ^ 2 + 4) * v ^ 2 = -4) := by
  subst hv
  rcases heq with hp | hm
  · left
    have hsq : u ^ 2 = (N : ℤ) ^ 2 + 8 := by linarith
    by_cases h4 : 4 ≤ N
    · have hgt : (N : ℤ) ^ 2 < u ^ 2 := by linarith
      have hlt : u ^ 2 < ((N : ℤ) + 1) ^ 2 := by nlinarith
      have h1 : (N : ℤ) < u := by nlinarith
      have h2 : u < (N : ℤ) + 1 := by nlinarith
      omega
    · have hcases : N = 1 ∨ N = 2 ∨ N = 3 := by omega
      rcases hcases with rfl | rfl | rfl
      · refine ⟨rfl, ?_⟩; norm_num at hsq; nlinarith
      · exfalso
        norm_num at hsq
        have : u = 3 ∨ u ≤ 2 ∨ 4 ≤ u := by omega
        rcases this with rfl | hle | hge <;> nlinarith
      · exfalso
        norm_num at hsq
        have : u = 4 ∨ u ≤ 3 ∨ 5 ≤ u := by omega
        rcases this with rfl | hle | hge <;> nlinarith
  · right
    have hsq : u ^ 2 = (N : ℤ) ^ 2 := by linarith
    have huN : u = (N : ℤ) := by nlinarith
    exact ⟨huN, hm⟩

/-- Exact ramification residue characterization for `q ∈ {5, 13, 17, 29, 37}` (Wave 22). -/
theorem Q_ram_small_primes_iff (N : ℕ) :
    (5 ∣ N ^ 2 + 4 ↔ N % 5 = 1 ∨ N % 5 = 4) ∧
    (13 ∣ N ^ 2 + 4 ↔ N % 13 = 3 ∨ N % 13 = 10) ∧
    (17 ∣ N ^ 2 + 4 ↔ N % 17 = 8 ∨ N % 17 = 9) ∧
    (29 ∣ N ^ 2 + 4 ↔ N % 29 = 5 ∨ N % 29 = 24) ∧
    (37 ∣ N ^ 2 + 4 ↔ N % 37 = 12 ∨ N % 37 = 25) := by
  have hmod : ∀ q : ℕ, (q ∣ N ^ 2 + 4 ↔ ((N % q) ^ 2 + 4) % q = 0) := by
    intro q
    rw [Nat.dvd_iff_mod_eq_zero]
    simp [Nat.add_mod, Nat.pow_mod]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hmod 5]; have h := Nat.mod_lt N (by norm_num : 0 < 5)
    generalize N % 5 = r at h ⊢; interval_cases r <;> decide
  · rw [hmod 13]; have h := Nat.mod_lt N (by norm_num : 0 < 13)
    generalize N % 13 = r at h ⊢; interval_cases r <;> decide
  · rw [hmod 17]; have h := Nat.mod_lt N (by norm_num : 0 < 17)
    generalize N % 17 = r at h ⊢; interval_cases r <;> decide
  · rw [hmod 29]; have h := Nat.mod_lt N (by norm_num : 0 < 29)
    generalize N % 29 = r at h ⊢; interval_cases r <;> decide
  · rw [hmod 37]; have h := Nat.mod_lt N (by norm_num : 0 < 37)
    generalize N % 37 = r at h ⊢; interval_cases r <;> decide

/-- Universal ramification parity for `N = 2 * 3^b * 7^c` at `q = 5` (Wave 22):
`5 ∣ (2 * 3^b * 7^c)^2 + 4 ↔ Odd (b + c)`. -/
theorem two_mul_three_pow_mul_seven_pow_ram_five (b c : ℕ) :
    5 ∣ (2 * 3 ^ b * 7 ^ c) ^ 2 + 4 ↔ Odd (b + c) := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have h7 : (7 : ZMod 5) = -3 := by decide
  have h3sq : (3 : ZMod 5) ^ 2 = -1 := by decide
  have h2eq : (2 : ZMod 5) = -3 := by decide
  rw [h7, h2eq]
  have hbase : (-3 : ZMod 5) * (3 : ZMod 5) ^ b * (-3 : ZMod 5) ^ c =
      (-1 : ZMod 5) ^ (c + 1) * (3 : ZMod 5) ^ (b + c + 1) := by
    rw [neg_eq_neg_one_mul (3 : ZMod 5), mul_pow, pow_add, pow_succ, pow_succ]
    ring
  rw [hbase, mul_pow]
  have hm1sq : ((-1 : ZMod 5) ^ (c + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hm1sq, one_mul, ← pow_mul, mul_comm (b + c + 1) 2, pow_mul, h3sq]
  rcases Nat.even_or_odd (b + c) with hev | hod
  · obtain ⟨t, ht⟩ := hev
    rw [ht, show t + t + 1 = 2 * t + 1 by omega, pow_succ, pow_mul]
    have hne : ¬ Odd (t + t) := Nat.not_odd_iff_even.mpr ⟨t, rfl⟩
    simp only [hne, iff_false]
    norm_num
    decide
  · obtain ⟨t, ht⟩ := hod
    rw [ht, show 2 * t + 1 + 1 = 2 * (t + 1) by omega, pow_mul]
    have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩
    simp only [hodd, iff_true]
    norm_num
    decide

/-- Exact radical-lifting multiplicativity of `survFactor` (Wave 23):
for any `m, n ≥ 1` such that every prime factor of `m` divides `n`,
`survFactor (m * n) = m * survFactor n`. -/
theorem survFactor_mul_of_dvd_rad {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hdvd : ∀ p ∈ m.primeFactors, p ∣ n) :
    survFactor (m * n) = m * survFactor n := by
  have hm0 : m ≠ 0 := by omega
  have hn0 : n ≠ 0 := by omega
  have hsub : m.primeFactors ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hdvd p hp, hn0⟩
  have hpf : (m * n).primeFactors = n.primeFactors := by
    rw [Nat.primeFactors_mul hm0 hn0, Finset.union_eq_right.mpr hsub]
  have h2_iff : 2 ∣ m * n ↔ 2 ∣ n := by
    constructor
    · intro h
      rcases Nat.prime_two.dvd_mul.mp h with h2m | h2n
      · exact hdvd 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2m, hm0⟩)
      · exact h2n
    · intro h; exact dvd_mul_of_dvd_right h m
  have hfac : ∀ p, (m * n).factorization p = m.factorization p + n.factorization p := by
    intro p; exact congrArg (fun f => f p) (Nat.factorization_mul hm0 hn0)
  have hm_prod : ∏ p ∈ n.primeFactors, p ^ m.factorization p = m := by
    have hsup : m.factorization.support = m.primeFactors := Nat.support_factorization m
    have hext : ∏ p ∈ m.primeFactors, p ^ m.factorization p =
        ∏ p ∈ n.primeFactors, p ^ m.factorization p := by
      refine Finset.prod_subset hsub fun p _ hp => ?_
      have h0 : m.factorization p = 0 := by rwa [← Finsupp.notMem_support_iff, hsup]
      simp [h0]
    rw [← hext, ← hsup]
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hm0
  have h2_split : (if 2 ∣ m * n then 2 ^ ((m * n).factorization 2 - 1) else 1) =
      2 ^ m.factorization 2 * (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) := by
    by_cases h2n : 2 ∣ n
    · have h2mn : 2 ∣ m * n := h2_iff.mpr h2n
      rw [ite_eq_left h2mn, ite_eq_left h2n, hfac 2]
      have hpos : 1 ≤ n.factorization 2 := by
        have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
        rw [← Nat.support_factorization n, Finsupp.mem_support_iff] at hmem
        omega
      rw [show m.factorization 2 + n.factorization 2 - 1 =
            m.factorization 2 + (n.factorization 2 - 1) by omega, pow_add]
    · have h2mn : ¬ 2 ∣ m * n := fun h => h2n (h2_iff.mp h)
      rw [ite_eq_right h2mn, ite_eq_right h2n, mul_one]
      have h0 : m.factorization 2 = 0 := by
        by_contra hne
        have hmem : 2 ∈ m.primeFactors := by
          rw [← Nat.support_factorization m, Finsupp.mem_support_iff]; exact hne
        exact h2n (hdvd 2 hmem)
      simp [h0]
  have hodd_split :
      ∏ p ∈ n.primeFactors.erase 2, p ^ ((m * n).factorization p - 1) * (p - 2) =
      (∏ p ∈ n.primeFactors.erase 2, p ^ m.factorization p) *
        ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p - 1) * (p - 2) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hmem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
    have hpos : 1 ≤ n.factorization p := by
      rw [← Nat.support_factorization n, Finsupp.mem_support_iff] at hmem; omega
    rw [hfac p, show m.factorization p + n.factorization p - 1 =
          m.factorization p + (n.factorization p - 1) by omega, pow_add]
    ring
  have hm_split : 2 ^ m.factorization 2 *
      ∏ p ∈ n.primeFactors.erase 2, p ^ m.factorization p = m := by
    by_cases h2n : 2 ∈ n.primeFactors
    · rw [Finset.mul_prod_erase n.primeFactors (fun p => p ^ m.factorization p) h2n, hm_prod]
    · have h0 : m.factorization 2 = 0 := by
        by_contra hne
        have hmem : 2 ∈ m.primeFactors := by
          rw [← Nat.support_factorization m, Finsupp.mem_support_iff]; exact hne
        exact h2n (hsub hmem)
      rw [Finset.erase_eq_of_notMem h2n, h0, pow_zero, one_mul, hm_prod]
  unfold survFactor
  rw [hpf, h2_split, hodd_split]
  calc (2 ^ m.factorization 2 * (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1)) *
          ((∏ p ∈ n.primeFactors.erase 2, p ^ m.factorization p) *
            ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p - 1) * (p - 2))
      = (2 ^ m.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ m.factorization p) *
          ((if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
            ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p - 1) * (p - 2)) := by ring
    _ = m * ((if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
          ∏ p ∈ n.primeFactors.erase 2, p ^ (n.factorization p - 1) * (p - 2)) := by
        rw [hm_split]

open Classical in
/-- Exact `|S(n)|` radical-lifting formula (Wave 23): writing `r = rad n = ∏ p ∈ n.primeFactors, p`
and `q = n / r`, for all `n ≥ 2`:
- if `4 ∣ n`, then `|S(n)| = q * |S(r)| + q / 2`;
- if `¬ 4 ∣ n`, then `|S(n)| = q * |S(r)| + (q - 1) / 2`.
(Corrects W22 A2's `|S(54)| = 9 * |S(6)|` claim: `|S(54)| = 9 * 0 + 4 = 4`.) -/
theorem card_S_lift_of_rad {n : ℕ} (hn : 2 ≤ n) :
    let r := ∏ p ∈ n.primeFactors, p
    let q := n / r
    let S := fun m => ((Finset.Icc 1 (m / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 m, p.Prime → p ∣ m → ¬ p ∣ P m k).card
    (4 ∣ n → S n = q * S r + q / 2) ∧
    (¬ 4 ∣ n → S n = q * S r + (q - 1) / 2) := by
  intro r q S
  have hn0 : 0 < n := by omega
  have hr_dvd : r ∣ n := by
    change (∏ p ∈ n.primeFactors, p) ∣ n
    have hprod := Nat.prod_factorization_pow_eq_self hn0.ne'
    rw [Finsupp.prod, Nat.support_factorization n] at hprod
    conv_rhs => rw [← hprod]
    refine Finset.prod_dvd_prod_of_dvd (fun x : ℕ => x)
      (fun p => p ^ n.factorization p) fun p hp => ?_
    have hpos : 1 ≤ n.factorization p := by
      rw [← Nat.support_factorization n, Finsupp.mem_support_iff] at hp; omega
    exact ⟨p ^ (n.factorization p - 1), by
      rw [← pow_succ', show n.factorization p - 1 + 1 = n.factorization p by omega]⟩
  have hr_pos : 0 < r := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hr_ge2 : 2 ≤ r := by
    obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, hn0.ne'⟩
    have hle : p ≤ r := Nat.le_of_dvd hr_pos (Finset.dvd_prod_of_mem (fun x : ℕ => x) hmem)
    have := hp.1.two_le; omega
  have hqn : q * r = n := Nat.div_mul_cancel hr_dvd
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hn0 hr_dvd) hr_pos
  have hq_dvd_r : ∀ p ∈ q.primeFactors, p ∣ r := fun p hp => by
    have hpn : p ∣ n := by
      rw [← hqn]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors hp) r
    exact Finset.dvd_prod_of_mem (fun x : ℕ => x)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpn, hn0.ne'⟩)
  have hsf : survFactor n = q * survFactor r := by
    conv_lhs => rw [← hqn]
    exact survFactor_mul_of_dvd_rad hq_pos (by omega) hq_dvd_r
  have h4_not_r : ¬ 4 ∣ r := by
    intro h4r
    have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two, dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4r) hr_dvd, hn0.ne'⟩
    have hr_split : r = 2 * ∏ p ∈ n.primeFactors.erase 2, p :=
      (Finset.mul_prod_erase n.primeFactors (fun x : ℕ => x) h2_mem).symm
    rw [hr_split] at h4r
    have h2_prod : 2 ∣ ∏ p ∈ n.primeFactors.erase 2, p := by omega
    obtain ⟨p, hp, h2p⟩ := Prime.exists_mem_finset_dvd Nat.prime_two.prime h2_prod
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have hne := Finset.ne_of_mem_erase hp
    exact hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2p).symm
  have hSn := surv_half_card_eq hn
  have hSr := surv_half_card_eq hr_ge2
  rw [← survFactor_eq_card_survivors hn0] at hSn
  rw [← survFactor_eq_card_survivors (by omega : 0 < r)] at hSr
  rw [ite_eq_right h4_not_r] at hSr
  have hSr_odd : ¬ Even (survFactor r) := by rwa [survFactor_even_iff_four_dvd (by omega : 0 < r)]
  change (4 ∣ n → _ = q * _ + q / 2) ∧ (¬ 4 ∣ n → _ = q * _ + (q - 1) / 2)
  constructor
  · intro h4n
    rw [ite_eq_left h4n, hsf] at hSn
    have hq_even : 2 ∣ q := by
      by_contra hnq
      have hcop4 : Nat.Coprime 4 q := by
        simpa using (Nat.prime_two.coprime_iff_not_dvd.mpr hnq).pow_left 2
      exact h4_not_r (hcop4.dvd_of_dvd_mul_left (by rwa [hqn]))
    obtain ⟨t, ht⟩ := hq_even
    obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.mp hSr_odd
    rw [ht, hs] at hSn
    rw [hs] at hSr
    have hSr' : 2 * S r + 1 = 2 * s + 1 + 0 := by convert hSr
    have hSn' : 2 * S n + 1 = 2 * t * (2 * s + 1) + 1 := by convert hSn
    have hSr_eq : S r = s := by omega
    have hSn_eq : S n = 2 * t * s + t := by nlinarith
    rw [ht, hSr_eq, hSn_eq]; omega
  · intro h4n
    rw [ite_eq_right h4n, hsf] at hSn
    have hq_odd : Odd q := by
      by_contra hnotodd
      have h2q : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnotodd)
      have h2n : 2 ∣ n := by rw [← hqn]; exact dvd_mul_of_dvd_left h2q r
      have h2r : 2 ∣ r := Finset.dvd_prod_of_mem (fun x : ℕ => x)
        (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0.ne'⟩)
      exact h4n (by rw [← hqn]; exact mul_dvd_mul h2q h2r)
    obtain ⟨t, ht⟩ := hq_odd
    obtain ⟨s, hs⟩ := Nat.not_even_iff_odd.mp hSr_odd
    rw [ht, hs] at hSn
    rw [hs] at hSr
    have hSr' : 2 * S r + 1 = 2 * s + 1 + 0 := by convert hSr
    have hSn' : 2 * S n + 1 = (2 * t + 1) * (2 * s + 1) + 0 := by convert hSn
    have hSr_eq : S r = s := by omega
    have hSn_eq : S n = (2 * t + 1) * s + t := by nlinarith
    rw [ht, hSr_eq, hSn_eq]; omega

/-- Smallest prime factor bound for composite values of `P N k` (Wave 23):
for every even `N ≥ 4` and `1 ≤ k ≤ N / 2`, if `P N k` is not prime, then
`(P N k).minFac ≤ N / 2`. -/
theorem smallest_prime_factor_le_half {N k : ℕ} (hN : 4 ≤ N) (hN_even : Even N)
    (hk1 : 1 ≤ k) (hk2 : k ≤ N / 2) (hnp : ¬ (P N k).Prime) :
    (P N k).minFac ≤ N / 2 := by
  obtain ⟨m, rfl⟩ := hN_even
  have hm : 2 ≤ m := by omega
  have hhalf : (m + m) / 2 = m := by omega
  rw [hhalf] at hk2 ⊢
  have hP_ge2 : 2 ≤ P (m + m) k := by
    unfold P
    have : 1 ≤ k * (m + m - k) := Nat.mul_pos (by omega) (by omega)
    omega
  have hsq : (P (m + m) k).minFac ^ 2 ≤ P (m + m) k := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hP_le : P (m + m) k ≤ m ^ 2 + 1 := by
    unfold P
    have hk_le : k ≤ m := hk2
    zify [show k ≤ m + m by omega]
    nlinarith [sq_nonneg ((m : ℤ) - (k : ℤ))]
  by_contra hgt
  have hge : m + 1 ≤ (P (m + m) k).minFac := by omega
  have hpow : (m + 1) ^ 2 ≤ (P (m + m) k).minFac ^ 2 := Nat.pow_le_pow_left hge 2
  nlinarith

/-- Non-survivor prime-factor bound for `P_r` almost-primes (Wave 24):
for `1 ≤ N`, `2 ≤ z`, and `Q := N.primeFactors.filter (z ≤ ·)`:
1. `z ^ Q.card ≤ N` (so `Q.card ≤ log N / log z`);
2. `#{k ∈ [1, N/2] : ∃ p ∈ Q, p ∣ P N k} ≤ Q.card * (N / z + 2)`. -/
theorem card_non_survivor_dvd_ge_z_le {N z : ℕ} (hN : 1 ≤ N) (hz : 2 ≤ z) :
    let Q := N.primeFactors.filter fun p => z ≤ p
    z ^ Q.card ≤ N ∧
    ((Finset.Icc 1 (N / 2)).filter fun k => ∃ p ∈ Q, p ∣ P N k).card ≤
      Q.card * (N / z + 2) := by
  intro Q
  have hN0 : N ≠ 0 := by omega
  have hz0 : 0 < z := by omega
  constructor
  · have hdvd : ∏ p ∈ Q, p ∣ N := by
      have hsub : Q ⊆ N.primeFactors := Finset.filter_subset _ _
      have hprod_self := Nat.prod_factorization_pow_eq_self hN0
      rw [Finsupp.prod, Nat.support_factorization N] at hprod_self
      calc ∏ p ∈ Q, p
          ∣ ∏ p ∈ N.primeFactors, p :=
            Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hsub
        _ ∣ ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
            refine Finset.prod_dvd_prod_of_dvd (fun x : ℕ => x)
              (fun p => p ^ N.factorization p) fun p hp => ?_
            have hpos : 1 ≤ N.factorization p := by
              rw [← Nat.support_factorization N, Finsupp.mem_support_iff] at hp; omega
            exact ⟨p ^ (N.factorization p - 1), by
              rw [← pow_succ', show N.factorization p - 1 + 1 = N.factorization p by omega]⟩
        _ = N := hprod_self
    have hpow_le : ∀ S : Finset ℕ, (∀ p ∈ S, z ≤ p) → z ^ S.card ≤ ∏ p ∈ S, p := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t ha ih =>
        intro hS
        rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha]
        exact Nat.mul_le_mul (hS a (Finset.mem_insert_self a t))
          (ih fun p hp => hS p (Finset.mem_insert_of_mem hp))
    exact (hpow_le Q fun p hp => (Finset.mem_filter.mp hp).2).trans (Nat.le_of_dvd (by omega) hdvd)
  · have hsub : ((Finset.Icc 1 (N / 2)).filter fun k => ∃ p ∈ Q, p ∣ P N k) ⊆
        Q.biUnion fun p => (Finset.Icc 1 (N / 2)).filter fun k => p ∣ P N k := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_biUnion] at hk ⊢
      obtain ⟨hk1, p, hpQ, hdvd⟩ := hk
      exact ⟨p, hpQ, hk1, hdvd⟩
    calc ((Finset.Icc 1 (N / 2)).filter fun k => ∃ p ∈ Q, p ∣ P N k).card
        ≤ (Q.biUnion fun p => (Finset.Icc 1 (N / 2)).filter fun k => p ∣ P N k).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ p ∈ Q, ((Finset.Icc 1 (N / 2)).filter fun k => p ∣ P N k).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Q, (N / z + 2) := by
          refine Finset.sum_le_sum fun p hpQ => ?_
          have hmem : p ∈ N.primeFactors := (Finset.mem_filter.mp hpQ).1
          have hzp : z ≤ p := (Finset.mem_filter.mp hpQ).2
          have hpp : p.Prime := Nat.prime_of_mem_primeFactors hmem
          have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hmem
          have hroots : ∃ r₁ r₂, ∀ k ∈ Finset.Icc 1 (N / 2), p ∣ P N k →
              k % p = r₁ ∨ k % p = r₂ := by
            have : Fact p.Prime := ⟨hpp⟩
            refine ⟨1 % p, (p - 1) % p, fun k hk hdvd => ?_⟩
            have hkn : k ≤ N := by have := (Finset.mem_Icc.mp hk).2; omega
            have hP0 : (P N k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (P N k) p).mpr hdvd
            have hN0z : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hpN
            have hPeq : (P N k : ZMod p) = (k : ZMod p) * ((N : ZMod p) - (k : ZMod p)) + 1 := by
              unfold P; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hkn]; norm_num
            rw [hPeq, hN0z] at hP0
            have hfac : ((k : ZMod p) - 1) * ((k : ZMod p) + 1) = 0 := by
              linear_combination -hP0
            rcases mul_eq_zero.mp hfac with h1 | h2
            · left
              have hk1 : (k : ZMod p) = ((1 : ℕ) : ZMod p) := by
                push_cast; linear_combination h1
              exact (ZMod.natCast_eq_natCast_iff' k 1 p).mp hk1
            · right
              have hk2 : (k : ZMod p) = ((p - 1 : ℕ) : ZMod p) := by
                rw [Nat.cast_sub hpp.one_le, ZMod.natCast_self]; push_cast; linear_combination h2
              exact (ZMod.natCast_eq_natCast_iff' k (p - 1) p).mp hk2
          have h1 := card_dvd_P_le_interval_bound hpp.pos hroots
          have h2 : 2 * (N / (2 * p) + 1) ≤ N / p + 2 := by
            have : 2 * (N / (2 * p)) ≤ N / p := by
              rw [Nat.le_div_iff_mul_le hpp.pos]
              have := Nat.div_mul_le_self N (2 * p)
              linarith
            omega
          have h3 : N / p ≤ N / z := Nat.div_le_div_left hzp hz0
          omega
      _ = Q.card * (N / z + 2) := by rw [Finset.sum_const, smul_eq_mul]

private lemma prod_le_prod_nat {α : Type*} (S : Finset α) {f g : α → ℕ}
    (h : ∀ x ∈ S, f x ≤ g x) : ∏ x ∈ S, f x ≤ ∏ x ∈ S, g x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact Nat.mul_le_mul (h a (Finset.mem_insert_self a t))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma survFactor_le_div_of_prime_dvd {n p c : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hdvd : p ∣ n) (hc : (p = 2 ∧ c = 2) ∨ (p ≠ 2 ∧ c * (p - 2) ≤ p)) :
    c * survFactor n ≤ n := by
  have hn0 : n ≠ 0 := by omega
  have hprod_self := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization n] at hprod_self
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn0⟩
  have hpos_p : 1 ≤ n.factorization p := by
    rw [← Nat.support_factorization n, Finsupp.mem_support_iff] at hmem; omega
  have hodd_le : ∀ q ∈ n.primeFactors.erase 2,
      q ^ (n.factorization q - 1) * (q - 2) ≤ q ^ n.factorization q := by
    intro q hq
    have hq_mem : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
    have hpos_q : 1 ≤ n.factorization q := by
      rw [← Nat.support_factorization n, Finsupp.mem_support_iff] at hq_mem; omega
    calc q ^ (n.factorization q - 1) * (q - 2)
        ≤ q ^ (n.factorization q - 1) * q := Nat.mul_le_mul_left _ (by omega)
      _ = q ^ n.factorization q := by
          rw [← pow_succ, show n.factorization q - 1 + 1 = n.factorization q by omega]
  rcases hc with ⟨rfl, rfl⟩ | ⟨hp2, hcp⟩
  · unfold survFactor
    rw [ite_eq_left hdvd]
    have h2_eq : 2 * 2 ^ (n.factorization 2 - 1) = 2 ^ n.factorization 2 := by
      rw [← pow_succ', show n.factorization 2 - 1 + 1 = n.factorization 2 by omega]
    calc 2 * (2 ^ (n.factorization 2 - 1) *
            ∏ q ∈ n.primeFactors.erase 2, q ^ (n.factorization q - 1) * (q - 2))
        = 2 ^ n.factorization 2 *
            ∏ q ∈ n.primeFactors.erase 2, q ^ (n.factorization q - 1) * (q - 2) := by
          rw [← mul_assoc, h2_eq]
      _ ≤ 2 ^ n.factorization 2 * ∏ q ∈ n.primeFactors.erase 2, q ^ n.factorization q :=
          Nat.mul_le_mul_left _ (prod_le_prod_nat _ hodd_le)
      _ = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
          Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) hmem
      _ = n := hprod_self
  · have hpmem : p ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hp2, hmem⟩
    have hsplit_n : (if 2 ∣ n then 2 ^ n.factorization 2 else 1) *
        ∏ q ∈ n.primeFactors.erase 2, q ^ n.factorization q = n := by
      conv_rhs => rw [← hprod_self]
      by_cases h2n : 2 ∣ n
      · have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
        rw [ite_eq_left h2n,
            Finset.mul_prod_erase n.primeFactors (fun q => q ^ n.factorization q) h2m]
      · have h2nm : 2 ∉ n.primeFactors := fun h => h2n (Nat.dvd_of_mem_primeFactors h)
        rw [ite_eq_right h2n, one_mul, Finset.erase_eq_of_notMem h2nm]
    have h2_le : (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) ≤
        (if 2 ∣ n then 2 ^ n.factorization 2 else 1) := by
      split_ifs with h2n
      · exact Nat.pow_le_pow_right (by norm_num) (by omega)
      · exact le_rfl
    have hrest_le :
        ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ (n.factorization q - 1) * (q - 2) ≤
        ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ n.factorization q :=
      prod_le_prod_nat _ fun q hq => hodd_le q (Finset.mem_of_mem_erase hq)
    have hcp_pow : c * (p ^ (n.factorization p - 1) * (p - 2)) ≤ p ^ n.factorization p := by
      calc c * (p ^ (n.factorization p - 1) * (p - 2))
          = p ^ (n.factorization p - 1) * (c * (p - 2)) := by ring
        _ ≤ p ^ (n.factorization p - 1) * p := Nat.mul_le_mul_left _ hcp
        _ = p ^ n.factorization p := by
            rw [← pow_succ, show n.factorization p - 1 + 1 = n.factorization p by omega]
    calc c * survFactor n
        = c * ((if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
            (p ^ (n.factorization p - 1) * (p - 2)) *
            ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ (n.factorization q - 1) * (q - 2)) := by
          rw [survFactor_split_odd n p hmem hp2]
      _ = (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
            (c * (p ^ (n.factorization p - 1) * (p - 2))) *
            ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ (n.factorization q - 1) * (q - 2) := by
          ring
      _ ≤ (if 2 ∣ n then 2 ^ n.factorization 2 else 1) * p ^ n.factorization p *
            ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ n.factorization q :=
          Nat.mul_le_mul (Nat.mul_le_mul h2_le hcp_pow) hrest_le
      _ = (if 2 ∣ n then 2 ^ n.factorization 2 else 1) *
            (p ^ n.factorization p *
              ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ n.factorization q) := by ring
      _ = (if 2 ∣ n then 2 ^ n.factorization 2 else 1) *
            ∏ q ∈ n.primeFactors.erase 2, q ^ n.factorization q := by
          rw [Finset.mul_prod_erase (n.primeFactors.erase 2) (fun q => q ^ n.factorization q) hpmem]
      _ = n := hsplit_n

/-- For every even `n ≥ 2`, `survFactor n ≤ n / 2` (Wave 25). -/
theorem survFactor_le_half_of_even {n : ℕ} (hn : 2 ≤ n) (hev : Even n) :
    survFactor n ≤ n / 2 := by
  have h := survFactor_le_div_of_prime_dvd (c := 2) (by omega) Nat.prime_two
    (even_iff_two_dvd.mp hev) (Or.inl ⟨rfl, rfl⟩)
  omega

/-- For every `n ≥ 1` divisible by `3`, `survFactor n ≤ n / 3` (Wave 25). -/
theorem survFactor_le_third_of_three_dvd {n : ℕ} (hn : 1 ≤ n) (h3 : 3 ∣ n) :
    survFactor n ≤ n / 3 := by
  have h := survFactor_le_div_of_prime_dvd (c := 3) hn (by decide : Nat.Prime 3) h3
    (Or.inr ⟨by norm_num, by norm_num⟩)
  omega

private lemma survFactor_25 : survFactor 25 = 15 := by
  have hpf : (25 : ℕ).primeFactors = {5} := by
    have : (25 : ℕ) = 5 ^ 2 := by norm_num
    rw [this, Nat.primeFactors_pow 5 (by norm_num), (by decide : Nat.Prime 5).primeFactors]
  have hf5 : (25 : ℕ).factorization 5 = 2 := by
    have : (25 : ℕ) = 5 ^ 2 := by norm_num
    rw [this, (by decide : Nat.Prime 5).factorization_pow]; simp
  unfold survFactor
  rw [hpf, ite_eq_right (by decide : ¬ 2 ∣ 25), Finset.erase_eq_of_notMem (by decide),
    Finset.prod_singleton, hf5]; norm_num

private lemma survFactor_35 : survFactor 35 = 15 := by
  have hpf : (35 : ℕ).primeFactors = {5, 7} := by
    have : (35 : ℕ) = 5 * 7 := by norm_num
    rw [this, Nat.primeFactors_mul (by norm_num) (by norm_num),
      (by decide : Nat.Prime 5).primeFactors, (by decide : Nat.Prime 7).primeFactors]
    rfl
  have hf5 : (35 : ℕ).factorization 5 = 1 := by
    have : (35 : ℕ) = 5 * 7 := by norm_num
    rw [this, Nat.factorization_mul (by norm_num) (by norm_num)]
    simp [(by decide : Nat.Prime 5).factorization, (by decide : Nat.Prime 7).factorization]
  have hf7 : (35 : ℕ).factorization 7 = 1 := by
    have : (35 : ℕ) = 5 * 7 := by norm_num
    rw [this, Nat.factorization_mul (by norm_num) (by norm_num)]
    simp [(by decide : Nat.Prime 5).factorization, (by decide : Nat.Prime 7).factorization]
  unfold survFactor
  rw [hpf, ite_eq_right (by decide : ¬ 2 ∣ 35), Finset.erase_eq_of_notMem (by decide),
    Finset.prod_insert (by decide), Finset.prod_singleton, hf5, hf7]; norm_num

/-- Zero-enumeration pure-theory lower bound (Wave 25): every positive zero of A109905
outside `{1, 6, 30, 54}` is composite and satisfies `49 ≤ n`. -/
theorem no_zero_ge_fortynine {n : ℕ} (hn0 : 0 < n) (hz : a n = 0)
    (hnot : n ∉ ({1, 6, 30, 54} : Finset ℕ)) :
    49 ≤ n ∧ ¬ n.Prime := by
  have hnp : ¬ n.Prime := by
    intro hp
    have h2 : 2 ≤ n := hp.two_le
    have hpos : 0 < a n := (a_pos_iff n).mpr
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by
        unfold P; simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hp⟩
    omega
  refine ⟨?_, hnp⟩
  have hsf : 24 ≤ survFactor n := no_zero_with_survFactor_le_twentythree hn0 hz hnot
  have hne1 : n ≠ 1 := fun h => hnot (by simp [h])
  have hn2 : 2 ≤ n := by omega
  by_cases hev : Even n
  · have hhalf := survFactor_le_half_of_even hn2 hev
    have hge48 : 48 ≤ n := by omega
    by_contra hlt
    have heq48 : n = 48 := by omega
    subst heq48
    have h16 := survFactor_le_third_of_three_dvd (n := 48) (by omega) (by decide)
    omega
  · by_cases h3 : 3 ∣ n
    · have hthird := survFactor_le_third_of_three_dvd hn0 h3
      have h72 : 72 ≤ n := by
        have h1 : 3 * 24 ≤ 3 * (n / 3) := Nat.mul_le_mul_left 3 (hsf.trans hthird)
        have h2 : 3 * (n / 3) ≤ n := Nat.mul_div_le n 3
        omega
      omega
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hne1
      have hp_ge5 : 5 ≤ p := by
        have hge2 := hp.two_le
        have hne2 : p ≠ 2 := fun h => hev (even_iff_two_dvd.mpr (h ▸ hpn))
        have hne3 : p ≠ 3 := fun h => h3 (h ▸ hpn)
        have hne4 : p ≠ 4 := fun h => absurd hp (by rw [h]; decide)
        omega
      have hq_gt1 : 1 < n / p := by
        by_contra hle
        have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpn
        have hpos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn0 hpn) hp.pos
        have : n / p = 1 := by omega
        rw [this, mul_one] at hmul
        exact hnp (hmul ▸ hp)
      obtain ⟨q, hq, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n / p ≠ 1)
      have hq_ge5 : 5 ≤ q := by
        have hge2 := hq.two_le
        have hqn : q ∣ n := dvd_trans hq_dvd (Nat.div_dvd_of_dvd hpn)
        have hne2 : q ≠ 2 := fun h => hev (even_iff_two_dvd.mpr (h ▸ hqn))
        have hne3 : q ≠ 3 := fun h => h3 (h ▸ hqn)
        have hne4 : q ≠ 4 := fun h => absurd hq (by rw [h]; decide)
        omega
      have hmul_dvd : p * q ∣ n := by
        have := Nat.mul_dvd_mul_left p hq_dvd
        rwa [Nat.mul_div_cancel' hpn] at this
      have hprod_le : p * q ≤ n := Nat.le_of_dvd hn0 hmul_dvd
      by_cases h55 : p = 5 ∧ q = 5
      · rcases h55 with ⟨rfl, rfl⟩
        by_contra hlt
        obtain ⟨t, ht⟩ := hmul_dvd
        have ht1 : t = 1 := by
          have : 0 < t := by by_contra h0; push Not at h0; simp [show t = 0 by omega] at ht; omega
          omega
        subst ht1
        have heq25 : n = 25 := by omega
        subst heq25
        have hsf25 : survFactor 25 = 15 := survFactor_25
        omega
      · by_cases h57 : (p = 5 ∧ q = 7) ∨ (p = 7 ∧ q = 5)
        · have h35 : 35 ∣ n := by rcases h57 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simpa using hmul_dvd
          by_contra hlt
          obtain ⟨t, ht⟩ := h35
          have ht1 : t = 1 := by
            have : 0 < t := by by_contra h0; push Not at h0; simp [show t = 0 by omega] at ht; omega
            omega
          subst ht1
          have heq35 : n = 35 := by omega
          subst heq35
          have hsf35 : survFactor 35 = 15 := survFactor_35
          omega
        · have hge49_pq : 49 ≤ p * q := by
            by_cases hp5 : p = 5
            · have hq11 : 11 ≤ q := by
                have hne5 : q ≠ 5 := fun h => h55 ⟨hp5, h⟩
                have hne7 : q ≠ 7 := fun h => h57 (Or.inl ⟨hp5, h⟩)
                by_contra hlt
                have hcases : q = 6 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
                rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hq (by decide)
              subst hp5; omega
            · by_cases hq5 : q = 5
              · have hp11 : 11 ≤ p := by
                  have hne7 : p ≠ 7 := fun h => h57 (Or.inr ⟨h, hq5⟩)
                  by_contra hlt
                  have hcases : p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
                  rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)
                subst hq5; omega
              · have hp7 : 7 ≤ p := by
                  by_contra hlt
                  have : p = 6 := by omega
                  subst this; exact absurd hp (by decide)
                have hq7 : 7 ≤ q := by
                  by_contra hlt
                  have : q = 6 := by omega
                  subst this; exact absurd hq (by decide)
                exact Nat.mul_le_mul hp7 hq7
          exact hge49_pq.trans hprod_le

/-- Even zero lower bound (Wave 25): every positive even zero outside `{1, 6, 30, 54}`
satisfies `58 ≤ n`. -/
theorem no_zero_even_ge_fiftyeight {n : ℕ} (hn0 : 0 < n) (hev : Even n) (hz : a n = 0)
    (hnot : n ∉ ({1, 6, 30, 54} : Finset ℕ)) :
    58 ≤ n := by
  obtain ⟨h49, _⟩ := no_zero_ge_fortynine hn0 hz hnot
  obtain ⟨m, hm⟩ := hev
  have hpos : ∀ {x k : ℕ}, 1 ≤ k → 2 * k ≤ x → (k * (x - k) + 1).Prime → a x ≠ 0 := by
    intro x k hk1 hk2 hp
    have : 0 < a x := (a_pos_iff x).mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hp⟩
    omega
  by_contra hlt
  have hcases : n = 50 ∨ n = 52 ∨ n = 54 ∨ n = 56 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz
  · exact hnot (by decide)
  · exact hpos (k := 2) (by omega) (by omega) (by norm_num) hz

/-- Closing the `ρ_N(p²)` double-root gap (Wave 26): for any odd prime `p` and `k ≤ N`,
if `p ∣ N² + 4` and `¬ p² ∣ N² + 4`, then `¬ p² ∣ P N k`. -/
theorem not_dvd_P_sq_of_ram_simple {p N k : ℕ} (hp : p.Prime) (_hodd : p ≠ 2)
    (hk : k ≤ N) (hram : p ∣ N ^ 2 + 4) (hsimple : ¬ p ^ 2 ∣ N ^ 2 + 4) :
    ¬ p ^ 2 ∣ P N k := by
  intro hsq
  have h4eq : (4 : ℤ) * (P N k : ℤ) = ((N : ℤ) ^ 2 + 4) - ((N : ℤ) - 2 * k) ^ 2 := by
    unfold P; push_cast [hk]; ring
  have hp_int : (p : ℤ) ∣ (N : ℤ) ^ 2 + 4 := by exact_mod_cast hram
  have hp2_int : (p : ℤ) ^ 2 ∣ (4 : ℤ) * (P N k : ℤ) :=
    dvd_mul_of_dvd_right (by exact_mod_cast hsq) 4
  have hp_4P : (p : ℤ) ∣ (4 : ℤ) * (P N k : ℤ) :=
    dvd_trans (dvd_pow_self (p : ℤ) (by norm_num)) hp2_int
  have hp_diff_sq : (p : ℤ) ∣ ((N : ℤ) - 2 * k) ^ 2 := by
    have : ((N : ℤ) - 2 * k) ^ 2 = ((N : ℤ) ^ 2 + 4) - (4 : ℤ) * (P N k : ℤ) := by linarith
    rw [this]; exact dvd_sub hp_int hp_4P
  have hp_prime_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_diff : (p : ℤ) ∣ (N : ℤ) - 2 * k :=
    hp_prime_int.dvd_of_dvd_pow hp_diff_sq
  have hp2_diff_sq : (p : ℤ) ^ 2 ∣ ((N : ℤ) - 2 * k) ^ 2 := by
    simpa [pow_two] using mul_dvd_mul hp_diff hp_diff
  have hp2_N : (p : ℤ) ^ 2 ∣ (N : ℤ) ^ 2 + 4 := by
    have : (N : ℤ) ^ 2 + 4 = (4 : ℤ) * (P N k : ℤ) + ((N : ℤ) - 2 * k) ^ 2 := by linarith
    rw [this]; exact dvd_add hp2_int hp2_diff_sq
  exact hsimple (by exact_mod_cast hp2_N)

/-- Elementary harmonic-sum covering bound (Wave 26): if `Q` is a finite set of primes
with `z ≤ q ≤ N / 2` (`2 ≤ z`) covering a subset `H ⊆ Icc 1 (N / 2)`, then
`H.card ≤ 2 * N * ∑ q ∈ Q, 1 / q` (in `ℝ`). -/
theorem card_hit_le_sum_inv_bound {N z : ℕ} (_hz : 2 ≤ z)
    {Q H : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime ∧ z ≤ q ∧ q ≤ N / 2)
    (hH : H ⊆ Finset.Icc 1 (N / 2))
    (hcov : ∀ k ∈ H, ∃ q ∈ Q, q ∣ P N k) :
    (H.card : ℝ) ≤ 2 * (N : ℝ) * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) := by
  have hsub : H ⊆ Q.biUnion fun q => (Finset.Icc 1 (N / 2)).filter fun k => q ∣ P N k := by
    intro k hk
    obtain ⟨q, hq, hdvd⟩ := hcov k hk
    exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_filter.mpr ⟨hH hk, hdvd⟩⟩
  have hcard_nat : H.card ≤ ∑ q ∈ Q, (N / q + 2) := by
    calc H.card
        ≤ (Q.biUnion fun q => (Finset.Icc 1 (N / 2)).filter fun k => q ∣ P N k).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ q ∈ Q, ((Finset.Icc 1 (N / 2)).filter fun k => q ∣ P N k).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ q ∈ Q, (N / q + 2) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hqp, hzq, hqN⟩ := hQ q hq
          have hroots : ∃ r₁ r₂, ∀ k ∈ Finset.Icc 1 (N / 2), q ∣ P N k →
              k % q = r₁ ∨ k % q = r₂ := by
            have : Fact q.Prime := ⟨hqp⟩
            by_cases hq2 : q = 2
            · subst hq2
              refine ⟨0, 1, fun k _ _ => by omega⟩
            · by_cases hex : ∃ k₀, q ∣ P N k₀ ∧ k₀ ≤ N
              · obtain ⟨k₀, hk₀, hle₀⟩ := hex
                refine ⟨k₀ % q, (N - k₀) % q, fun k hk hdvd => ?_⟩
                have hkn : k ≤ N := by have := (Finset.mem_Icc.mp hk).2; omega
                have hk0z : (P N k₀ : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hk₀
                have hkz : (P N k : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
                have hdiff : ((k : ZMod q) - (k₀ : ZMod q)) *
                    ((N : ZMod q) - (k₀ : ZMod q) - (k : ZMod q)) = 0 := by
                  have e1 : (P N k : ZMod q) =
                      (k : ZMod q) * ((N : ZMod q) - (k : ZMod q)) + 1 := by
                    unfold P; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hkn]; norm_num
                  have e2 : (P N k₀ : ZMod q) =
                      (k₀ : ZMod q) * ((N : ZMod q) - (k₀ : ZMod q)) + 1 := by
                    unfold P; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle₀]; norm_num
                  rw [e1] at hkz; rw [e2] at hk0z
                  linear_combination hkz - hk0z
                rcases mul_eq_zero.mp hdiff with h1 | h2
                · left
                  exact (ZMod.natCast_eq_natCast_iff' k k₀ q).mp (sub_eq_zero.mp h1)
                · right
                  have heq : (k : ZMod q) = ((N - k₀ : ℕ) : ZMod q) := by
                    rw [Nat.cast_sub hle₀]; linear_combination -h2
                  exact (ZMod.natCast_eq_natCast_iff' k (N - k₀) q).mp heq
              · refine ⟨0, 0, fun k hk hdvd => ?_⟩
                exfalso
                exact hex ⟨k, hdvd, by have := (Finset.mem_Icc.mp hk).2; omega⟩
          have h1 := card_dvd_P_le_interval_bound hqp.pos hroots
          have h2 : 2 * (N / (2 * q) + 1) ≤ N / q + 2 := by
            have : 2 * (N / (2 * q)) ≤ N / q := by
              rw [Nat.le_div_iff_mul_le hqp.pos]
              have := Nat.div_mul_le_self N (2 * q)
              linarith
            omega
          omega
  have hcast : (H.card : ℝ) ≤ ∑ q ∈ Q, ((N / q + 2 : ℕ) : ℝ) := by exact_mod_cast hcard_nat
  calc (H.card : ℝ)
      ≤ ∑ q ∈ Q, ((N / q + 2 : ℕ) : ℝ) := hcast
    _ ≤ ∑ q ∈ Q, (2 * (N : ℝ) * ((1 : ℝ) / (q : ℝ))) := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hqp, _, hqN⟩ := hQ q hq
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqp.pos
        have hdiv_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
          rw [le_div_iff₀ hq_pos]
          exact_mod_cast Nat.div_mul_le_self N q
        have h2_le : (2 : ℝ) ≤ (N : ℝ) / (q : ℝ) := by
          rw [le_div_iff₀ hq_pos]
          exact_mod_cast (show 2 * q ≤ N by omega)
        push_cast
        have : 2 * (N : ℝ) * ((1 : ℝ) / (q : ℝ)) = 2 * ((N : ℝ) / (q : ℝ)) := by ring
        linarith
    _ = 2 * (N : ℝ) * ∑ q ∈ Q, (1 : ℝ) / (q : ℝ) := by
        rw [Finset.mul_sum]

/-- Every value `P N k` (`k ≤ N`) is odd when `N` is odd (Wave 27). -/
theorem odd_P_of_odd_n {N k : ℕ} (hN : Odd N) (hk : k ≤ N) : Odd (P N k) := by
  unfold P
  have hev : Even (k * (N - k)) := by
    rcases Nat.even_or_odd k with hk_ev | hk_od
    · exact hk_ev.mul_right (N - k)
    · have hsub_ev : Even (N - k) := by
        obtain ⟨a, ha⟩ := hN
        obtain ⟨b, hb⟩ := hk_od
        refine ⟨a - b, by omega⟩
      exact hsub_ev.mul_left k
  obtain ⟨t, ht⟩ := hev
  exact ⟨t, by omega⟩

/-- Exact resultant divisibility for shifted values of `P N` (Wave 27):
for all `k + d ≤ N`, `gcd(P N k, P N (k + d)) ∣ d² * (N² + 4 - d²)` (in `ℤ`). -/
theorem gcd_P_shift_dvd {N k d : ℕ} (hkd : k + d ≤ N) :
    ((Nat.gcd (P N k) (P N (k + d)) : ℕ) : ℤ) ∣
      (d : ℤ) ^ 2 * ((N : ℤ) ^ 2 + 4 - (d : ℤ) ^ 2) := by
  set g : ℕ := Nat.gcd (P N k) (P N (k + d))
  have hk : k ≤ N := by omega
  have h1 : (g : ℤ) ∣ (P N k : ℤ) := by exact_mod_cast Nat.gcd_dvd_left (P N k) (P N (k + d))
  have h2 : (g : ℤ) ∣ (P N (k + d) : ℤ) := by exact_mod_cast Nat.gcd_dvd_right (P N k) (P N (k + d))
  have hid : (4 : ℤ) * (d : ℤ) ^ 2 * (P N k : ℤ) +
      ((P N (k + d) : ℤ) - (P N k : ℤ) + (d : ℤ) ^ 2) ^ 2 =
      (d : ℤ) ^ 2 * ((N : ℤ) ^ 2 + 4) := by
    unfold P; push_cast [hk, hkd]; ring
  have hdiff : (g : ℤ) ∣ (P N (k + d) : ℤ) - (P N k : ℤ) := dvd_sub h2 h1
  have hlin : (g : ℤ) ∣ ((P N (k + d) : ℤ) - (P N k : ℤ)) ^ 2 +
      2 * (d : ℤ) ^ 2 * ((P N (k + d) : ℤ) - (P N k : ℤ)) :=
    dvd_add (by simpa [pow_two] using dvd_mul_of_dvd_right hdiff _)
      (dvd_mul_of_dvd_right hdiff _)
  have h4d : (g : ℤ) ∣ (4 : ℤ) * (d : ℤ) ^ 2 * (P N k : ℤ) :=
    dvd_mul_of_dvd_right h1 _
  have hgoal_eq : (d : ℤ) ^ 2 * ((N : ℤ) ^ 2 + 4 - (d : ℤ) ^ 2) =
      (4 : ℤ) * (d : ℤ) ^ 2 * (P N k : ℤ) +
      (((P N (k + d) : ℤ) - (P N k : ℤ)) ^ 2 +
        2 * (d : ℤ) ^ 2 * ((P N (k + d) : ℤ) - (P N k : ℤ))) := by
    linarith [hid]
  rw [hgoal_eq]
  exact dvd_add h4d hlin

/-- For every `N` and `k + 2 ≤ N`, if `P N k` is coprime to `N` (in particular for every
`k ∈ S(N)`), then `P N k` and `P N (k + 2)` are always coprime (Wave 27). -/
theorem coprime_P_add_two_of_coprime_n {N k : ℕ} (hk2 : k + 2 ≤ N)
    (hcop : Nat.Coprime (P N k) N) :
    Nat.Coprime (P N k) (P N (k + 2)) := by
  have hdvd_int : ((Nat.gcd (P N k) (P N (k + 2)) : ℕ) : ℤ) ∣ 4 * (N : ℤ) ^ 2 := by
    have h := gcd_P_shift_dvd (N := N) (k := k) (d := 2) hk2
    have heq : ((2 : ℕ) : ℤ) ^ 2 * ((N : ℤ) ^ 2 + 4 - ((2 : ℕ) : ℤ) ^ 2) = 4 * (N : ℤ) ^ 2 := by
      ring
    rwa [heq] at h
  have hdvd : Nat.gcd (P N k) (P N (k + 2)) ∣ 4 * N ^ 2 := by exact_mod_cast hdvd_int
  have hcop_N : Nat.Coprime (Nat.gcd (P N k) (P N (k + 2))) N :=
    hcop.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  have hcop_2 : Nat.Coprime (Nat.gcd (P N k) (P N (k + 2))) 2 := by
    rcases Nat.even_or_odd N with hN_ev | hN_od
    · exact hcop_N.coprime_dvd_right (even_iff_two_dvd.mp hN_ev)
    · have hP_od : Odd (P N k) := odd_P_of_odd_n hN_od (by omega)
      have hnot2 : ¬ 2 ∣ P N k := by
        intro h2; exact (Nat.not_even_iff_odd.mpr hP_od) (even_iff_two_dvd.mpr h2)
      exact ((Nat.prime_two.coprime_iff_not_dvd.mpr hnot2).symm).coprime_dvd_left
        (Nat.gcd_dvd_left _ _)
  have hcop_4N2 : Nat.Coprime (Nat.gcd (P N k) (P N (k + 2))) (4 * N ^ 2) := by
    have h4 : Nat.Coprime (Nat.gcd (P N k) (P N (k + 2))) 4 := by
      simpa using hcop_2.pow_right 2
    exact h4.mul_right (hcop_N.pow_right 2)
  have := hcop_4N2.gcd_eq_one
  rwa [Nat.gcd_eq_left hdvd] at this

open Classical in
/-- Every integer `n ≥ 2` with empty survivor set `|S(n)| = 0` is squarefree (Wave 27). -/
theorem squarefree_of_card_S_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (hzero : ((Finset.Icc 1 (n / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card = 0) :
    Squarefree n := by
  have hn0 : 0 < n := by omega
  set r : ℕ := ∏ p ∈ n.primeFactors, p
  set q : ℕ := n / r
  have hr_dvd : r ∣ n := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0.ne'
    rw [Finsupp.prod, Nat.support_factorization n] at hprod
    conv_rhs => rw [← hprod]
    refine Finset.prod_dvd_prod_of_dvd (fun x : ℕ => x)
      (fun p => p ^ n.factorization p) fun p hp => ?_
    have hpos : 1 ≤ n.factorization p := by
      rw [← Nat.support_factorization n, Finsupp.mem_support_iff] at hp; omega
    exact ⟨p ^ (n.factorization p - 1), by
      rw [← pow_succ', show n.factorization p - 1 + 1 = n.factorization p by omega]⟩
  have hr_pos : 0 < r := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hqn : q * r = n := Nat.div_mul_cancel hr_dvd
  have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hn0 hr_dvd) hr_pos
  have hlift := card_S_lift_of_rad hn
  have hSn0 : ((Finset.Icc 1 (n / 2)).filter fun k =>
      ∀ p ∈ Finset.Icc 1 n, p.Prime → p ∣ n → ¬ p ∣ P n k).card = 0 := hzero
  have hq_eq1 : q = 1 := by
    by_cases h4 : 4 ∣ n
    · have h := hlift.1 h4
      have hq_even : 2 ∣ q := by
        by_contra hnq
        have hcop4 : Nat.Coprime 4 q := by
          simpa using (Nat.prime_two.coprime_iff_not_dvd.mpr hnq).pow_left 2
        have h4r : 4 ∣ r := hcop4.dvd_of_dvd_mul_left (by rwa [hqn])
        have h2_mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
          ⟨Nat.prime_two, dvd_trans (dvd_trans (by decide : 2 ∣ 4) h4r) hr_dvd, hn0.ne'⟩
        have hr_split : r = 2 * ∏ p ∈ n.primeFactors.erase 2, p :=
          (Finset.mul_prod_erase n.primeFactors (fun x : ℕ => x) h2_mem).symm
        rw [hr_split] at h4r
        have h2_prod : 2 ∣ ∏ p ∈ n.primeFactors.erase 2, p := by omega
        obtain ⟨p, hp, h2p⟩ := Prime.exists_mem_finset_dvd Nat.prime_two.prime h2_prod
        have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
        exact (Finset.ne_of_mem_erase hp)
          ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpp).mp h2p).symm
      have hq2 : 2 ≤ q := Nat.le_of_dvd (by omega) hq_even
      have h_eq : 0 = q * ((Finset.Icc 1 (r / 2)).filter fun k =>
          ∀ p ∈ Finset.Icc 1 r, p.Prime → p ∣ r → ¬ p ∣ P r k).card + q / 2 := by
        dsimp only at h
        convert h using 1
        · convert hSn0.symm
        · congr 2; convert rfl
      omega
    · have h := hlift.2 h4
      have hq_odd : Odd q := by
        by_contra hno
        have h2q : 2 ∣ q := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hno)
        have h2r : 2 ∣ r := Finset.dvd_prod_of_mem (fun x : ℕ => x)
          (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
            by rw [← hqn]; exact dvd_mul_of_dvd_left h2q r, hn0.ne'⟩)
        exact h4 (by rw [← hqn]; exact mul_dvd_mul h2q h2r)
      have h_eq : 0 = q * ((Finset.Icc 1 (r / 2)).filter fun k =>
          ∀ p ∈ Finset.Icc 1 r, p.Prime → p ∣ r → ¬ p ∣ P r k).card + (q - 1) / 2 := by
        dsimp only at h
        convert h using 1
        · convert hSn0.symm
        · congr 2; convert rfl
      obtain ⟨t, ht⟩ := hq_odd
      omega
  have hnr : n = r := by rw [← hqn, hq_eq1, one_mul]
  rw [hnr, Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpr : p ∣ r := dvd_trans (dvd_mul_right p p) hpp
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, by rwa [hnr], hn0.ne'⟩
  have hr_split : r = p * ∏ x ∈ n.primeFactors.erase p, x :=
    (Finset.mul_prod_erase n.primeFactors (fun x : ℕ => x) hmem).symm
  rw [hr_split] at hpp
  have hp_rest : p ∣ ∏ x ∈ n.primeFactors.erase p, x :=
    (Nat.mul_dvd_mul_iff_left hp.pos).mp hpp
  obtain ⟨x, hx, hpx⟩ := Prime.exists_mem_finset_dvd hp.prime hp_rest
  have hxp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hx)
  exact (Finset.ne_of_mem_erase hx) ((Nat.prime_dvd_prime_iff_eq hp hxp).mp hpx).symm

/-- Exact `d = 1` resultant bound (Wave 28): `gcd(P N k, P N (k + 1)) ∣ N² + 3`
for all `k + 1 ≤ N`, independent of `k`. -/
theorem gcd_P_add_one_dvd {N k : ℕ} (hk : k + 1 ≤ N) :
    Nat.gcd (P N k) (P N (k + 1)) ∣ N ^ 2 + 3 := by
  have h := gcd_P_shift_dvd (N := N) (k := k) (d := 1) hk
  have heq : ((1 : ℕ) : ℤ) ^ 2 * ((N : ℤ) ^ 2 + 4 - ((1 : ℕ) : ℤ) ^ 2) =
      ((N ^ 2 + 3 : ℕ) : ℤ) := by push_cast; ring
  rw [heq] at h
  exact_mod_cast h

/-- For even `N`, every value `P N k` coprime to `N` (in particular for `k ∈ S(N)`)
is odd (Wave 28). -/
theorem odd_P_of_even_coprime {N k : ℕ} (hN : Even N) (hcop : Nat.Coprime (P N k) N) :
    Odd (P N k) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h2
  have h2g : 2 ∣ Nat.gcd (P N k) N := Nat.dvd_gcd h2 (even_iff_two_dvd.mp hN)
  rw [hcop.gcd_eq_one] at h2g
  omega

/-- Exact `6 ∣ N` step-`6` resultant bound (Wave 28): for `j + 1 ≤ t`, if `P (6t) (6j)` is
coprime to `6t`, then `gcd(P (6t) (6j), P (6t) (6(j+1))) ∣ 9 t² - 8` (in `ℤ`). -/
theorem gcd_P_six_mul_step_dvd {t j : ℕ} (hj : j + 1 ≤ t)
    (hcop : Nat.Coprime (P (6 * t) (6 * j)) (6 * t)) :
    ((Nat.gcd (P (6 * t) (6 * j)) (P (6 * t) (6 * (j + 1))) : ℕ) : ℤ) ∣
      9 * (t : ℤ) ^ 2 - 8 := by
  set g : ℕ := Nat.gcd (P (6 * t) (6 * j)) (P (6 * t) (6 * (j + 1)))
  have hraw := gcd_P_shift_dvd (N := 6 * t) (k := 6 * j) (d := 6) (by omega)
  have hrewrite : (6 * j + 6) = 6 * (j + 1) := by ring
  rw [hrewrite] at hraw
  have heq : ((6 : ℕ) : ℤ) ^ 2 * (((6 * t : ℕ) : ℤ) ^ 2 + 4 - ((6 : ℕ) : ℤ) ^ 2) =
      (144 : ℤ) * (9 * (t : ℤ) ^ 2 - 8) := by push_cast; ring
  rw [heq] at hraw
  have hg_6t : Nat.Coprime g (6 * t) := hcop.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  have hg_2 : Nat.Coprime g 2 := hg_6t.coprime_dvd_right ⟨3 * t, by ring⟩
  have hg_3 : Nat.Coprime g 3 := hg_6t.coprime_dvd_right ⟨2 * t, by ring⟩
  have hg_144 : Nat.Coprime g 144 := by
    have h16 : Nat.Coprime g 16 := by simpa using hg_2.pow_right 4
    have h9 : Nat.Coprime g 9 := by simpa using hg_3.pow_right 2
    simpa using h16.mul_right h9
  have hcop_int : IsCoprime (g : ℤ) (144 : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hg_144.gcd_eq_one)
  exact hcop_int.dvd_of_dvd_mul_left hraw

/-- Exact symmetry peak identity for `N = 6 * (2t + 1)` (Wave 28):
both `k = 6t` and `k = 6(t + 1)` attain `9 * (2t + 1)² - 8` (matching `P_30(12) = 217`
at `t = 2` and `P_54(24) = 721` at `t = 4`). -/
theorem P_six_mul_mid_eq (t : ℕ) :
    P (6 * (2 * t + 1)) (6 * t) = 9 * (2 * t + 1) ^ 2 - 8 ∧
    P (6 * (2 * t + 1)) (6 * (t + 1)) = 9 * (2 * t + 1) ^ 2 - 8 := by
  have h8 : 8 ≤ 9 * (2 * t + 1) ^ 2 := by
    have : 1 ≤ (2 * t + 1) ^ 2 := Nat.one_le_pow _ _ (by omega); omega
  constructor
  · unfold P
    have h1 : 6 * t ≤ 6 * (2 * t + 1) := by omega
    zify [h1, h8]; ring
  · unfold P
    have h1 : 6 * (t + 1) ≤ 6 * (2 * t + 1) := by omega
    zify [h1, h8]; ring

/-- Right-hand symmetry peak identity on the `6`-sublattice (Wave 29). -/
theorem P_six_mul_mid_eq_right (t : ℕ) :
    P (6 * (2 * t + 1)) (6 * (t + 1)) = 9 * (2 * t + 1) ^ 2 - 8 :=
  (P_six_mul_mid_eq t).2

/-- Exact difference identity on the `6`-sublattice (Wave 29):
for `j + r ≤ t`, `P (6t) (6(j+r)) - P (6t) (6j) = 36 * r * (t - 2j - r)` in `ℤ`. -/
theorem P_six_mul_diff_eq {t j r : ℕ} (hjr : j + r ≤ t) :
    (P (6 * t) (6 * (j + r)) : ℤ) - (P (6 * t) (6 * j) : ℤ) =
      36 * (r : ℤ) * ((t : ℤ) - 2 * (j : ℤ) - (r : ℤ)) := by
  have h1 : 6 * (j + r) ≤ 6 * t := by omega
  have h2 : 6 * j ≤ 6 * t := by omega
  unfold P
  push_cast [h1, h2]
  ring

/-- General distance-`6r` divisibility on the `6`-sublattice (Wave 29):
for `j + r ≤ t`, if `P (6t) (6j)` is coprime to `6t` and the gcd `g` is coprime to `r`,
then `g ∣ 9 * t^2 + 1 - 9 * r^2` in `ℤ`. -/
theorem gcd_P_six_mul_r_dvd_of_coprime {t j r : ℕ} (hjr : j + r ≤ t)
    (hcop : Nat.Coprime (P (6 * t) (6 * j)) (6 * t))
    (hcop_r : Nat.Coprime (Nat.gcd (P (6 * t) (6 * j)) (P (6 * t) (6 * (j + r)))) r) :
    ((Nat.gcd (P (6 * t) (6 * j)) (P (6 * t) (6 * (j + r))) : ℕ) : ℤ) ∣
      9 * (t : ℤ) ^ 2 + 1 - 9 * (r : ℤ) ^ 2 := by
  set g : ℕ := Nat.gcd (P (6 * t) (6 * j)) (P (6 * t) (6 * (j + r)))
  have hkd : 6 * j + 6 * r ≤ 6 * t := by omega
  have hshift := gcd_P_shift_dvd (N := 6 * t) (k := 6 * j) (d := 6 * r) hkd
  have heq_add : 6 * j + 6 * r = 6 * (j + r) := by ring
  rw [heq_add] at hshift
  have hraw : (g : ℤ) ∣ (144 * (r : ℤ) ^ 2) * (9 * (t : ℤ) ^ 2 + 1 - 9 * (r : ℤ) ^ 2) := by
    have : ((6 * r : ℕ) : ℤ) ^ 2 * (((6 * t : ℕ) : ℤ) ^ 2 + 4 - ((6 * r : ℕ) : ℤ) ^ 2) =
        (144 * (r : ℤ) ^ 2) * (9 * (t : ℤ) ^ 2 + 1 - 9 * (r : ℤ) ^ 2) := by
      push_cast; ring
    exact this ▸ hshift
  have h2 : Nat.Coprime (P (6 * t) (6 * j)) 2 := hcop.coprime_dvd_right ⟨3 * t, by ring⟩
  have h3 : Nat.Coprime (P (6 * t) (6 * j)) 3 := hcop.coprime_dvd_right ⟨2 * t, by ring⟩
  have hg_2 : Nat.Coprime g 2 := h2.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  have hg_3 : Nat.Coprime g 3 := h3.coprime_dvd_left (Nat.gcd_dvd_left _ _)
  have hg_144 : Nat.Coprime g 144 := by
    have h16 : Nat.Coprime g 16 := by simpa using hg_2.pow_right 4
    have h9 : Nat.Coprime g 9 := by simpa using hg_3.pow_right 2
    simpa using h16.mul_right h9
  have hg_r2 : Nat.Coprime g (r ^ 2) := hcop_r.pow_right 2
  have hg_all : Nat.Coprime g (144 * r ^ 2) := hg_144.mul_right hg_r2
  have hcop_int : IsCoprime (g : ℤ) ((144 * r ^ 2 : ℕ) : ℤ) :=
    Int.isCoprime_iff_gcd_eq_one.mpr (by exact_mod_cast hg_all.gcd_eq_one)
  push_cast at hcop_int
  exact hcop_int.dvd_of_dvd_mul_left hraw

/-- Cyclotomic factorization of `X^(2m) + 1` for odd `m` (Wave 29):
`X^(2m) + 1 = ∏_{d ∣ m} Φ_{4d}(X)` in `ℤ[X]`, underlying our Zsigmondy ramification bound
`|Q_ram(2 * p^(2t+1))| ≥ τ(2t + 1)` unconditionally. -/
theorem cyclotomic_two_mul_odd_eq {m : ℕ} (hm : Odd m) :
    (Polynomial.X : Polynomial ℤ) ^ (2 * m) + 1 =
      ∏ d ∈ m.divisors, Polynomial.cyclotomic (4 * d) ℤ := by
  have hm0 : m ≠ 0 := by rcases hm with ⟨k, rfl⟩; omega
  have h4pos : 0 < 4 * m := by omega
  have h2pos : 0 < 2 * m := by omega
  have h4 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one h4pos ℤ
  have h2 := Polynomial.prod_cyclotomic_eq_X_pow_sub_one h2pos ℤ
  have hfac : (Polynomial.X : Polynomial ℤ) ^ (4 * m) - 1 =
      ((Polynomial.X : Polynomial ℤ) ^ (2 * m) - 1) *
        ((Polynomial.X : Polynomial ℤ) ^ (2 * m) + 1) := by
    rw [show 4 * m = 2 * m * 2 by ring, pow_mul _ (2 * m) 2]
    ring
  have hclass : ∀ d : ℕ, d ∣ 4 * m → d ∣ 2 * m ∨ ∃ e, e ∣ m ∧ d = 4 * e := by
    intro d hd
    by_cases h4d : 4 ∣ d
    · obtain ⟨e, rfl⟩ := h4d
      exact Or.inr ⟨e, (mul_dvd_mul_iff_left (by norm_num)).mp hd, rfl⟩
    · by_cases h2d : 2 ∣ d
      · obtain ⟨d', rfl⟩ := h2d
        have hodd : ¬ 2 ∣ d' := by rintro ⟨k, rfl⟩; exact h4d ⟨k, by ring⟩
        have hc2 : Nat.Coprime d' 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
        have hd'm : d' ∣ m :=
          hc2.dvd_of_dvd_mul_left <|
            (mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp <| by
              rw [show 2 * (2 * m) = 4 * m by ring]
              exact hd
        exact Or.inl (mul_dvd_mul_left 2 hd'm)
      · have hc2 : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm
        have hc4 : Nat.Coprime d 4 := by simpa using hc2.pow_right 2
        exact Or.inl ((hc4.dvd_of_dvd_mul_left hd).trans ⟨2, by ring⟩)
  have hpart : (4 * m).divisors = (2 * m).divisors ∪ m.divisors.image (4 * ·) := by
    ext d
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hd, -⟩
      rcases hclass d hd with h | ⟨e, he, rfl⟩
      · exact Or.inl ⟨h, by omega⟩
      · exact Or.inr ⟨e, ⟨he, hm0⟩, rfl⟩
    · rintro (⟨h, -⟩ | ⟨e, ⟨he, -⟩, rfl⟩)
      · exact ⟨h.trans ⟨2, by ring⟩, by omega⟩
      · exact ⟨mul_dvd_mul_left 4 he, by omega⟩
  have hdisj : Disjoint (2 * m).divisors (m.divisors.image (4 * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd hmem
    rw [Finset.mem_image] at hmem
    obtain ⟨e, he_mem, rfl⟩ := hmem
    have he : e ∣ m := (Nat.mem_divisors.mp he_mem).1
    have hepos : 0 < e := Nat.pos_of_dvd_of_pos he (Nat.pos_of_ne_zero hm0)
    obtain ⟨t, ht⟩ := he
    obtain ⟨s, hs⟩ := (Nat.mem_divisors.mp hd).1
    have hts : t = 2 * s := by
      apply Nat.mul_left_cancel hepos
      apply Nat.mul_left_cancel (by norm_num : (0 : ℕ) < 2)
      calc 2 * (e * t) = 2 * m := by rw [ht]
        _ = 4 * e * s := hs
        _ = 2 * (e * (2 * s)) := by ring
    have htodd : Odd t := by
      have h := hm; rw [ht] at h; exact (Nat.odd_mul.mp h).2
    obtain ⟨u, hu⟩ := htodd
    omega
  have hne : (Polynomial.X : Polynomial ℤ) ^ (2 * m) - 1 ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff 0) h0
    simp [hm0] at hc
  have key : ((Polynomial.X : Polynomial ℤ) ^ (2 * m) - 1) *
        ((Polynomial.X : Polynomial ℤ) ^ (2 * m) + 1) =
      ((Polynomial.X : Polynomial ℤ) ^ (2 * m) - 1) *
        ∏ d ∈ m.divisors, Polynomial.cyclotomic (4 * d) ℤ := by
    calc ((Polynomial.X : Polynomial ℤ) ^ (2 * m) - 1) *
            ((Polynomial.X : Polynomial ℤ) ^ (2 * m) + 1)
        = (Polynomial.X : Polynomial ℤ) ^ (4 * m) - 1 := hfac.symm
      _ = ∏ d ∈ (4 * m).divisors, Polynomial.cyclotomic d ℤ := h4.symm
      _ = (∏ d ∈ (2 * m).divisors, Polynomial.cyclotomic d ℤ) *
            (∏ d ∈ m.divisors.image (4 * ·), Polynomial.cyclotomic d ℤ) := by
          rw [hpart]; exact Finset.prod_union hdisj
      _ = ((Polynomial.X : Polynomial ℤ) ^ (2 * m) - 1) *
            ∏ d ∈ m.divisors, Polynomial.cyclotomic (4 * d) ℤ := by
          rw [h2]; congr 1
          exact Finset.prod_image (fun a _ b _ hab => Nat.mul_left_cancel (by norm_num) hab)
  exact mul_left_cancel₀ hne key

/-- Halving identity for `P (2m) (2j)` (Wave 30):
for `j ≤ m`, `P (2m) (2j) = 4 * (j * (m - j)) + 1`. -/
lemma P_two_mul_two_mul {m j : ℕ} (hj : j ≤ m) :
    P (2 * m) (2 * j) = 4 * (j * (m - j)) + 1 := by
  have h : 2 * m - 2 * j = 2 * (m - j) := by omega
  unfold P
  rw [h]
  ring

/-- For all `j ≤ m`, `P (2m) (2j) ≡ 1 (mod 4)` (Wave 30). -/
theorem P_even_two_j_mod_four {m j : ℕ} (hj : j ≤ m) :
    P (2 * m) (2 * j) % 4 = 1 := by
  rw [P_two_mul_two_mul hj]
  omega

/-- For `N = 2m` with `m` odd (`N ≡ 2 mod 4`), `P (2m) (2j) ≡ 1 (mod 8)` for all `j ≤ m`
(Wave 30). -/
theorem P_two_mod_four_even_j_mod_eight {m j : ℕ} (hm : Odd m) (hj : j ≤ m) :
    P (2 * m) (2 * j) % 8 = 1 := by
  have hev : Even (j * (m - j)) := by
    rcases Nat.even_or_odd j with hj' | hj'
    · exact hj'.mul_right _
    · obtain ⟨a, ha⟩ := hm
      obtain ⟨b, hb⟩ := hj'
      have hmj : Even (m - j) := ⟨a - b, by omega⟩
      exact hmj.mul_left _
  obtain ⟨t, ht⟩ := hev
  rw [P_two_mul_two_mul hj, ht]
  omega

/-- For `N = 2m` with `m` even (`4 ∣ N`), `P (2m) (2j) % 8` is `1` when `j` is even and
`5` when `j` is odd (Wave 30). -/
theorem P_four_mul_even_j_mod_eight {m j : ℕ} (hm : Even m) (hj : j ≤ m) :
    P (2 * m) (2 * j) % 8 = if Even j then 1 else 5 := by
  by_cases hje : Even j
  · rw [ite_eq_left hje, P_two_mul_two_mul hj]
    obtain ⟨t, ht⟩ := hje.mul_right (m - j)
    rw [ht]
    omega
  · rw [ite_eq_right hje, P_two_mul_two_mul hj]
    obtain ⟨a, ha⟩ := hm
    have hjo : Odd j := Nat.not_even_iff_odd.mp hje
    obtain ⟨b, hb⟩ := hjo
    have hodd : Odd (m - j) := ⟨a - b - 1, by omega⟩
    obtain ⟨t, ht⟩ := (show Odd j from ⟨b, hb⟩).mul hodd
    rw [ht]
    omega

/-- Exact divisor-pair sumset characterization of A109905 (Wave 30):
`a n > 0` iff `n = k + m` for some `1 ≤ k ≤ m` with `k * m + 1` prime. -/
theorem a_pos_iff_exists_sum_mul_prime {n : ℕ} :
    0 < a n ↔ ∃ k m : ℕ, 1 ≤ k ∧ k ≤ m ∧ k + m = n ∧ Nat.Prime (k * m + 1) := by
  constructor
  · intro h
    rw [a_pos_iff] at h
    obtain ⟨k, hk, hkp⟩ := h
    rw [Finset.mem_Icc] at hk
    obtain ⟨hk1, hk2⟩ := hk
    refine ⟨k, n - k, hk1, by omega, by omega, ?_⟩
    simpa [P] using hkp
  · rintro ⟨k, m, hk1, hkm, hsum, hp⟩
    rw [a_pos_iff]
    refine ⟨k, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      exact ⟨hk1, by omega⟩
    · have hnk : n - k = m := by omega
      simpa [P, hnk] using hp

/-- Unbounded Hardy–Littlewood `p + r²` characterization of even A109905 zeros (Wave 31):
for all `m ≥ 1`, `a (2m) = 0` iff `m² + 1` is not of the form `p + r²` for any prime `p`
and natural number `r`. -/
theorem a_even_eq_zero_iff_ne_prime_add_sq {m : ℕ} (hm : 1 ≤ m) :
    a (2 * m) = 0 ↔ ∀ p r : ℕ, p.Prime → p + r ^ 2 ≠ m ^ 2 + 1 := by
  rw [a_eq_zero_iff]
  have hhalf : 2 * m / 2 = m := by omega
  rw [hhalf]
  constructor
  · intro h p r hp heq
    have hrm : r < m := by
      by_contra hge
      push Not at hge
      have hsq : m ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hge 2
      have := hp.two_le
      omega
    have hk_mem : m - r ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hPk : P (2 * m) (m - r) = p := by
      have hsub : 2 * m - (m - r) = m + r := by omega
      unfold P
      rw [hsub]
      have hid : (m - r) * (m + r) + r ^ 2 = m ^ 2 := by
        zify [show r ≤ m by omega]; ring
      omega
    exact h (m - r) hk_mem (hPk ▸ hp)
  · intro h k hk hpk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    refine h (P (2 * m) k) (m - k) hpk ?_
    have hsub : 2 * m - k = m + (m - k) := by omega
    unfold P
    rw [hsub]
    zify [hkm]
    ring

/-- Centered parity-matched composite characterization of A109905 zeros (Wave 31):
for all `n ≥ 2`, `a n = 0` iff `(n² + 4 - s²) / 4` is never prime for `s + 2 ≤ n` with
`s % 2 = n % 2`. -/
theorem a_zero_iff_forall_parity_composite {n : ℕ} (hn : 2 ≤ n) :
    a n = 0 ↔ ∀ s : ℕ, s + 2 ≤ n → s % 2 = n % 2 →
      ¬ ((n ^ 2 + 4 - s ^ 2) / 4).Prime := by
  rw [a_eq_zero_iff]
  constructor
  · intro h s hs hpar hpr
    set k : ℕ := (n - s) / 2
    have h2k : 2 * k = n - s := by omega
    have hk_mem : k ∈ Finset.Icc 1 (n / 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have h4 : 4 * P n k = n ^ 2 + 4 - s ^ 2 := by
      unfold P
      have hsn : s ≤ n := by omega
      have hsq : s ^ 2 ≤ n ^ 2 + 4 := by
        have := Nat.pow_le_pow_left hsn 2; omega
      zify [show k ≤ n by omega, hsq]
      have h2kz : 2 * (k : ℤ) = (n : ℤ) - (s : ℤ) := by exact_mod_cast h2k
      nlinarith [h2kz]
    have heq : (n ^ 2 + 4 - s ^ 2) / 4 = P n k := by omega
    exact h k hk_mem (heq ▸ hpr)
  · intro h k hk hpr
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2 : k ≤ n / 2 := (Finset.mem_Icc.mp hk).2
    set s : ℕ := n - 2 * k
    have h4 : 4 * P n k = n ^ 2 + 4 - s ^ 2 := by
      unfold P
      have hsn : s ≤ n := by omega
      have hsq : s ^ 2 ≤ n ^ 2 + 4 := by
        have := Nat.pow_le_pow_left hsn 2; omega
      zify [show k ≤ n by omega, hsq]
      have hsz : (s : ℤ) = (n : ℤ) - 2 * (k : ℤ) := by
        change ((n - 2 * k : ℕ) : ℤ) = (n : ℤ) - 2 * (k : ℤ)
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hsz]; ring
    have heq : (n ^ 2 + 4 - s ^ 2) / 4 = P n k := by omega
    exact h s (by omega) (by omega) (heq.symm ▸ hpr)

/-- `7` never ramifies for A109905 (Wave 31): `¬ (7 ∣ N² + 4)` for all `N`. -/
theorem seven_not_dvd_sq_add_four (N : ℕ) : ¬ (7 ∣ N ^ 2 + 4) := by
  have hm : N % 7 < 7 := Nat.mod_lt N (by norm_num)
  have hpow : (N ^ 2 + 4) % 7 = ((N % 7) ^ 2 + 4) % 7 := by
    simp [Nat.add_mod, Nat.pow_mod]
  intro hd
  have h0 : (N ^ 2 + 4) % 7 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [hpow] at h0
  interval_cases (N % 7) <;> norm_num at h0

/-- Exact `Q_out` root characterization for `q = 7` (Wave 31):
when `N % 7 = 2 ∨ N % 7 = 5`, `7 ∣ P N k` iff `(k % 7 ∈ {4, 5}, N % 7 = 2)` or
`(k % 7 ∈ {2, 3}, N % 7 = 5)`. -/
theorem seven_dvd_P_iff_of_mod_two_five {N k : ℕ} (hk : k ≤ N)
    (hN : N % 7 = 2 ∨ N % 7 = 5) :
    7 ∣ P N k ↔
      ((k % 7 = 4 ∨ k % 7 = 5) ∧ N % 7 = 2) ∨
      ((k % 7 = 2 ∨ k % 7 = 3) ∧ N % 7 = 5) := by
  have hm : k % 7 < 7 := Nat.mod_lt k (by norm_num)
  have hmod : P N k % 7 = ((k % 7) * ((N % 7 + 7 - k % 7) % 7) + 1) % 7 := by
    unfold P
    have hsub : (N - k) % 7 = (N % 7 + 7 - k % 7) % 7 := by omega
    rw [Nat.add_mod, Nat.mul_mod, hsub]
    simp [Nat.add_mod, Nat.mul_mod]
  rw [Nat.dvd_iff_mod_eq_zero, hmod]
  rcases hN with h2 | h5
  · rw [h2]; interval_cases (k % 7) <;> norm_num
  · rw [h5]; interval_cases (k % 7) <;> norm_num

/-- General non-ramification theorem for `q ≡ 3 (mod 4)` (Wave 32):
no prime `q ≡ 3 (mod 4)` ever divides `N² + 4`, so `Q_ram(N) ∩ {q ≡ 3 mod 4} = ∅`
for every `N`. -/
theorem not_dvd_sq_add_four_of_mod_four_eq_three {q : ℕ} [Fact q.Prime]
    (hq : q % 4 = 3) (N : ℕ) : ¬ (q ∣ N ^ 2 + 4) := by
  intro hdvd
  have hz : ((N ^ 2 + 4 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
  have hsq : ((N : ZMod q)) ^ 2 = -(2 : ZMod q) ^ 2 := by
    push_cast at hz; linear_combination hz
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) hq2
    omega
  have hneg1 : IsSquare (-1 : ZMod q) := by
    refine ⟨(N : ZMod q) * (2 : ZMod q)⁻¹, ?_⟩
    have hmul : ((N : ZMod q) * (2 : ZMod q)⁻¹) ^ 2 = -1 := by
      rw [mul_pow, hsq]
      field_simp [h2ne]
    simpa [pow_two] using hmul.symm
  have hne : q % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hneg1
  exact hne hq

/-- `11` never ramifies for A109905 (Wave 32). -/
theorem eleven_not_dvd_sq_add_four (N : ℕ) : ¬ (11 ∣ N ^ 2 + 4) := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  exact not_dvd_sq_add_four_of_mod_four_eq_three (by norm_num) N

/-- `19` never ramifies for A109905 (Wave 32). -/
theorem nineteen_not_dvd_sq_add_four (N : ℕ) : ¬ (19 ∣ N ^ 2 + 4) := by
  have : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact not_dvd_sq_add_four_of_mod_four_eq_three (by norm_num) N

/-- Every prime divisor `p ≥ 5` of `n` contributes at least `p - 2` to `survFactor n`
(Wave 32, foundation of `max {n : survFactor n ≤ B} = Θ(B (loglog B)²)`). -/
theorem survFactor_dvd_prime_le {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hpn : p ∣ n) (hp5 : 5 ≤ p) : p - 2 ≤ survFactor n := by
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩
  have hp2 : p ≠ 2 := by omega
  have hsplit := survFactor_split_odd n p hp_mem hp2
  rw [hsplit]
  have h2 := one_le_survTwoPart n
  have hrest := one_le_survOddProd n ((n.primeFactors.erase 2).erase p)
    (Finset.erase_subset _ _)
  have hpow : 1 ≤ p ^ (n.factorization p - 1) := Nat.one_le_pow _ _ hp.pos
  have hprod_ge : p - 2 ≤ p ^ (n.factorization p - 1) * (p - 2) := by
    calc p - 2 = 1 * (p - 2) := (one_mul _).symm
      _ ≤ p ^ (n.factorization p - 1) * (p - 2) := Nat.mul_le_mul_right _ hpow
  calc p - 2 ≤ p ^ (n.factorization p - 1) * (p - 2) := hprod_ge
    _ = 1 * (p ^ (n.factorization p - 1) * (p - 2)) * 1 := by ring
    _ ≤ (if 2 ∣ n then 2 ^ (n.factorization 2 - 1) else 1) *
          (p ^ (n.factorization p - 1) * (p - 2)) *
          ∏ q ∈ (n.primeFactors.erase 2).erase p, q ^ (n.factorization q - 1) * (q - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) hrest

/-- Full local odd-prime-power factor lower bound on `survFactor n` (Wave 33). -/
theorem survFactor_prime_pow_le {n p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (hpn : p ∣ n) (hp2 : p ≠ 2) :
    p ^ (n.factorization p - 1) * (p - 2) ≤ survFactor n :=
  survOdd_term_le_survFactor n p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩) hp2

/-- Full 2-adic factor lower bound on `survFactor n` (Wave 33). -/
theorem survFactor_two_pow_le {n : ℕ} (h2 : 2 ∣ n) :
    2 ^ (n.factorization 2 - 1) ≤ survFactor n := by
  unfold survFactor
  rw [ite_eq_left h2]
  have hrest := one_le_survOddProd n (n.primeFactors.erase 2) (Finset.Subset.refl _)
  calc 2 ^ (n.factorization 2 - 1)
      = 2 ^ (n.factorization 2 - 1) * 1 := (mul_one _).symm
    _ ≤ 2 ^ (n.factorization 2 - 1) *
          ∏ q ∈ n.primeFactors.erase 2, q ^ (n.factorization q - 1) * (q - 2) :=
        Nat.mul_le_mul_left _ hrest

/-- Full 3-adic factor lower bound on `survFactor n` (Wave 33). -/
theorem survFactor_three_pow_le {n : ℕ} (hn : 2 ≤ n) (h3 : 3 ∣ n) :
    3 ^ (n.factorization 3 - 1) ≤ survFactor n := by
  have h := survFactor_prime_pow_le hn (by norm_num : Nat.Prime 3) h3 (by norm_num)
  simpa using h

/-- `23` never ramifies for A109905 (Wave 33). -/
theorem twentythree_not_dvd_sq_add_four (N : ℕ) : ¬ (23 ∣ N ^ 2 + 4) := by
  have : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  exact not_dvd_sq_add_four_of_mod_four_eq_three (by norm_num) N

/-- Exact finite-interval hit bound for ramified primes `q ∈ Q_ram(N)` (Wave 33):
every odd prime `q ∣ N² + 4` hits at most one residue class mod `q`, hence at most
`N / (2 * q) + 1` values of `k ∈ [1, ⌊N / 2⌋]` (half the `Q_out` bound). -/
theorem card_ram_hit_le_interval_bound {N q : ℕ} [Fact q.Prime] (hodd : q ≠ 2)
    (hram : q ∣ N ^ 2 + 4) :
    ((Finset.Icc 1 (N / 2)).filter fun k => q ∣ P N k).card ≤ N / (2 * q) + 1 := by
  have hqp : q.Prime := Fact.out
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h2
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
    have hle := Nat.le_of_dvd (by norm_num) hq2
    have := hqp.two_le
    omega
  have hD : ((N ^ 2 + 4 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hram
  let r : ℕ := ((N : ZMod q) * (2 : ZMod q)⁻¹).val
  have hsub : (Finset.Icc 1 (N / 2)).filter (fun k => q ∣ P N k) ⊆
      (Finset.Icc 1 (N / 2)).filter (fun k => k % q = r) := by
    intro k hk
    simp only [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have hkn : k ≤ N := by have := (Finset.mem_Icc.mp hk.1).2; omega
    have hkz : (P N k : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hk.2
    have hsq : ((2 : ZMod q) * (k : ZMod q) - (N : ZMod q)) ^ 2 = 0 := by
      have e : (P N k : ZMod q) = (k : ZMod q) * ((N : ZMod q) - (k : ZMod q)) + 1 := by
        unfold P; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hkn]; norm_num
      rw [e] at hkz
      push_cast at hD
      linear_combination hD - 4 * hkz
    have hlin : (2 : ZMod q) * (k : ZMod q) = (N : ZMod q) :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hkz_eq : (k : ZMod q) = (N : ZMod q) * (2 : ZMod q)⁻¹ := by
      calc (k : ZMod q) = (2 : ZMod q)⁻¹ * ((2 : ZMod q) * (k : ZMod q)) := by
            field_simp [h2ne]
        _ = (2 : ZMod q)⁻¹ * (N : ZMod q) := by rw [hlin]
        _ = (N : ZMod q) * (2 : ZMod q)⁻¹ := mul_comm _ _
    have hval := congrArg ZMod.val hkz_eq
    simpa [r, ZMod.val_natCast] using hval
  have hbound := card_Icc_mod_eq_le (N / 2) q r hqp.pos
  rw [Nat.div_div_eq_div_mul] at hbound
  exact (Finset.card_le_card hsub).trans hbound

/-- Exact degree-3 polynomial adjoint `q₂(s) = s³ - 6s² + 9s - 8/3` for the
Diamond–Halberstam–Richert `κ = 2` sieve (Wave 34p). -/
noncomputable def dhrQ2 (s : ℝ) : ℝ := s ^ 3 - 6 * s ^ 2 + 9 * s - 8 / 3

/-- Exact differential-difference identity for the DHR `κ = 2` polynomial adjoint
`q₂(s)`: `s · q₂'(s) - q₂(s) - 2 · q₂(s + 1) = 0` for all `s ∈ ℝ` (Wave 34p). -/
theorem dhr_k2_q2_adjoint_identity (s : ℝ) :
    s * (3 * s ^ 2 - 12 * s + 9) - dhrQ2 s - 2 * dhrQ2 (s + 1) = 0 := by
  unfold dhrQ2
  ring

/-- `q₂(s)` is strictly positive for all `s ≥ 4` (in particular on `[β₂, ∞)` since
`β₂ ≈ 4.266450`) (Wave 34p). -/
theorem dhr_k2_q2_pos_of_ge_four {s : ℝ} (hs : 4 ≤ s) : 0 < dhrQ2 s := by
  unfold dhrQ2
  have ht : 0 ≤ s - 4 := by linarith
  have heq : s ^ 3 - 6 * s ^ 2 + 9 * s - 8 / 3 =
      (s - 4) ^ 3 + 6 * (s - 4) ^ 2 + 9 * (s - 4) + 4 / 3 := by ring
  rw [heq]
  nlinarith [sq_nonneg (s - 4)]

/-- Exact conservation-law weight positivity: for `4 ≤ α` and `α - 1 ≤ s`,
both `q₂(α) > 0` and `q₂(s + 1) > 0` (Wave 34p). -/
theorem dhr_k2_q2_conservation_weights_pos {α s : ℝ} (hα : 4 ≤ α) (hs : α - 1 ≤ s) :
    0 < dhrQ2 α ∧ 0 < dhrQ2 (s + 1) :=
  ⟨dhr_k2_q2_pos_of_ge_four hα, dhr_k2_q2_pos_of_ge_four (by linarith)⟩

/-- Exact ramification characterization for odd primes (Wave 38p):
an odd prime `q` divides `N² + 4` for some `N : ℕ` if and only if `q % 4 ≠ 3`
(i.e. `q ≡ 1 (mod 4)`). -/
theorem exists_dvd_sq_add_four_iff_mod_four_ne_three {q : ℕ} [Fact q.Prime] :
    (∃ N : ℕ, q ∣ N ^ 2 + 4) ↔ q % 4 ≠ 3 := by
  constructor
  · rintro ⟨N, hN⟩ h3
    exact not_dvd_sq_add_four_of_mod_four_eq_three h3 N hN
  · intro hne
    obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := q)).mpr hne
    refine ⟨(2 * r).val, ?_⟩
    have hz : (((2 * r).val ^ 2 + 4 : ℕ) : ZMod q) = 0 := by
      push_cast
      have hcast : ((2 * r).val : ZMod q) = 2 * r := ZMod.natCast_zmod_val (2 * r)
      rw [hcast, mul_pow]
      have hr2 : r ^ 2 = -1 := by simpa [pow_two] using hr.symm
      rw [hr2]
      ring
    exact (ZMod.natCast_eq_zero_iff _ q).mp hz

/-- Exact Vieta relations for distinct roots of `P N k ≡ 0 (mod q)` (Wave 38p):
for any prime `q` and any two distinct `k₁, k₂ : ZMod q` with `k₁(N - k₁) + 1 = 0`
and `k₂(N - k₂) + 1 = 0`, we have `k₁ + k₂ = N`, `k₁ * k₂ = -1`, `k₁ ≠ 0`, and `k₂ ≠ 0`. -/
theorem vieta_roots_mod_prime {q : ℕ} [Fact q.Prime] (N : ZMod q)
    {k₁ k₂ : ZMod q} (hne : k₁ ≠ k₂)
    (h1 : k₁ * (N - k₁) + 1 = 0) (h2 : k₂ * (N - k₂) + 1 = 0) :
    k₁ + k₂ = N ∧ k₁ * k₂ = -1 ∧ k₁ ≠ 0 ∧ k₂ ≠ 0 := by
  have hdiff : (k₁ - k₂) * (N - k₁ - k₂) = 0 := by linear_combination h1 - h2
  have hsum : k₁ + k₂ = N := by
    have h0 := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne)
    linear_combination -h0
  have hprod : k₁ * k₂ = -1 := by
    have e : k₁ * (N - k₁) = k₁ * k₂ := by rw [← hsum]; ring
    linear_combination h1 - e
  have hk1 : k₁ ≠ 0 := by
    intro hz; rw [hz, zero_mul] at hprod; exact one_ne_zero (by linear_combination hprod)
  have hk2 : k₂ ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hprod; exact one_ne_zero (by linear_combination hprod)
  exact ⟨hsum, hprod, hk1, hk2⟩

/-- Exact `Q_in` divisibility criterion for `q = 5` on `N = 30 * m` (Wave 38p):
for `k ≤ 30 * m`, `5 ∣ P (30 * m) k ↔ k % 5 = 1 ∨ k % 5 = 4`. -/
theorem five_dvd_P_thirty_mul_iff {m k : ℕ} (hk : k ≤ 30 * m) :
    5 ∣ P (30 * m) k ↔ k % 5 = 1 ∨ k % 5 = 4 := by
  have hdvd : 5 ∣ P (30 * m) k ↔ (P (30 * m) k : ZMod 5) = 0 :=
    (ZMod.natCast_eq_zero_iff (P (30 * m) k) 5).symm
  have hcast : (P (30 * m) k : ZMod 5) = 1 - (k : ZMod 5) ^ 2 := by
    unfold P
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk]
    have h30 : ((30 * m : ℕ) : ZMod 5) = 0 :=
      (ZMod.natCast_eq_zero_iff (30 * m) 5).mpr ⟨6 * m, by ring⟩
    push_cast at h30 ⊢
    rw [h30]; ring
  rw [hdvd, hcast]
  have hm : k % 5 < 5 := Nat.mod_lt k (by norm_num)
  have hmod : (k : ZMod 5) = ((k % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod k 5).symm
  rw [hmod]
  interval_cases (k % 5) <;> decide

/-- Exact `Q_out` root table for `q = 11` (Wave 38p):
for `k ≤ N`, when `N % 11 = 1 ∨ N % 11 = 4 ∨ N % 11 = 7 ∨ N % 11 = 10`,
`11 ∣ P N k` holds on the exact pairs `{4,8}`, `{6,9}`, `{2,5}`, `{3,7}` respectively. -/
theorem eleven_dvd_P_iff_of_Q_out {N k : ℕ} (hk : k ≤ N)
    (hN : N % 11 = 1 ∨ N % 11 = 4 ∨ N % 11 = 7 ∨ N % 11 = 10) :
    11 ∣ P N k ↔
      (N % 11 = 1 ∧ (k % 11 = 4 ∨ k % 11 = 8)) ∨
      (N % 11 = 4 ∧ (k % 11 = 6 ∨ k % 11 = 9)) ∨
      (N % 11 = 7 ∧ (k % 11 = 2 ∨ k % 11 = 5)) ∨
      (N % 11 = 10 ∧ (k % 11 = 3 ∨ k % 11 = 7)) := by
  have hdvd : 11 ∣ P N k ↔ (P N k : ZMod 11) = 0 :=
    (ZMod.natCast_eq_zero_iff (P N k) 11).symm
  have hcast : (P N k : ZMod 11) =
      (k : ZMod 11) * ((N : ZMod 11) - (k : ZMod 11)) + 1 := by
    unfold P; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk]; norm_num
  rw [hdvd, hcast, ← ZMod.natCast_mod k 11, ← ZMod.natCast_mod N 11]
  have hm : k % 11 < 11 := Nat.mod_lt k (by norm_num)
  rcases hN with h | h | h | h <;> rw [h] <;> interval_cases (k % 11) <;> decide

/-- Exact `Q_ram` double-root characterization for `q = 13` (Wave 39p):
for `k ≤ N`, when `N % 13 = 3 ∨ N % 13 = 10`, `13 ∣ P N k` iff `k % 13 = 8` (at `3`)
or `k % 13 = 5` (at `10`). -/
theorem thirteen_dvd_P_iff_of_Q_ram {N k : ℕ} (hk : k ≤ N)
    (hN : N % 13 = 3 ∨ N % 13 = 10) :
    13 ∣ P N k ↔ (N % 13 = 3 ∧ k % 13 = 8) ∨ (N % 13 = 10 ∧ k % 13 = 5) := by
  have hdvd : 13 ∣ P N k ↔ (P N k : ZMod 13) = 0 :=
    (ZMod.natCast_eq_zero_iff (P N k) 13).symm
  have hcast : (P N k : ZMod 13) =
      (k : ZMod 13) * ((N : ZMod 13) - (k : ZMod 13)) + 1 := by
    unfold P; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk]; norm_num
  rw [hdvd, hcast, ← ZMod.natCast_mod k 13, ← ZMod.natCast_mod N 13]
  have hm : k % 13 < 13 := Nat.mod_lt k (by norm_num)
  rcases hN with h | h <;> rw [h] <;> interval_cases (k % 13) <;> decide

/-- Exact `Q_out` root table for `q = 13` (Wave 39p):
for `k ≤ N`, when `N % 13 ∈ {5, 6, 7, 8}`, `13 ∣ P N k` holds on the exact pairs
`{7,11}`, `{9,10}`, `{3,4}`, `{2,6}` respectively. -/
theorem thirteen_dvd_P_iff_of_Q_out {N k : ℕ} (hk : k ≤ N)
    (hN : N % 13 = 5 ∨ N % 13 = 6 ∨ N % 13 = 7 ∨ N % 13 = 8) :
    13 ∣ P N k ↔
      (N % 13 = 5 ∧ (k % 13 = 7 ∨ k % 13 = 11)) ∨
      (N % 13 = 6 ∧ (k % 13 = 9 ∨ k % 13 = 10)) ∨
      (N % 13 = 7 ∧ (k % 13 = 3 ∨ k % 13 = 4)) ∨
      (N % 13 = 8 ∧ (k % 13 = 2 ∨ k % 13 = 6)) := by
  have hdvd : 13 ∣ P N k ↔ (P N k : ZMod 13) = 0 :=
    (ZMod.natCast_eq_zero_iff (P N k) 13).symm
  have hcast : (P N k : ZMod 13) =
      (k : ZMod 13) * ((N : ZMod 13) - (k : ZMod 13)) + 1 := by
    unfold P; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk]; norm_num
  rw [hdvd, hcast, ← ZMod.natCast_mod k 13, ← ZMod.natCast_mod N 13]
  have hm : k % 13 < 13 := Nat.mod_lt k (by norm_num)
  rcases hN with h | h | h | h <;> rw [h] <;> interval_cases (k % 13) <;> decide

/-- Exact `Q_ram` double-root characterization for `q = 17` (Wave 39p):
for `k ≤ N`, when `N % 17 = 8 ∨ N % 17 = 9`, `17 ∣ P N k` iff `k % 17 = 4` (at `8`)
or `k % 17 = 13` (at `9`). -/
theorem seventeen_dvd_P_iff_of_Q_ram {N k : ℕ} (hk : k ≤ N)
    (hN : N % 17 = 8 ∨ N % 17 = 9) :
    17 ∣ P N k ↔ (N % 17 = 8 ∧ k % 17 = 4) ∨ (N % 17 = 9 ∧ k % 17 = 13) := by
  have hdvd : 17 ∣ P N k ↔ (P N k : ZMod 17) = 0 :=
    (ZMod.natCast_eq_zero_iff (P N k) 17).symm
  have hcast : (P N k : ZMod 17) =
      (k : ZMod 17) * ((N : ZMod 17) - (k : ZMod 17)) + 1 := by
    unfold P; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk]; norm_num
  rw [hdvd, hcast, ← ZMod.natCast_mod k 17, ← ZMod.natCast_mod N 17]
  have hm : k % 17 < 17 := Nat.mod_lt k (by norm_num)
  rcases hN with h | h <;> rw [h] <;> interval_cases (k % 17) <;> decide

/-- Complete `Q_in` characterization for any prime `q ∣ N` (Wave 39p):
for `k ≤ N`, `q ∣ P N k ↔ (k : ZMod q) = 1 ∨ (k : ZMod q) = -1`. -/
theorem dvd_P_iff_pm_one_of_prime_dvd_n {q N k : ℕ} [Fact q.Prime]
    (hqN : q ∣ N) (hk : k ≤ N) :
    q ∣ P N k ↔ (k : ZMod q) = 1 ∨ (k : ZMod q) = -1 := by
  have hdvd : q ∣ P N k ↔ (P N k : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff (P N k) q).symm
  have hN0 : (N : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff N q).mpr hqN
  have hcast : (P N k : ZMod q) = (1 - (k : ZMod q)) * (1 + (k : ZMod q)) := by
    unfold P
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk, hN0]
    norm_num
    ring
  rw [hdvd, hcast, mul_eq_zero]
  constructor
  · rintro (h | h)
    · left; linear_combination -h
    · right; linear_combination h
  · rintro (h | h)
    · left; rw [h]; ring
    · right; rw [h]; ring

end ProofGen.A109905
