module

public import ProofGen.A109905.Divisibility
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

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

end ProofGen.A109905
