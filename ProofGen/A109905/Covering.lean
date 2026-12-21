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

end ProofGen.A109905
