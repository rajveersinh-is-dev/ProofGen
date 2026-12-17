module

public import ProofGen.Erdos479.Phase170NotAvgCheb
public import ProofGen.Erdos479.Phase45Isolation
public import ProofGen.Erdos479.Phase79Continuation
public import ProofGen.Erdos479.Phase90IdealCounting
public import ProofGen.Erdos479.Phase95SubfieldBridge

/-!
# Erdős Problem 479: Phase 220 — the `ℓ = 3` cubic sums via fixed-field PIT

## Exact target (quoted)

`CubicCharSumSmall170 k` (`Phase170NotAvgCheb.lean:457-461`, `k ≠ 0`):
eventually
`Σ_{j∈{1,2,4,5}} ‖kummerCharSum169 X 3 4 (E4' 3 k) j‖ ≤ (1/25)·X/logX`,
which Phase 170 reduces to the split lower bound
`ℓ3SplitLowerHyp170 k` and hence to
`¬AveragedChebotarevHypFour k`.  The task (K1/K3 of the Kummer hunt):
characterize the `ℓ = 3` split condition by `p mod 9` plus the cubic
character of `2`, and use the tree's fixed-field PIT
(Phase 90 `idealCountingHyp_proved` + Phase 79 continuation +
Phase 45 isolation) at the fixed field `M4 3 k = ℚ(ζ₆, 4^{1/6})`
(a degree-6 field over `ℚ(ζ₆) = ℚ(ω)`, i.e. the `ℚ(ω, ∛2)` of the
Eisenstein template) to discharge the cubic bound — with whatever
rate the tree actually has.

## What is proved here (Tier B: qualitative count + exact gap)

1. **Mod-9 / cubic-character characterization (Tier C, complete).**
   Outside `E4' 3 k`, for prime `p`:
   `splitCompletely (M4 3 k) p ↔ 6 ∣ p−1 ∧ (2 : ZMod p)^((p−1)/3) = 1`
   (`splitCompletely_M4_three_iff_cubic220`), since
   `4^((p−1)/6) = 2^((p−1)/3)` when `6 ∣ p−1`.  The congruence part is
   finite: `6 ∣ p−1` forces `p % 9 ∈ {1, 4, 7}`.  But **no condition on
   `p % 9` decides the cubic part**: `p = 7` (non-residue) and
   `p = 43` (residue) are both `≡ 7 (mod 9)`, both prime, both
   `≡ 1 (mod 6)` (`not_exists_mod9_decides_cubic220`; the two finite
   pow checks are Phase 170's).  The cubic residuacity of `2` is a
   condition in the fixed degree-3 Kummer extension over `ℚ(ω)`,
   not a Dirichlet/AP condition over `ℚ` — exactly the
   `ℚ(ω)`-reciprocity content of the literature template.  No
   Eisenstein reciprocity is formalized here; the tree's PIT for
   `M4 3 k` itself supplies the density (item 3), which is the
   fixed-field Chebotarev input the template needs at `ℓ = 3`.

2. **`S_j` symmetries at `a = 4` (from `powResidueVal169_spec` alone).**
   Each term satisfies `z³ = 1`, so `S_{j+3} = S_j` (`S₄ = S₁`,
   `S₅ = S₂`), `‖z‖ = 1`, `conj z = z²`, hence `S₂ = conj S₁`,
   `‖S₂‖ = ‖S₄‖ = ‖S₅‖ = ‖S₁‖`, and
   `Σ_{j∈{1,2,4,5}} ‖S_j‖ = 4‖S₁‖`, while the *signed* sum collapses:
   `Σ_{j∈{1,2,4,5}} S_j = 4·(Re S₁)` (as a complex cast).  Combined
   with `elemSplit_M4_three170`, the nonexceptional split count is
   `AP/3 + (2/3)·Re S₁` (`elemSplit_M4_three_real220`).  Only the real
   part enters the split count; the norm sum `4‖S₁‖` also sees
   `Im S₁`.

3. **Exact degree + PIT density (the qualitative count).**
   `[M4 3 k : ℚ] = 6` (`finrank_M4_three220CU`): the tower
   `ℚ ⊆ Fcyc 3 1 k = ℚ(ζ₆)` (degree `φ(6) = 2`) `⊆ M4 3 k`, with
   `[M4 : Fcyc] = 3` from `finrank_adjoin_prime_pow_order` applied to
   `y = α²`, `y³ = 4`, plus the elementary upper bound
   `α = ±y²/2 ∈ Fcyc⟮y⟯` (since `(α³)² = 4` forces `α³ = ±2`).
   Phase 90 counting + Phase 79 PIT give
   `PrimeIdealTheoremHyp (M4 3 k)` unconditionally
   (`primeIdealTheoremHyp_M4_three220CU`), and Phase 45 isolation
   (`tendsto_split_density`, `isGalois_M4`) gives split density
   `1/6`: `#{p ≤ X split in M4 3 k} · logX/X → 1/6`.  Modulo the
   `≤ 2` exceptions, the cubic-residue AP count
   `#{p ∈ AP₆ : 2^((p−1)/3) = 1 in ZMod p}` satisfies
   `count · logX/X → 1/6`, i.e. `count/APcount → 1/3`
   (`tendsto_cubicResidueAP220`, `ratio220`); the non-residue count
   is the complementary `1/3·X/logX` scale.  In words: among primes
   `p ≡ 1 (mod 6)`, the cubic character of `2` takes the value `1`
   for asymptotically one third, qualitatively — no rate.

4. **`Re S₁ = o(X/logX)` and unconditional `¬AveragedChebotarevHypFour`.**
   Items 2+3 with Phase 170's AP count (`→ 1/2` on the `logX/X`
   scale) give `(Re S₁)·logX/X → 0` (`tendsto_re_S1_mul_log_div220`),
   hence eventually `|Re S₁| ≤ (1/100)·X/logX` (the named
   `CubicReSmall220CU`), and feeding the coefficients
   `49/300 − (2/3)(1/100) = 47/300 = 1/6 − 1/100` into
   `splitM4_three_ge170`'s real-part form yields
   `ℓ3SplitLowerHyp170 k` **unconditionally** for `k ≠ 0`
   (`ℓ3SplitLowerHyp170_proved220`), hence
   `¬AveragedChebotarevHypFour k` (`not_Averaged..._proved220`).

## The exact gap for `CubicCharSumSmall170` as stated (norm form)

`CubicCharSumSmall170 k` is **not** discharged here, and the
obstruction is now precise (three independent layers):

- **Rate.** The tree's PIT for `ζ_K` is qualitative (`ψ_K ~ x`, no
  error term: Phase 90 counting gives `θ = 1−1/d` continuation, but
  no Newman-type rate for Dedekind zetas is in the tree).  The sharp
  width of Phase 219 (`exists_sharpWidth173_unconditional219`) is a
  zero-free region for the **Riemann** `ζ` over `ℚ` only
  (`SharpWidth173` in `Phase219LogPrincipal.lean`); there is no
  Dedekind-`ζ_K` ZFR/rate for `K = ℚ(ω)` or `K = M4 3 k` in the tree
  (checked: no `psiK` rate theorem).  So the available rate is
  exactly `o(X/logX)` for `Re S₁` — sufficient for the
  `(1/25)·X/logX` threshold in its real-part form, but **not**
  `O(X/(logX)²)`, and no `O(X·exp(−c√logX))` bound follows.
- **Imaginary part / choice of cube root.** By item 2 the norm sum
  is `4‖S₁‖`.  `powResidueVal169` is only characterized by
  `powResidueVal169_spec` (`z⁶ = 1`, `z = 1 ↔` residue, `z³ = 1` for
  `a = 4`): per prime `p` the choice between `ω` and `ω²` for a
  non-residue is **not** pinned by the spec (it depends on the
  chosen generator of `(ZMod p)ˣ` in `exists_powResidueVal169`).
  Proved formally below (`exists_admissible_not_cubic_bound220`):
  the always-`ω` admissible value satisfies every spec clause yet
  its norm sum is `≥ (49/50)·X/logX` eventually, so no
  `C·X/(logX)²` bound for it exists.
  The split count (hence `Re S₁`) is insensitive to this choice;
  `‖S₁‖` is not.  Equidistribution of the two nonprincipal values
  is a *relative* statement over `ℚ(ω)` (Frobenius in
  `ℚ(ω,∛2)/ℚ(ω)`, or equivalently cubic reciprocity identifying
  `(2/p)₃` with a fixed ray-class character over `ℚ(ω)`), neither
  of which is in the tree (Phase 45 isolation is over `ℚ` and sees
  only the conjugacy class `{ω, ω²}` lumped together).  A canonical
  ℂ-valued cubic symbol `(2/p)₃` would first require the
  Eisenstein reciprocity identification the literature template
  (K1) proposes — a multi-phase build, not attempted here.
- **Consequence.** What is proved is the signed/real form at
  density strength, which is exactly what the downstream consumer
  (`ℓ3SplitLowerHyp170` via `splitM4_three_ge170`'s real part)
  uses.  The norm form `CubicCharSumSmall170` remains open as
  stated for the `powResidueVal169` term; discharging it needs
  (i) a canonical-symbol identification (reciprocity over `ℚ(ω)`),
  (ii) relative Chebotarev / Hecke equidistribution over `ℚ(ω)`
  separating `ω` from `ω²`, and (iii) only if the
  `X/(logX)²` weak threshold is wanted, a quantitative
  Dedekind-zeta rate.  Tier A for the norm statement is therefore
  **not** claimed; Tier B (qualitative count + exact gap) is.

No infinitude is claimed; Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## Tier C: the `ℓ = 3` split condition = mod-6 congruence + cubic condition -/

/-- The cubic-residue predicate for `2` at a prime `p`: `2` is a
cubic residue mod `p` in the sense `2^((p−1)/3) = 1` in `ZMod p`
(the `ℓ = 3`, `a = 2` Kummer condition; for `p ≡ 1 (mod 3)` this is
`(2/p)₃ = 1` for every choice of cube root). -/
def cubicResidueTwo220 (p : ℕ) : Prop :=
  (2 : ZMod p) ^ ((p - 1) / 3) = 1

/-- When `6 ∣ p − 1`, the `M4` power condition for `a = 4` is the
cubic condition for `a = 2`: `4^((p−1)/6) = 2^((p−1)/3)`. -/
theorem four_pow_eq_cubic220 {p : ℕ} (h6 : 6 ∣ p - 1) :
    (4 : ZMod p) ^ ((p - 1) / 6) = (2 : ZMod p) ^ ((p - 1) / 3) := by
  obtain ⟨c, hc⟩ := h6
  have h6eq : (p - 1) / 6 = c := by omega
  have h3eq : (p - 1) / 3 = 2 * c := by omega
  rw [h6eq, h3eq]
  have h4 : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
  rw [h4, ← pow_mul]

/-- **`ℓ = 3` split characterization (Tier C):** outside `E4' 3 k`,
`M4 3 k` splits completely at prime `p` iff `6 ∣ p − 1` (the
finite-modulus/AP part: `p % 9 ∈ {1,4,7}` below) **and** `2` is a
cubic residue mod `p` (the cubic-character part, not determined by
any modulus over `ℚ` — see `not_exists_mod9_decides_cubic220`). -/
theorem splitCompletely_M4_three_iff_cubic220 {k : ℤ} (hk : k ≠ 0)
    {p : ℕ} (hp : p.Prime) (hpE : p ∉ E4' 3 k) :
    splitCompletely (M4 3 k) p ↔ 6 ∣ p - 1 ∧ cubicResidueTwo220 p := by
  rw [splitCompletely_M4_iff_twoMul (by norm_num) hk hp hpE]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [cubicResidueTwo220, ← four_pow_eq_cubic220 h1]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [four_pow_eq_cubic220 h1]
    exact h2

/-- The finite-modulus part: `6 ∣ p − 1` forces `p % 9 ∈ {1, 4, 7}`
(the residues `≡ 1 (mod 3)`).  No further restriction mod `9` is
available for the cubic condition (next theorem). -/
theorem mod9_of_six_dvd220 {p : ℕ} (hp : 1 ≤ p) (h6 : 6 ∣ p - 1) :
    p % 9 = 1 ∨ p % 9 = 4 ∨ p % 9 = 7 := by
  obtain ⟨c, hc⟩ := h6
  omega

/-- **Finite-modulus impossibility at `ℓ = 3` (Tier C, proved):**
no predicate depending only on `p % 9` can decide cubic
residuacity of `2` at primes `≡ 1 (mod 6)`.  Witnesses: `p = 7`
(`2² = 4 ≢ 1 (mod 7)`, non-residue) and `p = 43`
(`2¹⁴ ≡ 1 (mod 43)`, residue), both prime, both `≡ 7 (mod 9)`,
both `≡ 1 (mod 6)` (Phase 170 finite checks). -/
theorem not_exists_mod9_decides_cubic220 :
    ¬ ∃ P : ℕ → Prop,
      (∀ a b : ℕ, a % 9 = b % 9 → (P a ↔ P b)) ∧
      ∀ p : ℕ, p.Prime → 6 ∣ p - 1 → (P p ↔ cubicResidueTwo220 p) := by
  rintro ⟨P, hdet, hequiv⟩
  have h7 : ¬ cubicResidueTwo220 7 := by
    rw [cubicResidueTwo220]
    decide
  have h43 : cubicResidueTwo220 43 := by
    rw [cubicResidueTwo220]
    decide
  have hdet74 : P 7 ↔ P 43 := hdet 7 43 (by decide)
  have hP43 : P 43 := (hequiv 43 (by norm_num) (by norm_num)).mpr h43
  have hP7 : P 7 := hdet74.mpr hP43
  exact h7 ((hequiv 7 (by norm_num) (by norm_num)).mp hP7)

/-! ## `S_j` symmetries at `ℓ = 3`, `a = 4` (from the spec alone) -/

/-- Periodicity for `a = 4`: `S_{j+ℓ} = S_j` at every prime level
`ℓ`, since each term satisfies `z^ℓ = 1`
(`powResidueVal169_spec` clause 3). -/
theorem kummerCharSum169_four_periodic220 {X ℓ : ℕ} {k : ℤ}
    (hℓ : ℓ.Prime) (j : ℕ) :
    kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) (j + ℓ) =
      kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j := by
  unfold kummerCharSum169
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha : ((4 : ℤ) : ZMod p) ≠ 0 :=
    four_intCast_ne_zero_of_not_mem_E4' hℓ k hpprime hpE
  have hzℓ := (powResidueVal169_spec p ℓ (4 : ℤ) hℓ.pos hpprime hdvd ha).2.2 rfl
  rw [pow_add, hzℓ, mul_one]

/-- Per-term norm at `ℓ = 3`, `a = 4`: `‖z‖ = 1` from `z³ = 1`. -/
theorem norm_powResidueVal169_four_three220 {X : ℕ} {k : ℤ} {p : ℕ}
    (hp : p ∈ apFinset169 X 3 (E4' 3 k)) :
    ‖powResidueVal169 p 3 (4 : ℤ)‖ = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha : ((4 : ℤ) : ZMod p) ≠ 0 :=
    four_intCast_ne_zero_of_not_mem_E4' (by norm_num) k hpprime hpE
  have hz3 := (powResidueVal169_spec p 3 (4 : ℤ) (by norm_num) hpprime hdvd ha).2.2 rfl
  set z := powResidueVal169 p 3 (4 : ℤ) with hzdef
  have hnorm3 : ‖z‖ ^ 3 = 1 := by
    rw [← norm_pow, hz3, norm_one]
  have hnn : (0 : ℝ) ≤ ‖z‖ := norm_nonneg z
  have hfact : (‖z‖ - 1) * (‖z‖ ^ 2 + ‖z‖ + 1) = 0 := by
    have h : (‖z‖ - 1) * (‖z‖ ^ 2 + ‖z‖ + 1) = ‖z‖ ^ 3 - 1 := by ring
    rw [h, hnorm3, sub_self]
  rcases mul_eq_zero.mp hfact with h | h
  · linarith
  · have hpos : (0 : ℝ) < ‖z‖ ^ 2 + ‖z‖ + 1 := by positivity
    linarith

/-- Per-term conjugate at `ℓ = 3`, `a = 4`: `conj z = z²`
(`‖z‖ = 1` and `z³ = 1`). -/
theorem conj_powResidueVal169_four_three220 {X : ℕ} {k : ℤ} {p : ℕ}
    (hp : p ∈ apFinset169 X 3 (E4' 3 k)) :
    (starRingEnd ℂ) (powResidueVal169 p 3 (4 : ℤ)) =
      (powResidueVal169 p 3 (4 : ℤ)) ^ 2 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha : ((4 : ℤ) : ZMod p) ≠ 0 :=
    four_intCast_ne_zero_of_not_mem_E4' (by norm_num) k hpprime hpE
  have hz3 := (powResidueVal169_spec p 3 (4 : ℤ) (by norm_num) hpprime hdvd ha).2.2 rfl
  set z := powResidueVal169 p 3 (4 : ℤ) with hzdef
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0] at hz3
    simp at hz3
  have hnorm : ‖z‖ = 1 := norm_powResidueVal169_four_three220 hp
  have hinv : z⁻¹ = z ^ 2 := by
    have hmul : z ^ 2 * z = 1 := by
      calc z ^ 2 * z = z ^ 3 := by ring
        _ = 1 := hz3
    exact inv_eq_of_mul_eq_one_left hmul
  rw [← Complex.inv_eq_conj hnorm, hinv]

/-- `S₂ = conj S₁` at `ℓ = 3`, `a = 4`. -/
theorem kummerCharSum169_four_three_two_conj220 {X : ℕ} {k : ℤ} :
    kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2 =
      (starRingEnd ℂ) (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1) := by
  unfold kummerCharSum169
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [pow_one, conj_powResidueVal169_four_three220 hp]

/-- The norm sum in `CubicCharSumSmall170` collapses:
`Σ_{j∈{1,2,4,5}} ‖S_j‖ = 4‖S₁‖`.  (Hence the norm bound is a bound
on `‖S₁‖`, imaginary part included — the choice-sensitive part.) -/
theorem sum_norm_four_eq_four_mul220 {X : ℕ} {k : ℤ} :
    (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
      ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) j‖) =
    4 * ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ := by
  have hper := kummerCharSum169_four_periodic220 (X := X) (ℓ := 3) (k := k) (by norm_num)
  have h4 : kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 4 =
      kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1 := by
    have h := hper 1
    simpa using h
  have h5 : kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 5 =
      kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2 := by
    have h := hper 2
    simpa using h
  have h2n : ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2‖ =
      ‖kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1‖ := by
    rw [kummerCharSum169_four_three_two_conj220, Complex.norm_conj]
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, h4, h5, h2n]
  ring

/-- The signed sum collapses to the real part:
`Σ_{j∈{1,2,4,5}} S_j = 4·Re S₁` (complex cast). -/
theorem sum_kummer_four_eq_four_re220 {X : ℕ} {k : ℤ} :
    (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
      kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) j) =
    ((4 * (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re : ℝ) : ℂ) := by
  have hper := kummerCharSum169_four_periodic220 (X := X) (ℓ := 3) (k := k) (by norm_num)
  have h4 : kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 4 =
      kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1 := by
    have h := hper 1
    simpa using h
  have h5 : kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 5 =
      kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 2 := by
    have h := hper 2
    simpa using h
  have hconj := kummerCharSum169_four_three_two_conj220 (X := X) (k := k)
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, h4, h5, hconj]
  have hcc := Complex.add_conj (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1)
  push_cast at hcc ⊢
  linear_combination 2 * hcc

/-- **Real-part expansion at `ℓ = 3`:** the nonexceptional split
count of `M4 3 k` is `AP/3 + (2/3)·Re S₁` (specializing
`elemSplit_M4_three170` by the signed collapse).  This is the exact
identity the PIT density feeds into. -/
theorem elemSplit_M4_three_real220 {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    ((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ) =
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 3 +
        (2 / 3) * (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re := by
  have hexp := elemSplit_M4_three170 hk X
  rw [sum_kummer_four_eq_four_re220] at hexp
  apply Complex.ofReal_inj.mp
  rw [hexp]
  push_cast
  ring

/-! ## Exact degree `[M4 3 k : ℚ] = 6` and PIT for the fixed field -/

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1600000 in
/-- **Exact degree `[M4 3 k : ℚ] = 6`.**  Lower bound `≥ 6` is
`le_finrank_M4` (Phase 95); here the upper bound: with
`α = alphaFa 3 1 k` (`α⁶ = 4` over `Fcyc 3 1 k`) and `y = α²`
(`y³ = 4`), `(α³)² = 4` forces `α³ = ±2`, hence
`α = ±y²/2 ∈ Fcyc⟮y⟯`, so `M4 3 k = Fcyc⟮y⟯` has degree `3` over
`Fcyc 3 1 k = ℚ(ζ₆)` (degree `φ(6) = 2` over `ℚ`); total `2·3 = 6`.
In particular `M4 3 k` is the `ℚ(ω, ∛2)` of the Eisenstein
template (`ω = ζ₆²`), and its split-prime density (Phase 45
isolation) is `1/6`, not merely `≤ 1/6`. -/
theorem finrank_M4_three220CU {k : ℤ} (_hk : k ≠ 0) :
    Module.finrank ℚ (M4 3 k) = 6 := by
  have hℓ : Nat.Prime 3 := by norm_num
  have hℓ0 : (3 : ℕ) ≠ 0 := by norm_num
  haveI : NumberField (Fcyc 3 1 k) := numberField_fcyc hℓ0 one_ne_zero k
  set zF : Fcyc 3 1 k :=
    ⟨zetaK 3 1 k, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ with hzF
  have hzprim : IsPrimitiveRoot zF (2 * Nat.lcm 3 1) :=
    isPrimitiveRoot_subtype (zetaK_prim hℓ0 one_ne_zero k)
  have hη : IsPrimitiveRoot (zF ^ 2) 3 :=
    hzprim.pow (by rw [Nat.lcm_one_right]; omega) (by rw [Nat.lcm_one_right])
  set a : Falpha 3 1 k := alphaFa 3 1 k with hadef
  set y : Falpha 3 1 k := a ^ 2 with hydef
  have ha6 : a ^ (2 * 3) =
      algebraMap (Fcyc 3 1 k) (Falpha 3 1 k) (4 : Fcyc 3 1 k) :=
    alphaFa_pow_two_mul hℓ0 k
  have hy_pow : y ^ 3 = algebraMap (Fcyc 3 1 k) (Falpha 3 1 k) (4 : Fcyc 3 1 k) := by
    rw [hydef, ← pow_mul]
    exact ha6
  have hy_int : IsIntegral (Fcyc 3 1 k) y := by
    have h1 : IsIntegral ℤ (alphaFa 3 1 k ^ 2) := (isIntegral_alphaFa 3 1 hℓ0 k).pow 2
    exact h1.tower_top
  have hfin_y : Module.finrank (Fcyc 3 1 k)
      (IntermediateField.adjoin (Fcyc 3 1 k) {y}) = 3 := by
    rw [finrank_adjoin_prime_pow_order hℓ (by norm_num : (4 : Fcyc 3 1 k) ≠ 0)
      (zF ^ 2) hη hy_int hy_pow,
      ite_eq_right (not_exists_pow_four_fcyc hℓ (by norm_num) k)]
  -- `α³ = ±2`, hence `α = ±y²/2 ∈ Fcyc⟮y⟯`.
  have h2F : algebraMap (Fcyc 3 1 k) (Falpha 3 1 k) (2 : Fcyc 3 1 k) =
      (2 : Falpha 3 1 k) := map_ofNat _ _
  have ht2 : (a ^ 3) ^ 2 =
      (algebraMap (Fcyc 3 1 k) (Falpha 3 1 k) (2 : Fcyc 3 1 k)) ^ 2 := by
    have h4 : (algebraMap (Fcyc 3 1 k) (Falpha 3 1 k) (2 : Fcyc 3 1 k)) ^ 2 =
        algebraMap (Fcyc 3 1 k) (Falpha 3 1 k) (4 : Fcyc 3 1 k) := by
      rw [← map_pow]
      norm_num
    rw [h4, ← ha6]
    ring
  have ha_mem : a ∈ IntermediateField.adjoin (Fcyc 3 1 k) {y} := by
    have hy_mem : y ∈ IntermediateField.adjoin (Fcyc 3 1 k) {y} :=
      IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)
    have h2_mem : (2 : Falpha 3 1 k) ∈ IntermediateField.adjoin (Fcyc 3 1 k) {y} := by
      rw [← h2F]
      exact IntermediateField.algebraMap_mem _ _
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp ht2) with hpos | hneg
    · rw [h2F] at hpos
      have hya : y ^ 2 = 2 * a := by
        calc y ^ 2 = a ^ 4 := by rw [hydef, ← pow_mul]
          _ = a ^ 3 * a := by ring
          _ = 2 * a := by rw [hpos]
      have ha_eq : a = y ^ 2 / 2 := by
        rw [eq_div_iff (by norm_num : (2 : Falpha 3 1 k) ≠ 0)]
        rw [hya]; ring
      rw [ha_eq]
      exact div_mem (pow_mem hy_mem 2) h2_mem
    · rw [h2F] at hneg
      have hya : y ^ 2 = -(2 * a) := by
        calc y ^ 2 = a ^ 4 := by rw [hydef, ← pow_mul]
          _ = a ^ 3 * a := by ring
          _ = -(2 * a) := by rw [hneg]; ring
      have ha_eq : a = (-y ^ 2) / 2 := by
        rw [eq_div_iff (by norm_num : (2 : Falpha 3 1 k) ≠ 0)]
        rw [hya]; ring
      rw [ha_eq]
      exact div_mem (neg_mem (pow_mem hy_mem 2)) h2_mem
  have hadj_top : IntermediateField.adjoin (Fcyc 3 1 k) {y} = ⊤ := by
    apply eq_top_iff.mpr
    rw [← adjoin_alphaFa_eq_top 3 1 hℓ0 k]
    rw [IntermediateField.adjoin_le_iff]
    exact Set.singleton_subset_iff.mpr ha_mem
  have hfin_top : Module.finrank (Fcyc 3 1 k) (Falpha 3 1 k) = 3 := by
    have h := hfin_y
    rw [hadj_top] at h
    simpa using h
  have hfcyc : Module.finrank ℚ (Fcyc 3 1 k) = 2 := by
    rw [finrank_fcyc hℓ0 one_ne_zero k, Nat.lcm_one_right]
    decide
  have htower : Module.finrank ℚ (Falpha 3 1 k) =
      Module.finrank ℚ (Fcyc 3 1 k) * Module.finrank (Fcyc 3 1 k) (Falpha 3 1 k) :=
    (Module.finrank_mul_finrank ℚ (Fcyc 3 1 k) (Falpha 3 1 k)).symm
  show Module.finrank ℚ (Falpha 3 1 k) = 6
  rw [htower, hfcyc, hfin_top]

/-- **PIT for the fixed field `M4 3 k`, unconditional:** Phase 90
ideal counting (`θ = 1 − 1/6 < 1`) through Phase 79 continuation.
This is the fixed-field prime ideal theorem at `K = ℚ(ω, ∛2)`;
no rate is asserted (and none is available in the tree for
Dedekind zetas — see the file header). -/
theorem primeIdealTheoremHyp_M4_three220CU {k : ℤ} (_hk : k ≠ 0) :
    PrimeIdealTheoremHyp (M4 3 k) := by
  have hθ : (1 - (Module.finrank ℚ (M4 3 k) : ℝ)⁻¹) < 1 := by
    have hpos : (0 : ℝ) < (Module.finrank ℚ (M4 3 k) : ℝ) := by
      exact_mod_cast Module.finrank_pos
    have hinv : (0 : ℝ) < (Module.finrank ℚ (M4 3 k) : ℝ)⁻¹ := inv_pos.mpr hpos
    linarith
  exact primeIdealTheoremHyp_of_idealCountingHyp (M4 3 k) hθ
    (idealCountingHyp_proved (M4 3 k))

/-- **Split density `1/6` on the `logX/X` scale:** by Phase 45
isolation (`tendsto_split_density`, needs `isGalois_M4`) and
`finrank_M4_three220CU`, composed with Mathlib's PNT
(`tendsto_primeCounting_mul_log_div_nat`, Phase 45). -/
theorem tendsto_splitM4_three_mul_log_div220CU {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (M4 3 k) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 6)) := by
  haveI : IsGalois ℚ (M4 3 k) := isGalois_M4 (by norm_num) hk
  have hden := tendsto_split_density (M4 3 k) (primeIdealTheoremHyp_M4_three220CU hk)
  rw [finrank_M4_three220CU hk] at hden
  have hmul := hden.mul tendsto_primeCounting_mul_log_div_nat
  have heq : (fun X : ℕ => ((splitPrimesLe (M4 3 k) X).card : ℝ) /
        (Nat.primeCounting X : ℝ) *
        ((Nat.primeCounting X : ℝ) * Real.log (X : ℝ) / (X : ℝ))) =ᶠ[Filter.atTop]
      (fun X : ℕ => ((splitPrimesLe (M4 3 k) X).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with X hX2
    have hπpos : (0 : ℝ) < (Nat.primeCounting X : ℝ) := by
      have h1 : Nat.primeCounting 2 = 1 := by decide
      have h2 := Nat.monotone_primeCounting hX2
      rw [h1] at h2
      exact_mod_cast h2
    have hxne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    field_simp
  have hlim := Filter.Tendsto.congr' heq (by simpa using hmul)
  simpa only [one_div] using hlim

/-- **Nonexceptional split density `1/6`:** removing the
`≤ 2` exceptions `E4' 3 k` changes the scaled count by
`O(logX/X) → 0`. -/
theorem tendsto_splitM4_sdiff_three_mul_log_div220 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ)) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 6)) := by
  have hdiff_bound : ∀ X : ℕ,
      (0 : ℝ) ≤ ((splitPrimesLe (M4 3 k) X).card : ℝ) -
          (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ)) ∧
        ((splitPrimesLe (M4 3 k) X).card : ℝ) -
          (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ)) ≤ 2 := by
    intro X
    have hcard : (splitPrimesLe (M4 3 k) X).card =
        (splitPrimesLe (M4 3 k) X \ E4' 3 k).card +
          (splitPrimesLe (M4 3 k) X ∩ E4' 3 k).card :=
      (Finset.card_sdiff_add_card_inter _ _).symm
    have hE2 : (E4' 3 k).card ≤ 2 := by
      calc (E4' 3 k).card ≤ ({2, 3} : Finset ℕ).card :=
            Finset.card_le_card (E4'_subset (by norm_num) hk)
        _ = 2 := by decide
    have hinter : (splitPrimesLe (M4 3 k) X ∩ E4' 3 k).card ≤ 2 :=
      le_trans (Finset.card_le_card Finset.inter_subset_right) hE2
    constructor
    · have hR : (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ)) ≤
          ((splitPrimesLe (M4 3 k) X).card : ℝ) := by
        rw [hcard]; exact_mod_cast Nat.le_add_right _ _
      linarith
    · have hR : ((splitPrimesLe (M4 3 k) X).card : ℝ) =
          (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ)) +
            (((splitPrimesLe (M4 3 k) X ∩ E4' 3 k).card : ℝ)) := by
        exact_mod_cast hcard
      have hR2 : (((splitPrimesLe (M4 3 k) X ∩ E4' 3 k).card : ℝ)) ≤ 2 := by
        exact_mod_cast hinter
      linarith
  have hlogdiv : Filter.Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop
  have hdiff : Filter.Tendsto
      (fun X : ℕ => (((splitPrimesLe (M4 3 k) X).card : ℝ) -
          (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ))) *
        Real.log (X : ℝ) / (X : ℝ)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa using hlogdiv.const_mul 2)
    · filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hX1)
      exact div_nonneg (mul_nonneg (hdiff_bound X).1 hlognn) hXpos.le
    · filter_upwards [Filter.eventually_ge_atTop 1] with X hX1
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
      have hlognn : (0 : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_nonneg (by exact_mod_cast hX1)
      have hle2 : (((splitPrimesLe (M4 3 k) X).card : ℝ) -
            (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ))) *
          Real.log (X : ℝ) ≤ 2 * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right (hdiff_bound X).2 hlognn
      calc (((splitPrimesLe (M4 3 k) X).card : ℝ) -
              (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ))) *
            Real.log (X : ℝ) / (X : ℝ)
          ≤ (2 * Real.log (X : ℝ)) / (X : ℝ) :=
            div_le_div_of_nonneg_right hle2 hXpos.le
        _ = 2 * (Real.log (X : ℝ) / (X : ℝ)) := by ring
  have hsub := (tendsto_splitM4_three_mul_log_div220CU hk).sub hdiff
  have hsub' : Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (M4 3 k) X).card : ℝ) *
          Real.log (X : ℝ) / (X : ℝ) -
        (((splitPrimesLe (M4 3 k) X).card : ℝ) -
          (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ))) *
          Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 6)) := by
    simpa using hsub
  refine hsub'.congr (fun X => ?_)
  ring

/-! ## Qualitative cubic count and the real-part discharge -/

/-- **Qualitative rate for `Re S₁`:** `(Re S₁)·logX/X → 0`, i.e.
`Re S₁ = o(X/logX)`.  This is exactly the rate fixed-field PIT
(Phase 90+79+45, no error term) provides; no
`O(X·exp(−c√logX))` and no `O(X/(logX)²)` bound is available in
the tree for Dedekind zetas (Phase 219's sharp width is for the
Riemann `ζ` over `ℚ` only). -/
theorem tendsto_re_S1_mul_log_div220 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 0) := by
  have hAP := tendsto_apFinset169_three170 hk
  have hsdiff := tendsto_splitM4_sdiff_three_mul_log_div220 hk
  have heq : (fun X : ℕ => (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re *
        Real.log (X : ℝ) / (X : ℝ)) =
      fun X : ℕ => (3 / 2 : ℝ) *
        ((((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ) *
            Real.log (X : ℝ) / (X : ℝ)) -
          (((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
            Real.log (X : ℝ) / (X : ℝ)) / 3) := by
    funext X
    have hid := elemSplit_M4_three_real220 hk X
    have hre : (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re =
        (3 / 2 : ℝ) * ((((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ)) -
          (((apFinset169 X 3 (E4' 3 k)).card : ℝ)) / 3) := by linarith
    rw [hre]
    ring
  rw [heq]
  have hlim := (hsdiff.sub (hAP.div_const 3)).const_mul (3 / 2 : ℝ)
  have hval : (3 / 2 : ℝ) * ((1 / 6 : ℝ) - (1 / 2) / 3) = 0 := by norm_num
  exact hval ▸ hlim

/-- **Named real-part cubic bound (Phase 220; PROVED):** eventually
`|Re S₁| ≤ (1/100)·X/logX`.  This is the `Re`-form of
`CubicCharSumSmall170` (cf. lead L2): the split count sees only
`Re S₁`, and density-strength PIT suffices at the constant
`1/100` — but no `X/(logX)²` rate follows. -/
def CubicReSmall220CU (k : ℤ) : Prop :=
  ∃ X₁ : ℕ, ∀ X ≥ X₁,
    |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re| ≤
      (1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)

/-- `CubicReSmall220CU` is proved unconditionally for `k ≠ 0`, from
`tendsto_re_S1_mul_log_div220` at `ε = 1/100`. -/
theorem cubicReSmall220_proved {k : ℤ} (hk : k ≠ 0) : CubicReSmall220CU k := by
  have hev : ∀ᶠ X : ℕ in Filter.atTop,
      |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re *
        Real.log (X : ℝ) / (X : ℝ)| < 1 / 100 := by
    have h := (tendsto_re_S1_mul_log_div220 hk).eventually
      (Ioo_mem_nhds (by norm_num : (-(1 / 100 : ℝ)) < 0)
        (by norm_num : (0 : ℝ) < 1 / 100))
    filter_upwards [h] with X hX
    rw [abs_lt]
    exact hX
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp
    (hev.and (Filter.eventually_ge_atTop 2))
  refine ⟨max X₁ 2, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : 2 ≤ X := le_trans (le_max_right _ _) hX
  have hx := hX₁ X hX1
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have habs : |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re *
        Real.log (X : ℝ) / (X : ℝ)| =
      |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re| *
        Real.log (X : ℝ) / (X : ℝ) := by
    rw [abs_div, abs_mul, abs_of_pos hlogpos, abs_of_pos hXpos]
  rw [habs] at hx
  have hlt2 : |(kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re| *
        Real.log (X : ℝ) < (1 / 100 : ℝ) * (X : ℝ) :=
    (div_lt_iff₀ hXpos).mp hx.1
  rw [le_div_iff₀ hlogpos]
  linarith [hlt2.le]

/-- **`ℓ3SplitLowerHyp170` proved unconditionally (`k ≠ 0`):**
Phase 170's AP lower bound `(49/100)·X/logX` plus the proved
real-part cubic bound, via `elemSplit_M4_three_real220`:
`(49/100)/3 − (2/3)(1/100) = 47/300 = 1/6 − 1/100`. -/
theorem ℓ3SplitLowerHyp170_proved220 {k : ℤ} (hk : k ≠ 0) :
    ℓ3SplitLowerHyp170 k := by
  obtain ⟨Xa, hA⟩ := apFinset169_three_card_lower170 hk
  obtain ⟨Xc, hC⟩ := cubicReSmall220_proved hk
  refine ⟨max Xa Xc, fun X hX => ?_⟩
  have hXa : Xa ≤ X := le_trans (le_max_left _ _) hX
  have hXc : Xc ≤ X := le_trans (le_max_right _ _) hX
  have hid := elemSplit_M4_three_real220 hk X
  have hsplit : ((splitPrimesLe (M4 3 k) X).card : ℝ) =
      (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ)) +
        (((splitPrimesLe (M4 3 k) X ∩ E4' 3 k).card : ℝ)) := by
    have h := Finset.card_sdiff_add_card_inter
      (splitPrimesLe (M4 3 k) X) (E4' 3 k)
    exact_mod_cast h.symm
  have hinter_nn : (0 : ℝ) ≤
      (((splitPrimesLe (M4 3 k) X ∩ E4' 3 k).card : ℝ)) :=
    Nat.cast_nonneg _
  have hRe_lb := (abs_le.mp (hC X hXc)).1
  have hA' := hA X hXa
  have hA49 : (49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by linarith [hA']
  calc (1 / 6 - 1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)
      = ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) / 3 +
          (2 / 3) * (-((1 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ))) := by ring
    _ ≤ (((apFinset169 X 3 (E4' 3 k)).card : ℝ)) / 3 +
          (2 / 3) * (kummerCharSum169 X 3 (4 : ℤ) (E4' 3 k) 1).re :=
        add_le_add (by linarith [hA49])
          (mul_le_mul_of_nonneg_left hRe_lb (by norm_num))
    _ = (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ)) := hid.symm
    _ ≤ ((splitPrimesLe (M4 3 k) X).card : ℝ) := by
        rw [hsplit]; linarith [hinter_nn]

/-- **Headline (Phase 220, Tier B):**
`¬AveragedChebotarevHypFour k` **unconditionally** for `k ≠ 0`,
via the proved `ℓ3SplitLowerHyp170` (fixed-field PIT at
`M4 3 k`) and Phase 170's Tier B refutation.  Note this does
**not** discharge the norm-form `CubicCharSumSmall170` (see file
header: `‖S₁‖` needs `Im S₁` equidistribution over `ℚ(ω)`,
absent from the tree). -/
theorem not_AveragedChebotarevHypFour_proved220 {k : ℤ} (hk : k ≠ 0) :
    ¬ AveragedChebotarevHypFour k :=
  not_AveragedChebotarevHypFour_of_ℓ3SplitLowerHyp170 k
    (ℓ3SplitLowerHyp170_proved220 hk)

/-- The cubic-residue primes in the mod-6 AP finset:
`p ≤ X`, `p ∉ E4' 3 k`, `6 ∣ p − 1`, and `2^((p−1)/3) = 1` in
`ZMod p`. -/
noncomputable def cubicResidueAPFinset220 (X : ℕ) (k : ℤ) : Finset ℕ :=
  (apFinset169 X 3 (E4' 3 k)).filter (fun p => cubicResidueTwo220 p)

/-- The complementary non-residue primes in the mod-6 AP finset. -/
noncomputable def cubicNonResidueAPFinset220 (X : ℕ) (k : ℤ) : Finset ℕ :=
  (apFinset169 X 3 (E4' 3 k)).filter (fun p => ¬ cubicResidueTwo220 p)

/-- The cubic-residue AP finset is exactly the nonexceptional split
set of `M4 3 k` (Phase 169 sdiff identity + `four_pow_eq_cubic220`). -/
theorem cubicResidueAPFinset220_eq {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    cubicResidueAPFinset220 X k =
      splitPrimesLe (M4 3 k) X \ E4' 3 k := by
  unfold cubicResidueAPFinset220
  rw [splitPrimesLe_M4_sdiff_eq169 (by norm_num) hk X]
  apply Finset.filter_congr
  intro p hp
  obtain ⟨-, -, -, -, hdvd⟩ := mem_apFinset169.mp hp
  have h6 : 6 ∣ p - 1 := hdvd
  have hcast4 : (((4 : ℤ)) : ZMod p) = (4 : ZMod p) := by norm_num
  have h23 : (2 * 3 : ℕ) = 6 := by norm_num
  rw [hcast4, h23, cubicResidueTwo220, four_pow_eq_cubic220 h6]

/-- **Qualitative cubic count:** `#{p ≤ X, p ≡ 1 (6), p ∉ E,
2 cubic residue mod p} · logX/X → 1/6`. -/
theorem tendsto_cubicResidueAP220 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((cubicResidueAPFinset220 X k).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 6)) := by
  have heq : (fun X : ℕ => ((cubicResidueAPFinset220 X k).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) =
      (fun X : ℕ => (((splitPrimesLe (M4 3 k) X \ E4' 3 k).card : ℝ)) *
        Real.log (X : ℝ) / (X : ℝ)) := by
    funext X
    rw [cubicResidueAPFinset220_eq hk X]
  rw [heq]
  exact tendsto_splitM4_sdiff_three_mul_log_div220 hk

/-- **Complementary count:** the non-residue AP count also has
`logX/X`-scale limit `1/3` (i.e. two thirds of the AP primes are
non-residues for `2`, lumped over the two values `ω, ω²` — the
split between `ω` and `ω²` is exactly what fixed-field PIT over
`ℚ` cannot see; see header). -/
theorem tendsto_cubicNonResidueAP220 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((cubicNonResidueAPFinset220 X k).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ))
      Filter.atTop (𝓝 (1 / 3)) := by
  have hAP := tendsto_apFinset169_three170 hk
  have hcub := tendsto_cubicResidueAP220 hk
  have heq : (fun X : ℕ => ((cubicNonResidueAPFinset220 X k).card : ℝ) *
        Real.log (X : ℝ) / (X : ℝ)) =ᶠ[Filter.atTop]
      (fun X : ℕ => (((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
          Real.log (X : ℝ) / (X : ℝ)) -
        (((cubicResidueAPFinset220 X k).card : ℝ) *
          Real.log (X : ℝ) / (X : ℝ))) := by
    filter_upwards with X
    have hcard : (cubicResidueAPFinset220 X k).card +
        (cubicNonResidueAPFinset220 X k).card =
        (apFinset169 X 3 (E4' 3 k)).card := by
      unfold cubicResidueAPFinset220 cubicNonResidueAPFinset220
      exact Finset.card_filter_add_card_filter_not _
    have hR : (((cubicNonResidueAPFinset220 X k).card : ℝ)) =
        (((apFinset169 X 3 (E4' 3 k)).card : ℝ)) -
          (((cubicResidueAPFinset220 X k).card : ℝ)) := by
      have hcast : (((cubicResidueAPFinset220 X k).card : ℝ)) +
          (((cubicNonResidueAPFinset220 X k).card : ℝ)) =
          (((apFinset169 X 3 (E4' 3 k)).card : ℝ)) := by exact_mod_cast hcard
      linarith
    rw [hR]
    ring
  have hlim := Filter.Tendsto.congr' heq.symm (hAP.sub hcub)
  have hval : ((1 / 2 : ℝ) - 1 / 6) = 1 / 3 := by norm_num
  exact hval ▸ hlim

/-- **Proportion form:** the cubic-residue AP primes are
asymptotically one third of the mod-6 AP primes
(`count_cubic/count_AP → 1/3`), qualitatively. -/
theorem tendsto_cubicResidue_ratio220 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((cubicResidueAPFinset220 X k).card : ℝ) /
        (((apFinset169 X 3 (E4' 3 k)).card : ℝ)))
      Filter.atTop (𝓝 (1 / 3)) := by
  have hAP := tendsto_apFinset169_three170 hk
  have hcub := tendsto_cubicResidueAP220 hk
  have hevAP0 : ∀ᶠ X : ℕ in Filter.atTop,
      (0 : ℝ) < ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by
    have hgt : ∀ᶠ X : ℕ in Filter.atTop,
        (1 / 4 : ℝ) < ((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
          Real.log (X : ℝ) / (X : ℝ) :=
      hAP.eventually (Ioi_mem_nhds (by norm_num : (1 / 4 : ℝ) < 1 / 2))
    filter_upwards [hgt] with X hX
    by_contra hcon
    push Not at hcon
    have h0 : ((apFinset169 X 3 (E4' 3 k)).card : ℝ) = 0 :=
      le_antisymm hcon (Nat.cast_nonneg _)
    rw [h0] at hX
    simp at hX
    linarith
  have heq : (fun X : ℕ => ((cubicResidueAPFinset220 X k).card : ℝ) /
        (((apFinset169 X 3 (E4' 3 k)).card : ℝ))) =ᶠ[Filter.atTop]
      (fun X : ℕ => ((((cubicResidueAPFinset220 X k).card : ℝ) *
            Real.log (X : ℝ) / (X : ℝ)) /
          (((apFinset169 X 3 (E4' 3 k)).card : ℝ) *
            Real.log (X : ℝ) / (X : ℝ)))) := by
    filter_upwards [hevAP0, Filter.eventually_ge_atTop 2] with X hXpos hX2
    have hxne : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    have hlogne : Real.log (X : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < X))).ne'
    have hane : ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ≠ 0 := hXpos.ne'
    field_simp
  have hdiv := hcub.div hAP (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hlim := Filter.Tendsto.congr' heq.symm hdiv
  norm_num at hlim ⊢
  exact hlim

/-! ## Adversarial-choice obstruction for the norm form

The next results make the choice-sensitivity of the norm sum
precise (cf. KUM_A Idea 1): there is an admissible cube-root value
function at `ℓ = 3`, `a = 4` — satisfying *every* clause of
`powResidueVal169_spec` — for which the norm-sum bound fails at
the scale `X/logX`, hence at any `C·X/(logX)²`.  This does not
disprove `CubicCharSumSmall170` for the specific
`Classical.choose` term `powResidueVal169` (whose per-prime choice
is opaque); it proves the bound cannot be derived from
`powResidueVal169_spec` alone, so a discharge must first identify
a canonical symbol (cubic reciprocity over `ℚ(ω)`) — the missing
ingredient recorded in the header. -/

/-- The canonical primitive cube root `ω = e^{2πi/3}` in `ℂ`
(the adversarial choice always picks this branch off the residue
class; the spec permits the conjugate branch per prime). -/
noncomputable def omega220 : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / ((3 : ℕ) : ℂ))

theorem omega220_prim220 : IsPrimitiveRoot omega220 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem omega220_pow_three220 : omega220 ^ 3 = 1 :=
  omega220_prim220.pow_eq_one

theorem omega220_ne_one220 : omega220 ≠ 1 :=
  omega220_prim220.ne_one (by norm_num)

theorem omega220_re220 : omega220.re = -1 / 2 := by
  have harg : omega220 = Complex.exp (((2 * Real.pi / 3 : ℝ)) * Complex.I) := by
    unfold omega220
    congr 1
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]
  have h23 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h23, Real.cos_pi_sub, Real.cos_pi_div_three]
  ring

theorem omega220_im220 : omega220.im = Real.sqrt 3 / 2 := by
  have harg : omega220 = Complex.exp (((2 * Real.pi / 3 : ℝ)) * Complex.I) := by
    unfold omega220
    congr 1
    push_cast
    ring
  rw [harg, Complex.exp_ofReal_mul_I_im]
  have h23 : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [h23, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem omega220_im_sq220 : omega220.im ^ 2 = 3 / 4 := by
  rw [omega220_im220, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem omega220_sq_re220 : (omega220 ^ 2).re = -1 / 2 := by
  rw [pow_two, Complex.mul_re, omega220_re220]
  have him : omega220.im * omega220.im = 3 / 4 := by
    rw [← pow_two]
    exact omega220_im_sq220
  linarith [him]

theorem omega220_sq_im_sq220 : (omega220 ^ 2).im ^ 2 = 3 / 4 := by
  have him2 : (omega220 ^ 2).im = -omega220.im := by
    rw [pow_two, Complex.mul_im, omega220_re220]
    ring
  rw [him2]
  have hneg : (-omega220.im) ^ 2 = omega220.im ^ 2 := by ring
  rw [hneg]
  exact omega220_im_sq220

/-- The adversarial admissible value at `ℓ = 3`, `a = 4`: `1` on
cubic residues, `ω` (never `ω²`) off them. -/
noncomputable def advCubeVal220 (p : ℕ) : ℂ :=
  if (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1 then 1 else omega220

/-- The adversarial value satisfies every clause of
`powResidueVal169_spec` at `ℓ = 3`, `a = 4`. -/
theorem advCubeVal220_spec220 {p : ℕ} (_hp : p.Prime) (_h6 : 6 ∣ p - 1)
    (_ha : (((4 : ℤ)) : ZMod p) ≠ 0) :
    (advCubeVal220 p) ^ 6 = 1 ∧
      ((advCubeVal220 p) = 1 ↔ (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1) ∧
      (advCubeVal220 p) ^ 3 = 1 := by
  by_cases hcond : (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1
  · unfold advCubeVal220
    rw [ite_eq_left hcond]
    exact ⟨by norm_num, ⟨fun _ => hcond, fun _ => rfl⟩, by norm_num⟩
  · unfold advCubeVal220
    rw [ite_eq_right hcond]
    refine ⟨?_, ?_, omega220_pow_three220⟩
    · calc omega220 ^ 6 = (omega220 ^ 3) ^ 2 := by ring
        _ = 1 := by simp [omega220_pow_three220]
    · constructor
      · intro h
        exact absurd h omega220_ne_one220
      · intro h
        exact absurd h hcond

theorem advCubeVal220_pow_three_of_mem220 {X : ℕ} {k : ℤ} {p : ℕ}
    (hp : p ∈ apFinset169 X 3 (E4' 3 k)) :
    (advCubeVal220 p) ^ 3 = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha : (((4 : ℤ)) : ZMod p) ≠ 0 :=
    four_intCast_ne_zero_of_not_mem_E4' (by norm_num) k hpprime hpE
  have h6 : 6 ∣ p - 1 := by
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, ?_⟩
    rw [hc]
  exact (advCubeVal220_spec220 hpprime h6 ha).2.2

/-- The adversarial character sums (same AP finset, adversarial
value). -/
noncomputable def advCharSum220 (X : ℕ) (k : ℤ) (j : ℕ) : ℂ :=
  ∑ p ∈ apFinset169 X 3 (E4' 3 k), (advCubeVal220 p) ^ j

theorem advCharSum220_periodic220 {X : ℕ} {k : ℤ} (j : ℕ) :
    advCharSum220 X k (j + 3) = advCharSum220 X k j := by
  unfold advCharSum220
  apply Finset.sum_congr rfl
  intro p hp
  rw [pow_add, advCubeVal220_pow_three_of_mem220 hp, mul_one]

theorem advCharSum220_one_form220 {X : ℕ} {k : ℤ} :
    advCharSum220 X k 1 =
      (((apFinset169 X 3 (E4' 3 k)).filter
          (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)).card : ℂ) +
        (((apFinset169 X 3 (E4' 3 k)).filter
          (fun p => ¬ (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)).card : ℂ) *
          omega220 := by
  unfold advCharSum220
  rw [← Finset.sum_filter_add_sum_filter_not (apFinset169 X 3 (E4' 3 k))
    (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)
    (fun p => (advCubeVal220 p) ^ 1)]
  congr 1
  · have hterm : ∀ p ∈ (apFinset169 X 3 (E4' 3 k)).filter
        (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1),
        (advCubeVal220 p) ^ 1 = 1 := by
      intro p hp
      have hcond := (Finset.mem_filter.mp hp).2
      unfold advCubeVal220
      rw [ite_eq_left hcond]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    simp
  · have hterm : ∀ p ∈ (apFinset169 X 3 (E4' 3 k)).filter
        (fun p => ¬ (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1),
        (advCubeVal220 p) ^ 1 = omega220 := by
      intro p hp
      have hcond := (Finset.mem_filter.mp hp).2
      unfold advCubeVal220
      rw [ite_eq_right hcond]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    simp [nsmul_eq_mul]

theorem advCharSum220_two_form220 {X : ℕ} {k : ℤ} :
    advCharSum220 X k 2 =
      (((apFinset169 X 3 (E4' 3 k)).filter
          (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)).card : ℂ) +
        (((apFinset169 X 3 (E4' 3 k)).filter
          (fun p => ¬ (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)).card : ℂ) *
          omega220 ^ 2 := by
  unfold advCharSum220
  rw [← Finset.sum_filter_add_sum_filter_not (apFinset169 X 3 (E4' 3 k))
    (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)
    (fun p => (advCubeVal220 p) ^ 2)]
  congr 1
  · have hterm : ∀ p ∈ (apFinset169 X 3 (E4' 3 k)).filter
        (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1),
        (advCubeVal220 p) ^ 2 = 1 := by
      intro p hp
      have hcond := (Finset.mem_filter.mp hp).2
      unfold advCubeVal220
      rw [ite_eq_left hcond]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    simp
  · have hterm : ∀ p ∈ (apFinset169 X 3 (E4' 3 k)).filter
        (fun p => ¬ (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1),
        (advCubeVal220 p) ^ 2 = omega220 ^ 2 := by
      intro p hp
      have hcond := (Finset.mem_filter.mp hp).2
      unfold advCubeVal220
      rw [ite_eq_right hcond]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const]
    simp [nsmul_eq_mul]

/-- Norm lower bound for `x + y·w` when `w.re = −1/2`,
`w.im² = 3/4`: `‖x + y·w‖ ≥ (x+y)/2` (since
`‖x+y·w‖² = x² − xy + y² ≥ (x+y)²/4`). -/
theorem norm_add_card_mul_ge220 {x y : ℕ} {w : ℂ}
    (hwre : w.re = -1 / 2) (hwim : w.im ^ 2 = 3 / 4) :
    ((x : ℝ) + (y : ℝ)) / 2 ≤ ‖((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * w‖ := by
  set z : ℂ := ((x : ℝ) : ℂ) + ((y : ℝ) : ℂ) * w with hzdef
  have hnormsq : ‖z‖ ^ 2 = (x : ℝ) ^ 2 - (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 := by
    rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z),
      Complex.normSq_apply]
    simp only [hzdef, Complex.add_re, Complex.mul_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, hwre]
    linear_combination ((y : ℝ) ^ 2) * hwim
  have hsq : (((x : ℝ) + (y : ℝ)) / 2) ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hnormsq]
    nlinarith [sq_nonneg ((x : ℝ) - (y : ℝ))]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((x : ℝ) + (y : ℝ)) / 2),
    Real.sqrt_sq (norm_nonneg z)] at hsqrt

/-- **Adversarial lower bound:** for the adversarial value, the
norm sum is `≥ 2·#AP` at every `X` (each of `S₁', S₂'` has norm
`≥ #AP/2` since `‖x + y·ω‖² = x²−xy+y² ≥ (x+y)²/4`). -/
theorem advCharSum220_norm_sum_ge220 {k : ℤ} (X : ℕ) :
    (2 : ℝ) * ((apFinset169 X 3 (E4' 3 k)).card : ℝ) ≤
      ∑ j ∈ ({1, 2, 4, 5} : Finset ℕ), ‖advCharSum220 X k j‖ := by
  have hper := advCharSum220_periodic220 (X := X) (k := k)
  have h4 : advCharSum220 X k 4 = advCharSum220 X k 1 := by
    have h := hper 1
    simpa using h
  have h5 : advCharSum220 X k 5 = advCharSum220 X k 2 := by
    have h := hper 2
    simpa using h
  have hcard : (((apFinset169 X 3 (E4' 3 k)).filter
        (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)).card : ℝ) +
      (((apFinset169 X 3 (E4' 3 k)).filter
        (fun p => ¬ (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)).card : ℝ) =
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := apFinset169 X 3 (E4' 3 k))
      (p := fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)
    exact_mod_cast h
  have hnorm1 : ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 2 ≤
      ‖advCharSum220 X k 1‖ := by
    rw [advCharSum220_one_form220]
    have h := norm_add_card_mul_ge220 (x :=
      ((apFinset169 X 3 (E4' 3 k)).filter
        (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)).card)
      (y := ((apFinset169 X 3 (E4' 3 k)).filter
        (fun p => ¬ (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)).card)
      omega220_re220 omega220_im_sq220
    rwa [hcard] at h
  have hnorm2 : ((apFinset169 X 3 (E4' 3 k)).card : ℝ) / 2 ≤
      ‖advCharSum220 X k 2‖ := by
    rw [advCharSum220_two_form220]
    have h := norm_add_card_mul_ge220 (x :=
      ((apFinset169 X 3 (E4' 3 k)).filter
        (fun p => (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)).card)
      (y := ((apFinset169 X 3 (E4' 3 k)).filter
        (fun p => ¬ (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1)).card)
      omega220_sq_re220 omega220_sq_im_sq220
    rwa [hcard] at h
  simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({4, 5} : Finset ℕ)),
    Finset.sum_insert (by decide : (4 : ℕ) ∉ ({5} : Finset ℕ)),
    Finset.sum_singleton, h4, h5]
  linarith [hnorm1, hnorm2]

/-- **Adversarial obstruction (proved):** there exists a value
function satisfying every clause of `powResidueVal169_spec` at
`ℓ = 3`, `a = 4` for which no bound
`Σ_{j∈{1,2,4,5}} ‖S_j‖ ≤ C·X/(logX)²` holds eventually — in fact
the sum is `≥ (49/50)·X/logX` eventually.  Hence
`CubicCharSumSmall170` is not derivable from the spec alone; its
discharge requires the canonical-symbol identification
(reciprocity) discussed in the header, not merely a rate. -/
theorem exists_admissible_not_cubic_bound220 {k : ℤ} (hk : k ≠ 0) :
    ∃ z : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → 6 ∣ p - 1 → (((4 : ℤ)) : ZMod p) ≠ 0 →
        z p ^ 6 = 1 ∧
          (z p = 1 ↔ (((4 : ℤ)) : ZMod p) ^ ((p - 1) / 6) = 1) ∧
          z p ^ 3 = 1) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
        (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
          ‖∑ p ∈ apFinset169 X 3 (E4' 3 k), (z p) ^ j‖) ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  refine ⟨advCubeVal220, fun p hp h6 ha => advCubeVal220_spec220 hp h6 ha, ?_⟩
  rintro ⟨C, hC, X₀, hbd⟩
  obtain ⟨Xa, hA⟩ := apFinset169_three_card_lower170 hk
  obtain ⟨Xlog, hlog⟩ := exists_forall_log_ge (50 * C / 49 + 1)
  set X : ℕ := max (max X₀ Xa) (max Xlog 16) with hXdef
  have hX0 : X₀ ≤ X := le_trans (le_max_left X₀ Xa) (le_max_left _ _)
  have hXa : Xa ≤ X := le_trans (le_max_right X₀ Xa) (le_max_left _ _)
  have hXlog : Xlog ≤ X := le_trans (le_max_left Xlog 16) (le_max_right _ _)
  have hX16 : 16 ≤ X := le_trans (le_max_right Xlog 16) (le_max_right _ _)
  have hlogX : 50 * C / 49 + 1 ≤ Real.log (X : ℝ) := hlog X hXlog
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith [hC]
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hfrac : C / Real.log (X : ℝ) < 49 / 50 := by
    rw [div_lt_iff₀ hlogpos]
    linarith [hlogX, hC]
  have hlt : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 <
      (49 / 50 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have heq1 : C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 =
        (C / Real.log (X : ℝ)) * ((X : ℝ) / Real.log (X : ℝ)) := by
      field_simp [hlogpos.ne']
    rw [heq1]
    exact mul_lt_mul_of_pos_right hfrac (div_pos hXpos hlogpos)
  have hlb := advCharSum220_norm_sum_ge220 (k := k) X
  have hAP := hA X hXa
  have hA49 : (49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ) ≤
      ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by linarith [hAP]
  have hge : (49 / 50 : ℝ) * ((X : ℝ) / Real.log (X : ℝ)) ≤
      ∑ j ∈ ({1, 2, 4, 5} : Finset ℕ), ‖advCharSum220 X k j‖ := by
    calc (49 / 50 : ℝ) * ((X : ℝ) / Real.log (X : ℝ))
        = 2 * ((49 / 100 : ℝ) * (X : ℝ) / Real.log (X : ℝ)) := by ring
      _ ≤ 2 * ((apFinset169 X 3 (E4' 3 k)).card : ℝ) := by linarith [hA49]
      _ ≤ ∑ j ∈ ({1, 2, 4, 5} : Finset ℕ), ‖advCharSum220 X k j‖ := hlb
  have hle := hbd X hX0
  have hsum_eq : (∑ j ∈ ({1, 2, 4, 5} : Finset ℕ),
        ‖∑ p ∈ apFinset169 X 3 (E4' 3 k), (advCubeVal220 p) ^ j‖) =
      ∑ j ∈ ({1, 2, 4, 5} : Finset ℕ), ‖advCharSum220 X k j‖ := rfl
  rw [hsum_eq] at hle
  linarith [hge, hle, hlt]

end ProofGen.Erdos479
