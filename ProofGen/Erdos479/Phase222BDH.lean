module

public import ProofGen.Erdos479.Phase221MediumL
public import ProofGen.Erdos479.Phase221GroupedSum
public import ProofGen.Erdos479.Phase221DedekindRate
public import ProofGen.Erdos479.Phase219LogPrincipal

/-!
# Erdős Problem 479: Phase 222 — Off-diagonal in `ℓ` of the BDH second moment:
exact expansion, conductor regrouping, single-`d` reduction, and the ZFR gap

## The object (Phase 221, exact)

`KummerBDHHyp221 C A k` (`Phase221MediumL.lean:147`) is
`∑_{ℓ ∈ mediumRange221 X} bdhTerm221 X ℓ k ≤ C·X²/(log X)^{A+1}`, where
`bdhTerm221 = (2ℓ)⁻¹(‖∑₄‖² + ‖∑_k‖²)` (`:137`) and
`bdhTerm_split221` (`:901`) proves, for prime `ℓ ≥ 3`,
`bdhTerm221_ℓ ≤ 2ℓ·diagCount221_ℓ + 2ℓ·(offDiagPairs221⁽⁴⁾ + offDiagPairs221⁽ᵏ⁾)`.
The first (diagonal) summand is bounded unconditionally summed over the
medium range (`sum_diag221_le`, `:935`); the second is the off-diagonal wall.

**Honesty checkpoint (identification does not exist in tree).** The suggested
identification of the off-diagonal pair sum with
`∑_{d∣2ℓ}∑^*_ψ ‖ψ(X,ψ)‖²` for *Dirichlet* characters `ψ` is **not proved and
not available**: `kummerCharSum169` (`Phase169AvgCheb.lean:330`) sums
`(powResidueVal169 p ℓ a)^j` over primes `p` in the AP `p ≡ 1 (mod 2ℓ)` — a
power-residue (Kummer/Hecke) character of the prime `p`, not a Dirichlet
character `p ↦ χ(p mod d)`. Phase 174 conductor grouping applies to
`psiAP`/`psiChi` (Dirichlet, Phase 135), not to `S_j` (the Phase 169/221
blocker: "`(p,ℓ,a)`-joint coefficients"). Accordingly this file delivers, in
the requested tiers:

* **(C) Expansion only (§1, Tier A, unconditional):** the split
  `bdhTerm ≤ diag + offDiag` re-wrapped (`bdhTerm_le_diag_add_off222`, from
  `bdhTerm_split221`), its medium sum, the proved diagonal bound, and the
  exact `χ²` expansion `bdhChi222 = diag − mean + offDiag`
  (`bdhChi222_eq222`, from `chiSq_eq221` + `equalPairs221_eq`).
* **(B) Regrouping only (§§2–3, Tier A for abstract data):** the exact Finset
  swap `regroup222` for *any* family `F d`, and the harmonic inner-weight
  bound `innerWeight222_le`: for prime levels `S ⊆ levelRange169 X` with
  `∑_{ℓ∈S}(2ℓ)⁻¹ ≤ H` (`1/2 ≤ H`) and `0 < d`,
  `∑_{ℓ∈S, d∣2ℓ}(2ℓ)⁻¹ ≤ 2H/d`. The `d ∤ 2` case has at most one prime level
  (`div_gcd_dvd_of_dvd_mul_two221`, Phase 221 GroupedSum); the `d ∣ 2` case
  is the harmonic sum itself. Specialisations: medium range
  `≤ (1 + ½loglog X)/d` (`medInnerWeight222_le`, from
  `sum_inv_mediumRange221_le`) and full `levelRange169`
  `≤ (1 + log X)/d` (`fullInnerWeight222_le`, from
  `sum_inv_two_mul_range_le221`), hence `≤ 2·log(2X/d)/d` under the explicit
  hypothesis `1 + log X ≤ 2·log(2X/d)` (`fullInnerWeight222_le_log`) — the
  prompt's `(log(X/d)/d)` shape up to the proved constant `2` and the
  harmless `2X/d` argument.
* **(A) Exact reduction to a single-`d` sum (§4, Tier B conditional):**
  under the **named open** `GroupedSqHyp222 k` (off-diagonal `≤`
  `(2ℓ)⁻¹∑_{2≤d∣2ℓ} primPsiSq222 X d`; the `d = 1` principal term is
  excluded, exactly as in `QuadGrouped221`, since `ψ(X,1) ≍ X`),
  `∑_{med} bdhTerm ≤ diagBound + ∑_{2≤d≤qMed} innerWeight·primPsiSq`
  (`sum_bdhTerm_le_singleD222`, `qMed222 X = 2⌊(log X)^{1/2}⌋₊`), and with
  the inner-weight bound `≤ diagBound + ∑_{2≤d≤qMed}
  ((1+½loglog X)/d)·primPsiSq222 X d` (`sum_bdhTerm_le_weighted222`).
  `KummerBDHHyp221`-scale follows from this plus the named single-`d` bound
  `SingleDSumHyp222` and a diagonal absorption hypothesis, per `X`
  (`sum_bdhTerm_le_of_singleD222`). Neither named input is proved here.

## Best proved bound for the single-`d` sum (§5, Tier A — wrong scale)

Per character, `‖psiChi X ψ‖ ≤ 12X` unconditionally
(`norm_psiChi_le_twelve222`, from `psiChi_norm_le` + Chebyshev
`sum_vonMangoldt_Icc_le`, Phase 135 — the prompt's trivial `≤ X` up to the
tree constant `12`), hence `primPsiSq222 X d ≤ φ(d)·(12X)²`
(`primPsiSq222_le`). The Phase 135 large sieve
(`sum_prim_psiChi_norm_sq_le`) gives the weighted single-`d` sum
`≤ (1+½loglog X)·96·(X+Q²)·X·log X` (`weightedSingleD_le_largeSieve222`).
At `Q ≍ (log X)^{1/2}` (medium) this is of order `X²·log X·loglog X` —
**larger than the BDH target `X²/(log X)^{A+1}` by a factor
`(log X)^{A+2}·loglog X`**; it does not close anything. It is recorded as
the honest best tree bound, not as progress toward the target scale.

## ZFR / PIT gap (§6, Tier A restatements + named open)

* Sharp zero-free region **unconditionally for `riemannZeta` only**:
  `exists_sharpWidth173_riemann222` (`∃ c₂>0, SharpWidth173 c₂`, Phase 219:
  `exists_sharpWidth173_unconditional219`). `SharpWidth173`
  (`Phase178PsiRateSharp.lean:93`) is a statement about `riemannZeta`; there
  is **no** analogue in tree for `L(s,ψ_d)` or for
  `ζ_{ℚ(ζ_d)}` (`DedekindSharpWidth222` below is a named open Prop over all
  number fields; per Phase 221 DedekindRate the tree has continuation +
  qualitative nonvanishing for `ζ_K`, no quantitative strip, no
  `‖ζ_K(1+it)‖ ≫ (log(|t|+2))^{-B}`, and existential non-uniform
  `κ_K, C_K` from Phase 90).
* Per fixed field, qualitative `ψ_K(x) − x = o(x)` **is** proved
  (`psiK_sub_isLittleO222`, Phase 221 §2 from Phase 90/79 PIT), and
  abstractly Tendsto does not imply any rate
  (`pit_not_imply_psiRate222`). The transfer from `ψ_K(ℚ(ζ_d))` to
  individual Dirichlet `‖ψ(X,ψ_d)‖ = o(X)`, and a fortiori a
  **uniform-in-`d` quantitative rate**, is absent. §6 proves the conditional
  implication that *would* be used: if every primitive `ψ` mod a fixed `d`
  satisfied `‖ψ(X,ψ)‖/X → 0`, then `primPsiSq222 X d / X² → 0`
  (`primPsiSq222_tendsto_zero222`) — Tier B, hypothesis open.

Nothing here proves `KummerBDHHyp221`, `KummerSignedRemainder220`, or any
piece of Erdős 479; no infinitude is claimed. No `sorry`/`admit`/
`native_decide`/custom axiom is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open Filter

/-! ## 0. Primitive `ψ`-square mass and medium-level helpers -/

/-- Sum of `‖ψ(X,ψ)‖²` over primitive Dirichlet characters mod `d`
(the squared analogue of Phase 221's `primNormSum221`). -/
noncomputable def primPsiSq222 (X d : ℕ) : ℝ :=
  ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
    ‖psiChi X ψ‖ ^ 2

theorem primPsiSq222_nonneg (X d : ℕ) : 0 ≤ primPsiSq222 X d :=
  Finset.sum_nonneg fun _ψ _ => pow_nonneg (norm_nonneg _) 2

theorem med_prime222 {X : ℕ} {ℓ : ℕ} (hℓ : ℓ ∈ mediumRange221 X) :
    ℓ.Prime ∧ 3 ≤ ℓ := by
  obtain ⟨h3, -, hp, -⟩ :=
    mem_levelRange169.mp (mediumRange221_subset_levelRange169 X hℓ)
  exact ⟨hp, h3⟩

/-! ## 1. (C) Expansion only: diagonal/off-diagonal split and `χ²` identity -/

/-- Diagonal part of the BDH split, in `bdhTerm_split221` form. -/
noncomputable def bdhDiag222 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (2 * (ℓ : ℝ)) * diagCount221 X ℓ k

/-- Off-diagonal part of the BDH split: `2ℓ·(offDiagPairs⁽⁴⁾ + offDiagPairs⁽ᵏ⁾)`,
the `p ≠ p'`, `z_p = z_{p'}` pair count of Phase 221. -/
noncomputable def bdhOffDiag222 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (2 * (ℓ : ℝ)) *
    ((offDiagPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ) +
      (offDiagPairs221 X ℓ k (Ek' ℓ k) : ℝ))

/-- The `χ²` statistic summed over both components:
`(2ℓ)⁻¹∑_{j≠0}‖S_j‖²` for `a = 4` plus for `a = k` (`chiSq221ML`, Phase 221). -/
noncomputable def bdhChi222 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  chiSq221ML X ℓ (4 : ℤ) (E4' ℓ k) + chiSq221ML X ℓ k (Ek' ℓ k)

/-- **Expansion (proved):** `bdhTerm221 ≤ diag + offDiag` — a re-wrap of
Phase 221's `bdhTerm_split221` (which is proved there from Parseval). -/
theorem bdhTerm_le_diag_add_off222 {X ℓ : ℕ} {k : ℤ} (hℓp : ℓ.Prime)
    (hℓ3 : 3 ≤ ℓ) (hk : k ≠ 0) :
    bdhTerm221 X ℓ k ≤ bdhDiag222 X ℓ k + bdhOffDiag222 X ℓ k := by
  unfold bdhDiag222 bdhOffDiag222
  exact bdhTerm_split221 hℓp hℓ3 hk

/-- **Summed expansion (proved):** over the medium range, the BDH sum is at
most the diagonal sum plus the off-diagonal sum. -/
theorem sum_bdhTerm_le_diag_add_off222 {X : ℕ} {k : ℤ} (hk : k ≠ 0) :
    (∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k) ≤
      (∑ ℓ ∈ mediumRange221 X, bdhDiag222 X ℓ k) +
        (∑ ℓ ∈ mediumRange221 X, bdhOffDiag222 X ℓ k) := by
  calc (∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k)
      ≤ ∑ ℓ ∈ mediumRange221 X, (bdhDiag222 X ℓ k + bdhOffDiag222 X ℓ k) :=
        Finset.sum_le_sum fun ℓ hℓ =>
          bdhTerm_le_diag_add_off222 (med_prime222 hℓ).1 (med_prime222 hℓ).2 hk
    _ = (∑ ℓ ∈ mediumRange221 X, bdhDiag222 X ℓ k) +
          (∑ ℓ ∈ mediumRange221 X, bdhOffDiag222 X ℓ k) :=
        Finset.sum_add_distrib

/-- **Diagonal bound (proved, Phase 221):** the summed diagonal part over
the medium range is `≤ #med·(2X + 4(log X)^{1/2})` (`sum_diag221_le`). -/
theorem sum_bdhDiag_le222 {X : ℕ} (k : ℤ) :
    (∑ ℓ ∈ mediumRange221 X, bdhDiag222 X ℓ k) ≤
      ((mediumRange221 X).card : ℝ) *
        (2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) := by
  unfold bdhDiag222
  exact sum_diag221_le k

/-- **Exact `χ²` expansion (proved):** `bdhChi222 = diagCount − (mean terms)
+ offDiagCounts`, from `chiSq_eq221` (Parseval, Phase 221) and
`equalPairs221_eq` on both components. This is the `p = p'` diagonal plus
the `p ≠ p'` off-diagonal, minus the `j = 0` mean. -/
theorem bdhChi222_eq222 {X ℓ : ℕ} {k : ℤ} (hℓp : ℓ.Prime) (_hℓ3 : 3 ≤ ℓ)
    (hk : k ≠ 0) :
    bdhChi222 X ℓ k = diagCount221 X ℓ k -
        (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) +
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ))) +
        ((offDiagPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ) +
          (offDiagPairs221 X ℓ k (Ek' ℓ k) : ℝ)) := by
  have hz4 : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      ‖powResidueVal169 p ℓ (4 : ℤ)‖ = 1 ∧
        (powResidueVal169 p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1 := by
    intro p hp
    obtain ⟨-, -, hp', hpE, hdvd⟩ := mem_apFinset169.mp hp
    exact powResidue_norm221 hℓp.pos hp' hdvd
      (four_intCast_ne_zero_of_not_mem_E4' hℓp k hp' hpE)
  have hzk : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
      ‖powResidueVal169 p ℓ k‖ = 1 ∧
        (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 := by
    intro p hp
    obtain ⟨-, -, hp', hpE, hdvd⟩ := mem_apFinset169.mp hp
    exact powResidue_norm221 hℓp.pos hp' hdvd
      (k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hp' hpE)
  have h4 := chiSq_eq221 hℓp.pos hz4
  have hkk := chiSq_eq221 hℓp.pos hzk
  have e4 : (equalPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ) =
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) +
        (offDiagPairs221 X ℓ (4 : ℤ) (E4' ℓ k) : ℝ) := by
    exact_mod_cast equalPairs221_eq (X := X) (ℓ := ℓ) (a := (4 : ℤ))
      (E := E4' ℓ k)
  have ek : (equalPairs221 X ℓ k (Ek' ℓ k) : ℝ) =
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) +
        (offDiagPairs221 X ℓ k (Ek' ℓ k) : ℝ) := by
    exact_mod_cast equalPairs221_eq (X := X) (ℓ := ℓ) (a := k)
      (E := Ek' ℓ k)
  unfold bdhChi222 diagCount221
  rw [h4, hkk, e4, ek]
  ring

/-- **Scaled `χ²` expansion (proved):** `2ℓ·bdhChi222` is the diagonal
(minus means) plus exactly `bdhOffDiag222`. -/
theorem two_mul_bdhChi222_eq222 {X ℓ : ℕ} {k : ℤ} (hℓp : ℓ.Prime)
    (hℓ3 : 3 ≤ ℓ) (hk : k ≠ 0) :
    (2 * (ℓ : ℝ)) * bdhChi222 X ℓ k =
      (2 * (ℓ : ℝ)) * (diagCount221 X ℓ k -
        (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)) +
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2 / (2 * (ℓ : ℝ)))) +
        bdhOffDiag222 X ℓ k := by
  rw [bdhChi222_eq222 hℓp hℓ3 hk]
  unfold bdhOffDiag222
  ring

/-! ## 2. (B) Regrouping only: the exact Finset swap -/

/-- **Regrouping (Tier A, abstract):** for any weight `w` and family `F`,
`∑_{ℓ∈S} w_ℓ·∑_{d∈D, d∣2ℓ} F_d = ∑_{d∈D} (∑_{ℓ∈S, d∣2ℓ} w_ℓ)·F_d`.
Pure `Finset.sum_comm` in indicator form; no analytic input. -/
theorem regroup222 {S D : Finset ℕ} {w F : ℕ → ℝ} :
    (∑ ℓ ∈ S, w ℓ * ∑ d ∈ D.filter (fun d => d ∣ 2 * ℓ), F d) =
      ∑ d ∈ D, (∑ ℓ ∈ S.filter (fun ℓ => d ∣ 2 * ℓ), w ℓ) * F d := by
  classical
  calc (∑ ℓ ∈ S, w ℓ * ∑ d ∈ D.filter (fun d => d ∣ 2 * ℓ), F d)
      = ∑ ℓ ∈ S, ∑ d ∈ D, (if d ∣ 2 * ℓ then w ℓ * F d else 0) := by
        apply Finset.sum_congr rfl
        intro ℓ _
        rw [Finset.sum_filter, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro d _
        by_cases h : d ∣ 2 * ℓ <;> simp [h]
    _ = ∑ d ∈ D, ∑ ℓ ∈ S, (if d ∣ 2 * ℓ then w ℓ * F d else 0) :=
        Finset.sum_comm
    _ = ∑ d ∈ D, (∑ ℓ ∈ S.filter (fun ℓ => d ∣ 2 * ℓ), w ℓ) * F d := by
        apply Finset.sum_congr rfl
        intro d _
        rw [Finset.sum_mul, Finset.sum_filter]

/-- Divisor sum (with `2 ≤ d`) as an `Icc`-filter sum, for `Q` bounding
every divisor of `2ℓ`. -/
theorem sum_divisors_filter_two_le_eq222 {ℓ Q : ℕ} (hl : 0 < 2 * ℓ)
    (hQ : ∀ d : ℕ, d ∣ 2 * ℓ → d ≤ Q) (F : ℕ → ℝ) :
    (∑ d ∈ (2 * ℓ).divisors.filter (fun d => 2 ≤ d), F d) =
      ∑ d ∈ Finset.Icc 2 Q, (if d ∣ 2 * ℓ then F d else 0) := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hdvd, -⟩, hd2⟩
    exact ⟨⟨hd2, hQ d hdvd⟩, hdvd⟩
  · rintro ⟨⟨hd2, -⟩, hdvd⟩
    exact ⟨⟨hdvd, hl.ne'⟩, hd2⟩

/-! ## 3. (B) Harmonic inner-weight bound -/

/-- Inner harmonic weight of conductor `d` over a level set `S`:
`∑_{ℓ∈S, d∣2ℓ} (2ℓ)⁻¹`. -/
noncomputable def innerWeight222 (S : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ ℓ ∈ S.filter (fun ℓ => d ∣ 2 * ℓ), (2 * (ℓ : ℝ))⁻¹

theorem innerWeight222_nonneg (S : Finset ℕ) (d : ℕ) :
    0 ≤ innerWeight222 S d :=
  Finset.sum_nonneg fun _ℓ _ => by positivity

/-- **Inner-weight bound (proved):** for `S ⊆ levelRange169 X` (prime
levels `≥ 3`) with harmonic bound `∑_{ℓ∈S}(2ℓ)⁻¹ ≤ H`, `1/2 ≤ H`, and
`0 < d`: `innerWeight222 S d ≤ 2H/d`. Case `d ∣ 2`: the full harmonic sum,
and `d ≤ 2`. Case `d ∤ 2`: `e = d/gcd(d,2) ∣ ℓ` forces `ℓ = e` (prime), and
`d ≤ 2e`, so the single term is `≤ 1/d ≤ 2H/d`. -/
theorem innerWeight222_le {X d : ℕ} {S : Finset ℕ} {H : ℝ} (hd : 0 < d)
    (hSrange : S ⊆ levelRange169 X) (hH : (1 : ℝ) / 2 ≤ H)
    (hHarm : (∑ ℓ ∈ S, (2 * (ℓ : ℝ))⁻¹) ≤ H) :
    innerWeight222 S d ≤ 2 * H / (d : ℝ) := by
  classical
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hHnn : (0 : ℝ) ≤ H := by linarith
  unfold innerWeight222
  by_cases hdvd2 : d ∣ 2
  · calc (∑ ℓ ∈ S.filter (fun ℓ => d ∣ 2 * ℓ), (2 * (ℓ : ℝ))⁻¹)
        ≤ ∑ ℓ ∈ S, (2 * (ℓ : ℝ))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ℓ _ _ => by positivity)
      _ ≤ H := hHarm
      _ ≤ 2 * H / (d : ℝ) := by
          rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with rfl | rfl
          · simp only [Nat.cast_one, div_one]
            linarith
          · have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
            rw [h2]
            have heq : (2 : ℝ) * H / 2 = H := by ring
            linarith
  · set e : ℕ := d / Nat.gcd d 2 with hedef
    have he1 : e ≠ 1 := by
      intro he
      apply hdvd2
      have hdeq : d = Nat.gcd d 2 * e :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left d 2)).symm
      rw [he, mul_one] at hdeq
      rw [hdeq]
      exact Nat.gcd_dvd_right d 2
    have hsub : S.filter (fun ℓ => d ∣ 2 * ℓ) ⊆ {e} := by
      intro ℓ hℓ
      obtain ⟨hlS, hdvd⟩ := Finset.mem_filter.mp hℓ
      obtain ⟨-, -, hp, -⟩ := mem_levelRange169.mp (hSrange hlS)
      have hedvd : e ∣ ℓ := div_gcd_dvd_of_dvd_mul_two221 hd.ne' hdvd
      rcases (Nat.dvd_prime hp).mp hedvd with h | h
      · exact absurd h he1
      · exact Finset.mem_singleton.mpr h.symm
    have hdle2e : d ≤ 2 * e := by
      have hdeq : d = Nat.gcd d 2 * e :=
        (Nat.mul_div_cancel' (Nat.gcd_dvd_left d 2)).symm
      have hg : Nat.gcd d 2 ≤ 2 :=
        Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right d 2)
      calc d = Nat.gcd d 2 * e := hdeq
        _ ≤ 2 * e := Nat.mul_le_mul hg le_rfl
    have hcast : (d : ℝ) ≤ 2 * (e : ℝ) := by
      have h : (d : ℝ) ≤ ((2 * e : ℕ) : ℝ) := by exact_mod_cast hdle2e
      push_cast at h
      exact h
    calc (∑ ℓ ∈ S.filter (fun ℓ => d ∣ 2 * ℓ), (2 * (ℓ : ℝ))⁻¹)
        ≤ ∑ ℓ ∈ ({e} : Finset ℕ), (2 * (ℓ : ℝ))⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun ℓ _ _ => by positivity)
      _ = (2 * (e : ℝ))⁻¹ := by simp
      _ ≤ (d : ℝ)⁻¹ := inv_anti₀ hdR hcast
      _ ≤ 2 * H / (d : ℝ) := by
          rw [div_eq_mul_inv]
          have h2H : (1 : ℝ) ≤ 2 * H := by linarith
          calc (d : ℝ)⁻¹ = 1 * (d : ℝ)⁻¹ := by ring
            _ ≤ (2 * H) * (d : ℝ)⁻¹ :=
                mul_le_mul_of_nonneg_right h2H (inv_nonneg.mpr hdR.le)

/-- **Medium inner weight (proved):**
`innerWeight222 (mediumRange221 X) d ≤ (1 + ½loglog X)/d`, from the generic
bound with `H = (1 + ½loglog X)/2` (`sum_inv_mediumRange221_le`). -/
theorem medInnerWeight222_le {X d : ℕ} (hlog : 1 ≤ Real.log (X : ℝ))
    (hd : 0 < d) :
    innerWeight222 (mediumRange221 X) d ≤
      (1 + Real.log (Real.log (X : ℝ)) / 2) / (d : ℝ) := by
  have hloglog : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlog
  have hHarm : (∑ ℓ ∈ mediumRange221 X, (2 * (ℓ : ℝ))⁻¹) ≤
      (1 + Real.log (Real.log (X : ℝ)) / 2) / 2 := by
    have hterm : ∀ ℓ ∈ mediumRange221 X,
        (2 * (ℓ : ℝ))⁻¹ = (1 / 2) * ((ℓ : ℝ))⁻¹ := by
      intro ℓ hℓ
      have hℓ3 : 3 ≤ ℓ := (med_prime222 hℓ).2
      have hℓR : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (by omega : ℓ ≠ 0)
      field_simp
    calc (∑ ℓ ∈ mediumRange221 X, (2 * (ℓ : ℝ))⁻¹)
        = (1 / 2) * (∑ ℓ ∈ mediumRange221 X, ((ℓ : ℝ))⁻¹) := by
          rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
      _ ≤ (1 / 2) * (1 + Real.log (Real.log (X : ℝ)) / 2) :=
          mul_le_mul_of_nonneg_left (sum_inv_mediumRange221_le hlog)
            (by norm_num)
      _ = (1 + Real.log (Real.log (X : ℝ)) / 2) / 2 := by ring
  have h := innerWeight222_le hd (mediumRange221_subset_levelRange169 X)
    (by linarith) hHarm
  refine h.trans (le_of_eq ?_)
  ring

/-- **Full-range inner weight (proved):**
`innerWeight222 (levelRange169 X) d ≤ (1 + log X)/d`, from
`sum_inv_two_mul_range_le221`. -/
theorem fullInnerWeight222_le {X d : ℕ} (hX : 1 ≤ X) (hd : 0 < d) :
    innerWeight222 (levelRange169 X) d ≤
      (1 + Real.log (X : ℝ)) / (d : ℝ) := by
  have hlognn : 0 ≤ Real.log (X : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hX)
  have h := innerWeight222_le hd (Finset.Subset.refl _)
    (S := levelRange169 X) (H := (1 + Real.log (X : ℝ)) / 2)
    (by linarith) (sum_inv_two_mul_range_le221 hX)
  refine h.trans (le_of_eq ?_)
  ring

/-- **Full-range inner weight, `log(2X/d)` form (proved):** under the
explicit hypothesis `1 + log X ≤ 2·log(2X/d)`,
`innerWeight222 (levelRange169 X) d ≤ 2·log(2X/d)/d`. -/
theorem fullInnerWeight222_le_log {X d : ℕ} (hX : 1 ≤ X) (hd : 0 < d)
    (h : 1 + Real.log (X : ℝ) ≤ 2 * Real.log (2 * (X : ℝ) / (d : ℝ))) :
    innerWeight222 (levelRange169 X) d ≤
      (2 * Real.log (2 * (X : ℝ) / (d : ℝ))) / (d : ℝ) := by
  refine (fullInnerWeight222_le hX hd).trans ?_
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  by_cases hlogX : (0 : ℝ) < Real.log (2 * (X : ℝ) / (d : ℝ))
  · exact div_le_div_of_nonneg_right h hdR.le
  · -- then `1 + log X ≤ 0` forces `log X < 0`, contradicting `1 ≤ X`
    have hlognn : 0 ≤ Real.log (X : ℝ) :=
      Real.log_nonneg (by exact_mod_cast hX)
    have hXR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hpos : (0 : ℝ) < 2 * (X : ℝ) / (d : ℝ) := by positivity
    have hlogpos : (0 : ℝ) < Real.log (X : ℝ) ∨ Real.log (X : ℝ) = 0 := by
      rcases hlognn.eq_or_lt with h0 | h0
      · exact Or.inr h0.symm
      · exact Or.inl h0
    -- `log(2X/d) ≥ 0` would need `2X ≥ d`; instead use `1 + log X ≤ 2 log(2X/d)`
    -- with `log(2X/d) ≤ 0` to get `1 + log X ≤ 0`, impossible.
    have hle : 1 + Real.log (X : ℝ) ≤ 0 := by
      have h2 : 2 * Real.log (2 * (X : ℝ) / (d : ℝ)) ≤ 0 := by
        have : Real.log (2 * (X : ℝ) / (d : ℝ)) ≤ 0 := le_of_not_gt hlogX
        linarith
      linarith
    linarith

/-! ## 4. (A) Exact reduction to a single-`d` sum (Tier B, named inputs) -/

/-- Medium conductor bound: `d ∣ 2ℓ`, `ℓ` medium, gives `d ≤ qMed222 X`. -/
noncomputable def qMed222 (X : ℕ) : ℕ :=
  2 * ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)⌋₊

/-- Full conductor bound of the prompt: `d ≤ 2√X·log X`. -/
noncomputable def qFull222 (X : ℕ) : ℕ :=
  ⌊2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)⌋₊

/-- **Named grouped second-moment input (OPEN, Tier B):** the off-diagonal
BDH part at level `ℓ` is at most `(2ℓ)⁻¹∑_{2≤d∣2ℓ} primPsiSq222 X d`.
This is the identification of the Kummer off-diagonal with Dirichlet
`ψ`-squares; it is **not proved** (see header: `S_j` are power-residue sums,
not Dirichlet character sums). The `d = 1` principal term is excluded at
the source (cf. `QuadGrouped221`'s `2 ≤ d` filter). -/
def GroupedSqHyp222 (k : ℤ) : Prop :=
  ∀ (X ℓ : ℕ), ℓ.Prime → 3 ≤ ℓ → k ≠ 0 →
    bdhOffDiag222 X ℓ k ≤
      (2 * (ℓ : ℝ))⁻¹ *
        ∑ d ∈ (2 * ℓ).divisors.filter (fun d => 2 ≤ d), primPsiSq222 X d

/-- **Named single-`d` second-moment input (OPEN, Tier B):** the weighted
primitive `ψ`-square sum over `2 ≤ d ≤ qMed222 X` is
`O(X²/(log X)^B)`. This is the uniform-in-`d` quantitative content that a
`ζ_K`/`L(s,ψ)` zero-free region would have to supply via Perron; no such
input exists in tree (see §6). -/
def SingleDSumHyp222 (C : ℝ) (B : ℕ) : Prop :=
  ∀ X : ℕ, 1 ≤ Real.log (X : ℝ) →
    (∑ d ∈ Finset.Icc 2 (qMed222 X),
      ((1 + Real.log (Real.log (X : ℝ)) / 2) / (d : ℝ)) * primPsiSq222 X d) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ B

theorem dvd_le_qMed222 {X ℓ d : ℕ} (hℓ : ℓ ∈ mediumRange221 X)
    (hdvd : d ∣ 2 * ℓ) : d ≤ qMed222 X := by
  have h2 : (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2) :=
    (Finset.mem_filter.mp hℓ).2.2
  have hfloor : ℓ ≤ ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)⌋₊ :=
    Nat.le_floor h2
  have hℓpos : 0 < 2 * ℓ := by
    have h3 : 3 ≤ ℓ := (med_prime222 hℓ).2
    omega
  have hdle : d ≤ 2 * ℓ := Nat.le_of_dvd hℓpos hdvd
  unfold qMed222
  omega

theorem dvd_le_qFull222 {X ℓ d : ℕ} (hℓ : ℓ ∈ levelRange169 X)
    (hdvd : d ∣ 2 * ℓ) : d ≤ qFull222 X := by
  have hℓR : (ℓ : ℝ) ≤ Real.sqrt (X : ℝ) * Real.log (X : ℝ) :=
    (mem_levelRange169.mp hℓ).2.2.2
  have hℓpos : 0 < 2 * ℓ := by
    have h3 : 3 ≤ ℓ := (mem_levelRange169.mp hℓ).1
    omega
  have hdle : d ≤ 2 * ℓ := Nat.le_of_dvd hℓpos hdvd
  have hdR : (d : ℝ) ≤ 2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have h1 : (d : ℝ) ≤ ((2 * ℓ : ℕ) : ℝ) := by exact_mod_cast hdle
    push_cast at h1
    have h2 : (2 : ℝ) * (ℓ : ℝ) ≤
        2 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
      have := mul_le_mul_of_nonneg_left hℓR (by norm_num : (0 : ℝ) ≤ 2)
      linarith [this]
    linarith
  unfold qFull222
  exact Nat.le_floor hdR

/-- **(A) Exact reduction to a single-`d` sum (Tier B):** under
`GroupedSqHyp222 k`, the medium BDH sum is at most the proved diagonal
bound plus `∑_{2≤d≤qMed} innerWeight222(med,d)·primPsiSq222 X d`. The
regrouping step is `regroup222` (§2) after rewriting each divisor sum over
`Icc 2 (qMed222 X)` (`sum_divisors_filter_two_le_eq222`). -/
theorem sum_bdhTerm_le_singleD222 {k : ℤ} (hk : k ≠ 0)
    (hgroup : GroupedSqHyp222 k) {X : ℕ} (_hlog : 1 ≤ Real.log (X : ℝ)) :
    (∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k) ≤
      ((mediumRange221 X).card : ℝ) *
        (2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) +
        ∑ d ∈ Finset.Icc 2 (qMed222 X),
          innerWeight222 (mediumRange221 X) d * primPsiSq222 X d := by
  have hrewrite : ∀ ℓ ∈ mediumRange221 X,
      (∑ d ∈ (2 * ℓ).divisors.filter (fun d => 2 ≤ d), primPsiSq222 X d) =
        ∑ d ∈ Finset.Icc 2 (qMed222 X),
          (if d ∣ 2 * ℓ then primPsiSq222 X d else 0) := by
    intro ℓ hℓ
    have hℓ3 : 3 ≤ ℓ := (med_prime222 hℓ).2
    exact sum_divisors_filter_two_le_eq222 (by omega)
      (fun d hdvd => dvd_le_qMed222 hℓ hdvd) _
  calc (∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k)
      ≤ (∑ ℓ ∈ mediumRange221 X, bdhDiag222 X ℓ k) +
          (∑ ℓ ∈ mediumRange221 X, bdhOffDiag222 X ℓ k) :=
        sum_bdhTerm_le_diag_add_off222 hk
    _ ≤ ((mediumRange221 X).card : ℝ) *
          (2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) +
          ∑ ℓ ∈ mediumRange221 X, (2 * (ℓ : ℝ))⁻¹ *
            ∑ d ∈ (2 * ℓ).divisors.filter (fun d => 2 ≤ d),
              primPsiSq222 X d :=
        add_le_add (sum_bdhDiag_le222 k)
          (Finset.sum_le_sum fun ℓ hℓ =>
            hgroup X ℓ (med_prime222 hℓ).1 (med_prime222 hℓ).2 hk)
    _ = ((mediumRange221 X).card : ℝ) *
          (2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) +
          ∑ d ∈ Finset.Icc 2 (qMed222 X),
            innerWeight222 (mediumRange221 X) d * primPsiSq222 X d := by
        congr 1
        calc (∑ ℓ ∈ mediumRange221 X, (2 * (ℓ : ℝ))⁻¹ *
              ∑ d ∈ (2 * ℓ).divisors.filter (fun d => 2 ≤ d),
                primPsiSq222 X d)
            = ∑ ℓ ∈ mediumRange221 X, (2 * (ℓ : ℝ))⁻¹ *
                ∑ d ∈ (Finset.Icc 2 (qMed222 X)).filter
                  (fun d => d ∣ 2 * ℓ), primPsiSq222 X d := by
              apply Finset.sum_congr rfl
              intro ℓ hℓ
              rw [hrewrite ℓ hℓ, ← Finset.sum_filter]
          _ = ∑ d ∈ Finset.Icc 2 (qMed222 X),
                innerWeight222 (mediumRange221 X) d * primPsiSq222 X d := by
              unfold innerWeight222
              exact regroup222

/-- **(A') Weighted single-`d` reduction (Tier B):** under
`GroupedSqHyp222 k`, the medium BDH sum is at most the diagonal bound plus
`∑_{2≤d≤qMed} ((1+½loglog X)/d)·primPsiSq222 X d` (inner-weight bound,
§3). Note `2 ≤ d ≤ qMed222 X ≤ 2(log X)^{1/2}` here — a fortiori
`d ≤ 2√X·log X` (`qFull222219`-scale of the prompt; cf.
`dvd_le_qFull222`). -/
theorem sum_bdhTerm_le_weighted222 {k : ℤ} (hk : k ≠ 0)
    (hgroup : GroupedSqHyp222 k) {X : ℕ} (hlog : 1 ≤ Real.log (X : ℝ)) :
    (∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k) ≤
      ((mediumRange221 X).card : ℝ) *
        (2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) +
        ∑ d ∈ Finset.Icc 2 (qMed222 X),
          ((1 + Real.log (Real.log (X : ℝ)) / 2) / (d : ℝ)) *
            primPsiSq222 X d := by
  refine (sum_bdhTerm_le_singleD222 hk hgroup hlog).trans ?_
  refine add_le_add le_rfl (Finset.sum_le_sum fun d hd => ?_)
  have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
  have hdpos : 0 < d := by omega
  exact mul_le_mul_of_nonneg_right (medInnerWeight222_le hlog hdpos)
    (primPsiSq222_nonneg X d)

/-- **BDH scale from the single-`d` bound (Tier B, per-`X` assembly):**
under `GroupedSqHyp222 k`, if at this `X` the diagonal bound is
`≤ C₁·X²/(log X)^{A+1}` and the weighted single-`d` sum is
`≤ C₂·X²/(log X)^{A+1}`, then the medium BDH sum is
`≤ (C₁+C₂)·X²/(log X)^{A+1}` — the `KummerBDHHyp221` shape at this `X`. -/
theorem sum_bdhTerm_le_of_singleD222 {k : ℤ} {C₁ C₂ : ℝ} {A : ℕ}
    (hk : k ≠ 0) (hgroup : GroupedSqHyp222 k) {X : ℕ}
    (hlog : 1 ≤ Real.log (X : ℝ))
    (hdiag : ((mediumRange221 X).card : ℝ) *
        (2 * (X : ℝ) + 4 * (Real.log (X : ℝ)) ^ ((1 : ℝ) / 2)) ≤
      C₁ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1))
    (hsingle : (∑ d ∈ Finset.Icc 2 (qMed222 X),
        ((1 + Real.log (Real.log (X : ℝ)) / 2) / (d : ℝ)) *
          primPsiSq222 X d) ≤
      C₂ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)) :
    (∑ ℓ ∈ mediumRange221 X, bdhTerm221 X ℓ k) ≤
      (C₁ + C₂) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by
  have hred := sum_bdhTerm_le_weighted222 hk hgroup hlog
  have heq : (C₁ + C₂) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) =
      C₁ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) +
        C₂ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by ring
  linarith [hred, hdiag, hsingle, heq]

/-! ## 5. Best proved bound for the single-`d` sum (Tier A, wrong scale) -/

/-- **Trivial per-character bound (proved):** `‖ψ(X,χ)‖ ≤ 12X` for every
Dirichlet character (triangle + Chebyshev, Phase 135). -/
theorem norm_psiChi_le_twelve222 {q : ℕ} (X : ℕ) (hX : 1 ≤ X)
    (χ : DirichletCharacter ℂ q) :
    ‖psiChi X χ‖ ≤ 12 * (X : ℝ) :=
  (psiChi_norm_le X χ).trans (sum_vonMangoldt_Icc_le X hX)

set_option linter.style.haveILetI false in
/-- **Per-`d` trivial bound (proved):** `primPsiSq222 X d ≤ φ(d)·(12X)²`
(number of primitive characters mod `d` is at most `φ(d)`). -/
theorem primPsiSq222_le {X d : ℕ} (hX : 1 ≤ X) (hd : 0 < d) :
    primPsiSq222 X d ≤ (d.totient : ℝ) * (12 * (X : ℝ)) ^ 2 := by
  haveI : NeZero d := ⟨hd.ne'⟩
  unfold primPsiSq222
  refine (Finset.sum_le_card_nsmul _ _ ((12 * (X : ℝ)) ^ 2)
    fun ψ _ => ?_).trans ?_
  · exact pow_le_pow_left₀ (norm_nonneg _) (norm_psiChi_le_twelve222 X hX ψ) 2
  · rw [nsmul_eq_mul]
    have hcard : (Finset.univ.filter
        (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)).card ≤
        d.totient := by
      calc (Finset.univ.filter
            (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive)).card
          ≤ Finset.univ.card := Finset.card_filter_le _ _
        _ = Fintype.card (DirichletCharacter ℂ d) := Finset.card_univ
        _ = d.totient := by
            rw [Fintype.card_eq_nat_card]
            exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity
              ℂ d
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- The `primPsiSq222` sum over `Icc 1 Q` in Phase 135 large-sieve form. -/
theorem sum_primPsiSq222_eq222 (X Q : ℕ) :
    (∑ d ∈ Finset.Icc 1 Q, primPsiSq222 X d) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
        if χ.IsPrimitive then ‖psiChi X χ‖ ^ 2 else 0 := by
  apply Finset.sum_congr rfl
  intro d _
  unfold primPsiSq222
  exact Finset.sum_filter _ _

/-- **Weighted single-`d` sum via the large sieve (proved, wrong scale):**
for `1 ≤ log X`,
`∑_{2≤d≤Q} ((1+½loglog X)/d)·primPsiSq222 X d
  ≤ (1+½loglog X)·96·(X+Q²)·X·log X`,
from `sum_prim_psiChi_norm_sq_le` (Phase 135). At the medium cutoff
`Q ≍ (log X)^{1/2}` this is `≍ X²·log X·loglog X`, exceeding the BDH
target `X²/(log X)^{A+1}` by `(log X)^{A+2}·loglog X` (header §5). -/
theorem weightedSingleD_le_largeSieve222 {X Q : ℕ} (hX : 1 ≤ X)
    (hlog : 1 ≤ Real.log (X : ℝ)) :
    (∑ d ∈ Finset.Icc 2 Q,
      ((1 + Real.log (Real.log (X : ℝ)) / 2) / (d : ℝ)) *
        primPsiSq222 X d) ≤
      (1 + Real.log (Real.log (X : ℝ)) / 2) *
        (96 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) * Real.log (X : ℝ)) := by
  have hloglog : 0 ≤ Real.log (Real.log (X : ℝ)) := Real.log_nonneg hlog
  set F : ℝ := 1 + Real.log (Real.log (X : ℝ)) / 2 with hFdef
  have hFnn : 0 ≤ F := by rw [hFdef]; linarith
  have hsub : Finset.Icc 2 Q ⊆ Finset.Icc 1 Q :=
    Finset.Icc_subset_Icc_left (by norm_num)
  calc (∑ d ∈ Finset.Icc 2 Q, (F / (d : ℝ)) * primPsiSq222 X d)
      ≤ ∑ d ∈ Finset.Icc 2 Q, F * primPsiSq222 X d := by
        apply Finset.sum_le_sum
        intro d hd
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
          have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
          exact_mod_cast (by omega : 1 ≤ d)
        have hFd : F / (d : ℝ) ≤ F := by
          calc F / (d : ℝ) ≤ F / 1 :=
                div_le_div_of_nonneg_left hFnn one_pos hd1
            _ = F := div_one F
        exact mul_le_mul_of_nonneg_right hFd (primPsiSq222_nonneg X d)
    _ = F * (∑ d ∈ Finset.Icc 2 Q, primPsiSq222 X d) := by
        rw [Finset.mul_sum]
    _ ≤ F * (∑ d ∈ Finset.Icc 1 Q, primPsiSq222 X d) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun d _ _ => primPsiSq222_nonneg X d)) hFnn
    _ = F * (∑ q ∈ Finset.Icc 1 Q, ∑ χ : DirichletCharacter ℂ q,
          if χ.IsPrimitive then ‖psiChi X χ‖ ^ 2 else 0) := by
        rw [sum_primPsiSq222_eq222]
    _ ≤ F * (96 * ((X : ℝ) + (Q : ℝ) ^ 2) * (X : ℝ) *
          Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_prim_psiChi_norm_sq_le Q X hX) hFnn

/-! ## 6. Fixed-`d` qualitative statement, Dedekind PIT, and the ZFR gap -/

/-- Finite sums preserve `Tendsto` (induction on the finset; no
`tendsto_finset_sum` lemma under that name in the vendored Mathlib). -/
theorem tendsto_finset_sum222 {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℝ}
    {g : ι → ℝ}
    (h : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun X : ℕ => ∑ i ∈ s, f i X) Filter.atTop
      (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
      have ha' : ∀ i ∈ insert a s, Filter.Tendsto (f i) Filter.atTop
          (nhds (g i)) := h
      have hs' : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i)) :=
        fun i hi => ha' i (Finset.mem_insert_of_mem hi)
      simp only [Finset.sum_insert ha]
      exact (ha' a (Finset.mem_insert_self a s)).add (ih hs')

/-- **Conditional fixed-`d` rate (Tier B):** if every primitive character
mod a fixed `d` satisfies `‖ψ(X,ψ)‖/X → 0`, then
`primPsiSq222 X d / X² → 0`. The hypothesis is **open** in tree for
Dirichlet characters (see below); the implication is finite-sum algebra. -/
theorem primPsiSq222_tendsto_zero222 {d : ℕ}
    (h : ∀ ψ ∈ Finset.univ.filter
        (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
      Filter.Tendsto (fun X : ℕ => ‖psiChi X ψ‖ / (X : ℝ))
        Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun X : ℕ => primPsiSq222 X d / (X : ℝ) ^ 2)
      Filter.atTop (nhds 0) := by
  have hev : (fun X : ℕ => ∑ ψ ∈ Finset.univ.filter
        (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
        (‖psiChi X ψ‖ / (X : ℝ)) ^ 2) =ᶠ[Filter.atTop]
      (fun X : ℕ => primPsiSq222 X d / (X : ℝ) ^ 2) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with X hX
    have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (by omega : X ≠ 0)
    unfold primPsiSq222
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro ψ _
    rw [div_pow]
  refine Filter.Tendsto.congr' hev ?_
  have hsum : Filter.Tendsto
      (fun X : ℕ => ∑ ψ ∈ Finset.univ.filter
        (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
        (‖psiChi X ψ‖ / (X : ℝ)) ^ 2) Filter.atTop (nhds 0) := by
    have h0 : ∀ ψ ∈ Finset.univ.filter
        (fun ψ : DirichletCharacter ℂ d => ψ.IsPrimitive),
        Filter.Tendsto (fun X : ℕ => (‖psiChi X ψ‖ / (X : ℝ)) ^ 2)
          Filter.atTop (nhds ((0 : ℝ) ^ 2)) :=
      fun ψ hψ => (h ψ hψ).pow 2
    have ht := tendsto_finset_sum222 h0
    simpa using ht
  exact hsum

/-- **Qualitative Dedekind PIT rate (proved, Phase 221 §2):** for every
number field `K`, `ψ_K(x) − x = o(x)` along `ℕ`. This is a statement about
prime ideals of `K`; the transfer to individual Dirichlet
`‖ψ(X,ψ_d)‖ = o(X)` and any uniform-in-`d` rate are absent (header). -/
theorem psiK_sub_isLittleO222 (K : Type*) [Field K] [NumberField K] :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : ℕ => psiK K x - (x : ℝ)) (fun x : ℕ => (x : ℝ)) :=
  psiK_sub_isLittleO221 K (primeIdealTheoremHyp_all220 K)

/-- **Tendsto does not imply a rate (proved, Phase 221):** the bare
`a_n/n → 1` content of PIT cannot yield `|a_n − n| ≤ C·n/(log n)²`. -/
theorem pit_not_imply_psiRate222 :
    ¬ ∀ a : ℕ → ℝ, Filter.Tendsto (fun n => a n / (n : ℝ))
        Filter.atTop (nhds 1) →
      ∃ C X₀ : ℕ, ∀ n ≥ X₀,
        |a n - (n : ℝ)| ≤ (C : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
  pit_not_imply_psiRate221

/-- **Sharp ZFR for `riemannZeta` only (proved, Phase 219):** there is
`c₂ > 0` with `SharpWidth173 c₂`. `SharpWidth173` concerns `riemannZeta`
alone; no Dedekind/`L(s,ψ)` analogue is proved in tree. -/
theorem exists_sharpWidth173_riemann222 :
    ∃ c2 : ℝ, 0 < c2 ∧ SharpWidth173 c2 :=
  exists_sharpWidth173_unconditional219

/-- **Named Dedekind sharp-width input (OPEN):** for every number field
`K` there is a (field-dependent) `c_K > 0` with `ζ_K(s) ≠ 0` for
`|Im s| ≥ 2`, `Re s ≥ 1 − c_K/log(|Im s|+2)`. Not proved in tree; and even
this per-field form would still need uniformity in `d = conductor` plus a
Perron assembly to give `SingleDSumHyp222` — both absent. -/
def DedekindSharpWidth222 : Prop :=
  ∀ (K : Type*) [Field K] [NumberField K], ∃ c : ℝ, 0 < c ∧
    ∀ s : ℂ, 2 ≤ |s.im| →
      1 - c / Real.log (|s.im| + 2) ≤ s.re →
        NumberField.dedekindZeta K s ≠ 0

end ProofGen.Erdos479
