module

public import ProofGen.Erdos479.Phase222ChiSq
public import ProofGen.Erdos479.Phase222Shortcut
public import ProofGen.Erdos479.Phase221SignedCollapse
public import ProofGen.Erdos479.Phase220Quadratic

/-!
# Erdős Problem 479: Phase 223 — ℓ-orthogonality across `ℚ(ζ_{2ℓ})`

Phase 222 (`Phase222ChiSq.lean:174` `offDiagChiSq222_cast_eq`) expanded the
off-diagonal `χ²` part as a triple sum over `(p, p', j)`, and Phase 222
(`Phase222Shortcut.lean:547` `EqualValuePairHyp222`) reduced the medium-ℓ
BDH bound to the weighted equal-value pair count.  Both files record the
same wall: there is no orthogonality in `ℓ` across the varying fields
`ℚ(ζ_{2ℓ})` in the tree.  This phase attacks that wall by reciprocity:
for a *normalized* Kummer symbol, `ℓ`-th power reciprocity in
`ℚ(ζ_ℓ)` should rewrite `z_p(a)^j` as a fixed-modulus (Hecke/Dirichlet)
character value at `p`, after which a summed BV/large-sieve input over
`ℚ` could in principle apply.  The reciprocity identity is packaged as
the named hypothesis `KummerReciprocityHyp223`; the analytic input as
`SummedFixedModulusBVHyp223`/`MediumFixedModulusBVHyp223`.  Neither is
proved here, and no unconditional bound on the off-diagonal is claimed.

## Corrections to the sketched route (read first)

1. **Equality `[z_p = z_{p'}]` is not determined by the Phase 169 spec.**
   `powResidueVal169` is `Classical.choose` of an existential whose only
   proved clauses are `z^(2ℓ) = 1`, `z = 1 ↔ a^((p-1)/(2ℓ)) = 1` and
   `a = 4 → z^ℓ = 1` (`Phase169AvgCheb.lean:282`
   `powResidueVal169_spec`).  Phase 220
   (`Phase220Canonical.lean:223`
   `norm_kummerCharSum169_thirteen_twist_ne220`) proves an admissible
   unit twist changes `‖S₁‖` at `(13, 3, 4)`: per-`p` twists by units mod
   `2ℓ` preserve the spec (`admissible220_twist`, Phase220Canonical) but
   move the individual values.  Hence *no* characterization of
   `[z_p = z_{p'}]` purely in terms of `p, p'` modulo a fixed modulus
   can be derived from the spec alone, for `powResidueVal169` or any
   admissible family.  What *is* spec-determined is discrete-log
   *divisibility* data (`dvd_dlog_iff223` below): for a generator
   `g` of `(ZMod p)ˣ` and `g^t = a`, the condition `d ∣ t` (for
   `d ∣ 2ℓ`) is independent of `g` and is equivalent to
   `a^((p-1)/d) = 1` in `ZMod p`.  A fixed-modulus reciprocity
   characterization must therefore be an *extra normalization
   hypothesis* about the specific chosen function — that is exactly
   `KummerReciprocityHyp223`, flagged as a coherence assumption on the
   `Classical.choose` values, not a consequence of the spec.

2. **For `a = 4`, the proved collapse is `μ_ℓ`-periodicity, not a
   mod-4/mod-8 condition.**  Admissibility gives `z_p(4)^ℓ = 1`
   (`powResidueVal169_four_pow_ell223`), so the `2ℓ` exponents collapse
   to `ℓ` (`sum_normSq_range_two_mul_four223`,
   `two_mul_chiSq221_four223` below; the signed-sum form is already in
   tree at `Phase221SignedCollapse.lean:218`
   `sum_range_two_mul_four_eq221SC` and `:163`
   `kummerCharSum169_four_add_ell220`).  The *quadratic* stratum
   `j = ℓ` is principal for `a = 4`: the canonical value satisfies
   `z^ℓ = (a/p)` (Phase220Quadratic `pow_l_eq_quadratic220`), and
   `(4/p) = 1` since `4` is a square (`quadVal220_four_eq_one223`
   below).  So the quadratic character carries no information for
   `a = 4` beyond the AP count `N`; the claim "the `a = 4` part
   reduces to the quadratic character mod `4`" is false for the full
   symbol — it holds only for the `j = ℓ` stratum, which is constant.
   The nontrivial `a = 4` content is the `ℓ`-th power symbol
   `(4/p)_ℓ = (2/p)_ℓ²` in `ℚ(ζ_ℓ)`, whose reciprocity law (a Hecke
   character of `ℚ(ζ_ℓ)` evaluated at primes above `p`, conductor
   depending on `ℓ`) is *not* in Mathlib (a Mathlib search for
   Eisenstein/power-residue reciprocity finds only the
   `HeckeCharacter` type at
   `Mathlib/NumberTheory/NumberField/HeckeLFunction.lean:39`) and is
   encapsulated in `KummerReciprocityHyp223` for both `a = 4` and
   `a = k`.  For general fixed `a`, the quadratic analogue is Phase
   220's named `HasKroneckerChar220`
   (`Phase220Quadratic.lean:535`), also unproved.

3. **`EqualValuePairHyp222` needs the principal term; the correct
   reciprocity target is `DyadicChiSqHyp221`/`OffDiagChiSqHyp222`.**
   The exact identity `twoMul_offDiagPairs223` below,
   `2ℓ·#{p≠p' : z_p = z_{p'}} = ∑_{j≠0}‖S_j‖² + N² − 2ℓN`, shows the
   equal-pair count contains the principal term `N²`, which no
   `j ≠ 0` character-sum bound controls.  Phase 222 Shortcut drops
   the subtracted harmonic term `N(N−1)/(2ℓ)` in
   `bdhTerm221_le_off222` (`Phase222Shortcut.lean:336`); the object
   where that term is *retained* (via the diagonal subtraction) is
   `chiSq221`/`offDiagChiSq222`.  Accordingly the main derivation here
   is `KummerReciprocityHyp223 + SummedFixedModulusBVHyp223 ⟹
   DyadicChiSqHyp221 ⟹ OffDiagChiSqHyp222` (Phase222ChiSq converse)
   and `⟹ KummerSignedRemainder220` (Phase221).  The
   `EqualValuePairHyp222` derivation is also given, but it visibly
   consumes an extra named principal-term input
   `PrincipalPairHyp223` bounding `∑_{med} N_ℓ²` — an input whose
   stated scale `X²/(log X)^{A+1}` is *not* justified by the proved
   AP bound `N_ℓ ≤ X/(2ℓ) + 1` and should be regarded as strong
   (the heuristic `N_ℓ ≍ X/(ℓ log X)` gives `∑_{med}N_ℓ²` at the
   `X²/(log X)^{9/4}` scale, above `X²/(log X)^{A+1}` for `A ≥ 2`;
   no AP lower bound is in tree, so this is a scale audit, not a
   disproof).

## What is proved here

* **Pair orthogonality** (`eqIndicator223`, tier A): for `m`-th roots
  `u, v`, `[u = v] = m⁻¹∑_{j<m} u^j conj(v^j)`; for `a = 4` the sum
  runs over `j < ℓ` only (`eqIndicator_four223`).
* **Discrete-log characterization** (`dvd_dlog_iff223`,
  `pow_eq_pow_iff_modEq223`, tier A, for explicitly given generator
  data): `d ∣ t ↔ a^((p-1)/d) = 1` for `d ∣ 2ℓ`; `ζ^s = ζ^t ↔
  s ≡ t [MOD m]` for a primitive `m`-th root `ζ`; and the spec form
  `z_p = 1 ↔ orderOf a ∣ (p-1)/(2ℓ)`
  (`eq_one_iff_orderOf_dvd223`).
* **`a = 4` collapse** (tier A, proved): `z_p(4)^ℓ = 1`;
  `S_{j+ℓ} = S_j` (Phase221SC, quoted); norm-square halving
  `∑_{j<2ℓ}‖S_j‖² = 2∑_{j<ℓ}‖S_j‖²`; the exact `χ²` halving
  `2ℓ·χ²_ℓ^{(4)} = N² + 2∑_{0<j<ℓ}‖S_j‖²`; `(4/p) = 1`.
* **Exact equal-pair identity** (`twoMul_offDiagPairs223`, tier A):
  `2ℓ·OffEq_ℓ = ∑_{j≠0}‖S_j‖² + N² − 2ℓN` per level.
* **Conditional derivations** (tier A as implications; hypotheses
  open): reciprocity + summed fixed-modulus BV ⟹
  `DyadicChiSqHyp221 k` ⟹ `OffDiagChiSqHyp222 k` and (for `k ≠ 0`)
  `KummerSignedRemainder220 k`
  (`DyadicChiSqHyp221_of_recip223`,
  `OffDiagChiSqHyp222_of_recip223`,
  `KummerSignedRemainder220_of_recip223`); the `a = 4`-only analogue
  (`FourChiSqSummedHyp223_of_recipFour223`); and reciprocity +
  medium BV + principal input ⟹ `EqualValuePairHyp222 A k`
  (`EqualValuePairHyp222_of_recip223`).

Blockers: `KummerReciprocityHyp223` (coherent normalization +
`ℓ`-th power reciprocity in `ℚ(ζ_ℓ)`, absent from Mathlib/tree),
the summed BV inputs (BDH-strength; *not* `BVChi166`, which bounds
`∑_{q≤Q}∑_χ ‖ψ(X,χ)‖/φ(q)` over `ℚ` with no `ℓ`-summed AP
restriction — connecting it to the inputs here needs Phase 174
conductor grouping (`Phase174ConductorGroup.lean:498`
`sum_psiChi_eq_sum_primitive174`) *plus*, for each `ℓ`, a
`π(X; 2ℓ, ·)`-to-`ψ` conversion, neither of which closes the
`ℓ`-sum), and `PrincipalPairHyp223`.  Erdős 479 remains open; no
infinitude is claimed.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## 1. Pair orthogonality over exponents -/

/-- **Pair orthogonality (Phase 223):** for `m`-th roots of unity
`u, v` (`m ≠ 0`), `[u = v] = m⁻¹ ∑_{j<m} u^j · conj(v^j)` in `ℂ`.
From Phase 221's `sum_pow_mul_conj_pow221`
(`∑_{j<m} u^j conj(v^j) = m` if `u = v`, else `0`). -/
theorem eqIndicator223 {m : ℕ} (hm : m ≠ 0) {u v : ℂ}
    (hu : u ^ m = 1) (hv : v ^ m = 1) :
    (if u = v then (1 : ℂ) else 0) =
      (m : ℂ)⁻¹ * ∑ j ∈ Finset.range m,
        u ^ j * (starRingEnd ℂ) (v ^ j) := by
  have h := sum_pow_mul_conj_pow221 hm hu hv
  have hmne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  by_cases huv : u = v
  · rw [ite_eq_left huv, h, ite_eq_left huv, inv_mul_cancel₀ hmne]
  · rw [ite_eq_right huv, h, ite_eq_right huv, mul_zero]

/-! ## 2. Discrete-log characterization (generator data made explicit) -/

/-- **Equality of powers of a primitive root (Phase 223):** for a
primitive `m`-th root `ζ` (`m ≠ 0`), `ζ^i = ζ^j ↔ i ≡ j [MOD m]`.
This is the character-sum form of "the discrete logs agree mod `m`",
for the *fixed* primitive root `ζ` and the *given* exponents. -/
theorem pow_eq_pow_iff_modEq223 {m : ℕ} (hm : m ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ m) {i j : ℕ} :
    ζ ^ i = ζ ^ j ↔ i ≡ j [MOD m] := by
  have hfin : IsOfFinOrder ζ := hζ.isOfFinOrder hm
  rw [hfin.pow_eq_pow_iff_modEq, ← hζ.eq_orderOf]

/-- **Choice-free divisibility of the discrete log (Phase 223):**
let `p` be prime, `g` a generator of `(ZMod p)ˣ` with `g^t = u`, and
`d ∣ p − 1` with `d > 0`.  Then
`d ∣ t ↔ ((u : ZMod p))^((p−1)/d) = 1`.
The right side mentions only `u` and `d` — not `g` or `t` — so the
divisibility of the discrete log by any `d ∣ p − 1` is independent
of the chosen generator (changing `g` to `g^s` with `(s, p−1) = 1`
multiplies `t` by a unit mod `p − 1`, preserving divisibility by
`d ∣ p − 1`); the *residue* `t mod 2ℓ` itself is not invariant
across different primes' generators, cf. the header correction 1.
Proof as in Phase 220Quadratic's `exists_powResidueValC220`
(`orderOf g = p − 1`, cancel `(p−1)/d`). -/
theorem dvd_dlog_iff223 {p d : ℕ} (hp : p.Prime) (hd0 : 0 < d)
    (hdvd : d ∣ p - 1) {g u : (ZMod p)ˣ}
    (hg : Subgroup.zpowers g = ⊤) {t : ℕ} (ht : g ^ t = u) :
    d ∣ t ↔ ((u : ZMod p)) ^ ((p - 1) / d) = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.pos.ne'⟩
  have hordg : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_zpowers_eq_top hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient p, Nat.totient_prime hp]
  set M : ℕ := (p - 1) / d with hMdef
  have hMpos : 0 < M :=
    Nat.div_pos (Nat.le_of_dvd (by have := hp.two_le; omega) hdvd) hd0
  have hdM : d * M = p - 1 := Nat.mul_div_cancel' hdvd
  have hpow_eq : ((u : ZMod p)) ^ M = ((g ^ (t * M) : (ZMod p)ˣ) : ZMod p) := by
    rw [← ht]
    simp [Units.val_pow_eq_pow_val, pow_mul]
  have hiff : ((u : ZMod p)) ^ M = 1 ↔ d ∣ t := by
    have h1 : ((u : ZMod p)) ^ M = 1 ↔ g ^ (t * M) = 1 := by
      rw [hpow_eq]
      constructor
      · intro h
        apply Units.ext
        rw [Units.val_pow_eq_pow_val] at h
        exact h
      · intro h
        have := congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) h
        simpa [Units.val_pow_eq_pow_val] using this
    rw [h1, ← orderOf_dvd_iff_pow_eq_one, hordg, ← hdM,
      Nat.mul_dvd_mul_iff_right hMpos]
  exact hiff.symm

/-- **Split condition in `orderOf` form (Phase 223):** for the
Phase 169 value at a prime `p` with `2ℓ ∣ p − 1` and `p ∤ a`,
`z_p = 1 ↔ orderOf (a : ZMod p) ∣ (p−1)/(2ℓ)`.  This is the
spec clause of `powResidueVal169_spec` rewritten with
`orderOf_dvd_iff_pow_eq_one` (cf. Phase128SplitChar
`splitCompletely_M4_iff_orderOf` for `a = 4`). -/
theorem eq_one_iff_orderOf_dvd223 {p ℓ : ℕ} (hℓ : 0 < ℓ) (hp : p.Prime)
    (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    powResidueVal169 p ℓ a = 1 ↔ orderOf (a : ZMod p) ∣ (p - 1) / (2 * ℓ) := by
  rw [powResidueVal169_spec p ℓ a hℓ hp hdvd ha |>.2.1,
    orderOf_dvd_iff_pow_eq_one]

/-! ## 3. The `a = 4` collapse: values in `μ_ℓ`, halved exponent sums -/

/-- **Pointwise `a = 4` collapse (Phase 223):** on the `E4'` AP
finset at prime level `ℓ`, `(powResidueVal169 p ℓ 4)^ℓ = 1` — the
values lie in `μ_ℓ`, not just `μ_{2ℓ}`.  Spec clause 3 via
`mem_apFinset169` (pattern of Phase222Shortcut `hzFour222`). -/
theorem powResidueVal169_four_pow_ell223 {ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    {X p : ℕ} (hp : p ∈ apFinset169 X ℓ (E4' ℓ k)) :
    (powResidueVal169 p ℓ (4 : ℤ)) ^ ℓ = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  have ha := four_intCast_ne_zero_of_not_mem_E4' hℓp k hpprime hpE
  exact (powResidueVal169_spec p ℓ (4 : ℤ) hℓp.pos hpprime hdvd ha).2.2 rfl

/-- **Pair orthogonality over `ℓ` exponents for `a = 4` (Phase 223):**
for `p, p'` on the `E4'` AP finset,
`[z_p = z_{p'}] = ℓ⁻¹ ∑_{j<ℓ} z_p^j conj(z_{p'}^j)`.
Only `ℓ` exponents are needed, because both values are `ℓ`-th roots
of unity (`powResidueVal169_four_pow_ell223`). -/
theorem eqIndicator_four223 {ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ} {X p p' : ℕ}
    (hp : p ∈ apFinset169 X ℓ (E4' ℓ k))
    (hp' : p' ∈ apFinset169 X ℓ (E4' ℓ k)) :
    (if powResidueVal169 p ℓ (4 : ℤ) = powResidueVal169 p' ℓ (4 : ℤ)
        then (1 : ℂ) else 0) =
      (ℓ : ℂ)⁻¹ * ∑ j ∈ Finset.range ℓ,
        (powResidueVal169 p ℓ (4 : ℤ)) ^ j *
          (starRingEnd ℂ) ((powResidueVal169 p' ℓ (4 : ℤ)) ^ j) :=
  eqIndicator223 hℓp.ne_zero (powResidueVal169_four_pow_ell223 hℓp hp)
    (powResidueVal169_four_pow_ell223 hℓp hp')

/-- **Norm-square halving for `a = 4` (Phase 223):**
`∑_{j<2ℓ} ‖S_j^{(4)}‖² = 2 ∑_{j<ℓ} ‖S_j^{(4)}‖²`, by
`Finset.sum_range_add` and the periodicity `S_{j+ℓ} = S_j`
(Phase221SignedCollapse `kummerCharSum169_four_add_ell220`). -/
theorem sum_normSq_range_two_mul_four223 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ)
    (X : ℕ) :
    (∑ j ∈ Finset.range (2 * ℓ),
        ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2) =
      2 * ∑ j ∈ Finset.range ℓ,
        ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 := by
  have h2ℓ : 2 * ℓ = ℓ + ℓ := by ring
  rw [h2ℓ, Finset.sum_range_add]
  have hper : (∑ j ∈ Finset.range ℓ,
        ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) (ℓ + j)‖ ^ 2) =
      ∑ j ∈ Finset.range ℓ,
        ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro j _
    rw [add_comm ℓ j, kummerCharSum169_four_add_ell220 hℓp k X j]
  rw [hper]
  ring

/-- **Zero-stratum norm for `a = 4` sums (Phase 223):**
`‖S_0‖² = N²` on the `E4'` AP finset, from
`kummerCharSum169_zero`. -/
theorem normSq_kummerCharSum169_zero223 (X ℓ : ℕ) (a : ℤ) (E : Finset ℕ) :
    ‖kummerCharSum169 X ℓ a E 0‖ ^ 2 =
      ((apFinset169 X ℓ E).card : ℝ) ^ 2 := by
  rw [kummerCharSum169_zero]
  simp

/-- **Exact `χ²` halving for `a = 4` (Phase 223):**
`2ℓ · χ²_ℓ^{(4)} = N² + 2 ∑_{0<j<ℓ} ‖S_j^{(4)}‖²`.
Proof: signed Parseval (`parseval_signed221`, Phase221DyadicCS)
gives `(2ℓ)·χ² = ∑_{j≠0}‖S_j‖²`; the range split
`∑_{j<2ℓ} = ‖S_0‖² + ∑_{j≠0}` (`Finset.add_sum_erase`), norm halving
(`sum_normSq_range_two_mul_four223`) and the `j = 0` split at `ℓ`
give the identity.  Note the `j = ℓ` stratum sits inside
`∑_{j<ℓ}` after halving as the `j = 0` term `N²` — it is the
principal term, since `(4/p) = 1` (see `quadVal220_four_eq_one223`). -/
theorem two_mul_chiSq221_four223 {ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) (X : ℕ) :
    (2 * (ℓ : ℝ)) *
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) =
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 +
        2 * ∑ j ∈ (Finset.range ℓ).erase 0,
          ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 := by
  have hz : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      (powResidueVal169 p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1 :=
    fun p hp => powResidueVal169_pow_four221 hℓp hp
  have hparse : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2) =
      (2 * (ℓ : ℝ)) *
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) := by
    unfold chiSq221
    exact parseval_signed221 hℓp.pos hz
  have hsplit2 : (∑ j ∈ Finset.range (2 * ℓ),
        ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2) =
      ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) 0‖ ^ 2 +
        ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 :=
    (Finset.add_sum_erase _ _
      (Finset.mem_range.mpr (by have h := hℓp.pos; omega))).symm
  have hsplitℓ : (∑ j ∈ Finset.range ℓ,
        ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2) =
      ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) 0‖ ^ 2 +
        ∑ j ∈ (Finset.range ℓ).erase 0,
          ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 :=
    (Finset.add_sum_erase _ _
      (Finset.mem_range.mpr hℓp.pos)).symm
  have hhalf := sum_normSq_range_two_mul_four223 hℓp k X
  have h0 := normSq_kummerCharSum169_zero223 X ℓ (4 : ℤ) (E4' ℓ k)
  linarith [hparse, hsplit2, hsplitℓ, hhalf, h0]

/-- **The quadratic symbol at `a = 4` is principal (Phase 223):**
`quadVal220 p 4 = 1` whenever `(4 : ZMod p) ≠ 0`, since `4 = 2·2`
is a square mod `p` (`quadVal220_eq_one_iff`, Phase220Quadratic).
Hence for the canonical value the `j = ℓ` stratum at `a = 4` is
`z^ℓ = 1` both by spec clause 3 and by the quadratic clause
(`pow_l_eq_quadratic220`) — the quadratic character mod `4` sees
nothing of the `ℓ`-power symbol. -/
theorem quadVal220_four_eq_one223 {p : ℕ} (ha : ((4 : ℤ) : ZMod p) ≠ 0) :
    quadVal220 p 4 = 1 :=
  (quadVal220_eq_one_iff ha).mpr ⟨2, by norm_num⟩

/-! ## 4. The exact equal-pair identity (principal-term audit) -/

/-- **Equal-pair identity (Phase 222 Shortcut + Phase 223 form):**
`2ℓ · #{p≠p' : z_p = z_{p'}} = ∑_{j≠0} ‖S_j‖² + N² − 2ℓN`
per level, for `powResidueVal169` on any AP finset with the
norm/root hypotheses `hz` (supplied at prime levels by
Phase222Shortcut `hzFour222`/`hzMk222`).
Proof: Parseval over all exponents (`parseval221`,
`∑_{j<2ℓ}‖S_j‖² = 2ℓ·#{equal pairs}`), remove `j = 0`
(`‖S_0‖² = N²`), and `#{equal} = N + #{off-diag equal}`
(`equalPairs221_eq`).  The `N² − 2ℓN` principal term is the
obstruction to deriving `EqualValuePairHyp222` from `j ≠ 0`
character-sum bounds alone (header correction 3). -/
theorem twoMul_offDiagPairs223 {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ}
    {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E,
      ‖powResidueVal169 p ℓ a‖ = 1 ∧
        (powResidueVal169 p ℓ a) ^ (2 * ℓ) = 1) :
    (2 * (ℓ : ℝ)) * ((offDiagPairs221 X ℓ a E : ℕ) : ℝ) =
      (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ a E j‖ ^ 2) +
        ((apFinset169 X ℓ E).card : ℝ) ^ 2 -
        (2 * (ℓ : ℝ)) * ((apFinset169 X ℓ E).card : ℝ) := by
  have hP := parseval221 hℓ hz
  have hsplit : (∑ j ∈ Finset.range (2 * ℓ),
        ‖kummerCharSum169 X ℓ a E j‖ ^ 2) =
      ‖kummerCharSum169 X ℓ a E 0‖ ^ 2 +
        ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ a E j‖ ^ 2 :=
    (Finset.add_sum_erase _ _
      (Finset.mem_range.mpr (by omega))).symm
  have h0 := normSq_kummerCharSum169_zero223 X ℓ a E
  have hEP : ((equalPairs221 X ℓ a E : ℕ) : ℝ) =
      ((apFinset169 X ℓ E).card : ℝ) +
        ((offDiagPairs221 X ℓ a E : ℕ) : ℝ) := by
    exact_mod_cast equalPairs221_eq (X := X) (ℓ := ℓ) (a := a) (E := E)
  rw [hEP] at hP
  linarith [hP, hsplit, h0]

/-! ## 5. Reciprocity and fixed-modulus BV inputs (named, open) -/

/-- **Fixed-modulus periodicity data (Phase 223):** `M ℓ a j` is a
positive modulus depending only on `(ℓ, a, j)` (not on `p` or `X`),
and `χ ℓ a j` factors through `ZMod (M ℓ a j)`.  This is the
"depends only on `p` modulo a fixed modulus" content of
reciprocity, stated without choosing a model of Hecke characters
over `ℚ(ζ_ℓ)` (Mathlib has the `HeckeCharacter` type but no
`ℓ`-th power reciprocity law giving such data). -/
def FixedModulusPeriod223 (M : ℕ → ℤ → ℕ → ℕ)
    (χ : ℕ → ℤ → ℕ → ℕ → ℂ) : Prop :=
  (∀ ℓ a j, 0 < M ℓ a j) ∧
    ∀ ℓ a j x y, x ≡ y [MOD M ℓ a j] → χ ℓ a j x = χ ℓ a j y

/-- **Reciprocity representation (Phase 223; for both `a = 4` and
`a = k`):** the normalized values `(powResidueVal169 p ℓ a)^j`
(`j ≠ 0`) agree on the AP finsets with the fixed-modulus functions
`χ ℓ a j p`.  *Coherence warning:* `powResidueVal169` is an
arbitrary `Classical.choose` of the Phase 169 existential
(header correction 1); this hypothesis asserts that the chosen
values possess such a coherent fixed-modulus description — the
`ℓ`-th power reciprocity law for the symbol `(a/𝔭)_ℓ` in
`ℚ(ζ_ℓ)`, transported to `ℂ` through a coherent normalization.
It is **not** proved, and is not expected to follow from the
Phase 169 spec. -/
def FixedModulusRep223 (k : ℤ) (χ : ℕ → ℤ → ℕ → ℕ → ℂ) : Prop :=
  ∀ (X ℓ : ℕ), ℓ.Prime → 3 ≤ ℓ → ∀ j : ℕ, j ≠ 0 → j < 2 * ℓ →
    (∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
        χ ℓ 4 j p = (powResidueVal169 p ℓ (4 : ℤ)) ^ j) ∧
    (∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
        χ ℓ k j p = (powResidueVal169 p ℓ k) ^ j)

/-- **`ℓ`-th power reciprocity, packaged (Phase 223; open/named):**
there exist fixed-modulus data `(M, χ)` satisfying
`FixedModulusPeriod223` and representing both symbols
`(4/·)_ℓ` and `(k/·)_ℓ` on their AP finsets
(`FixedModulusRep223`).  For `a = k` this is the Hecke-character
statement `(k/p)_ℓ = ψ_{ℓ,k}(𝔭) · (supplementary factor at
`p mod M`)`; for `a = 4` it is the same statement with `(2/p)_ℓ²`.
Neither follows from quadratic reciprocity
(`legendreSym.quadratic_reciprocity` in Mathlib; Phase 220's
`HasKroneckerChar220` is the quadratic analogue, also named). -/
def KummerReciprocityHyp223 (k : ℤ) : Prop :=
  ∃ (M : ℕ → ℤ → ℕ → ℕ) (χ : ℕ → ℤ → ℕ → ℕ → ℂ),
    FixedModulusPeriod223 M χ ∧ FixedModulusRep223 k χ

/-- **Summed fixed-modulus `χ²` (Phase 223):** the `(2ℓ)⁻¹`-weighted
sum over `j ≠ 0` of the squared fixed-modulus character sums, for
both `a = 4` and `a = k`, summed over `levelRange169 X`.  Under
`FixedModulusRep223` this equals
`∑_ℓ (χ²_ℓ^{(4)} + χ²_ℓ^{(k)})` (`chiSq221_eq_fixedMod223` below). -/
noncomputable def fixedModChiSqSum223 (k : ℤ)
    (χ : ℕ → ℤ → ℕ → ℕ → ℂ) (X : ℕ) : ℝ :=
  ∑ ℓ ∈ levelRange169 X, (2 * (ℓ : ℝ))⁻¹ *
    ((∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2) +
      ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2)

/-- **Summed fixed-modulus BV input (Phase 223; open/named,
BDH-strength):** for *every* periodic representing pair `(M, χ)`,
the summed fixed-modulus `χ²` above is `O(X√X/(log X)^6)` — the
`DyadicChiSqHyp221` scale.  This is a summed (over `ℓ` and `j`)
large-sieve/BV-shaped input over `ℚ`; it is **not**
`BVChi166` (Phase166BV), which bounds
`∑_{q≤Q} ∑^*_χ ‖ψ(X,χ)‖/φ(q)` with no `ℓ`-varying AP restriction,
and deriving it from `BVChi166` would need in addition Phase 174
conductor grouping and a `π(X; 2ℓ, ·)`-conversion uniform in `ℓ`
— the `ℓ`-summation is the analytic wall, cf. Phase222ChiSq's
header. -/
def SummedFixedModulusBVHyp223 (k : ℤ) : Prop :=
  ∀ (M : ℕ → ℤ → ℕ → ℕ) (χ : ℕ → ℤ → ℕ → ℕ → ℂ),
    FixedModulusPeriod223 M χ → FixedModulusRep223 k χ →
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      fixedModChiSqSum223 k χ X ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Per-level `χ²` in fixed-modulus form (Phase 223):** under the
representation clause for `a` (`E4'` for `a = 4`, `Ek'` for
`a = k`), `χ²_ℓ = (2ℓ)⁻¹ ∑_{j≠0} ‖∑_{p∈AP} χ ℓ a j p‖²`.
Proof: signed Parseval (`parseval_signed221`) identifies
`(2ℓ)·χ²_ℓ` with `∑_{j≠0}‖S_j‖²`, and the representation rewrites
each `S_j` as the fixed-modulus sum. -/
theorem chiSq221_eq_fixedMod223_four {k : ℤ} {X ℓ : ℕ} (hℓp : ℓ.Prime)
    (_hℓ3 : 3 ≤ ℓ) {χ : ℕ → ℤ → ℕ → ℕ → ℂ}
    (hrep : ∀ j : ℕ, j ≠ 0 → j < 2 * ℓ →
      ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
        χ ℓ 4 j p = (powResidueVal169 p ℓ (4 : ℤ)) ^ j) :
    chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) =
      (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2 := by
  have hz : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      (powResidueVal169 p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1 :=
    fun p hp => powResidueVal169_pow_four221 hℓp hp
  have hparse : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSumZ220 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2) =
      (2 * (ℓ : ℝ)) *
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) := by
    unfold chiSq221
    exact parseval_signed221 hℓp.pos hz
  have hterm : ∀ j ∈ (Finset.range (2 * ℓ)).erase 0,
      ‖kummerCharSumZ220 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 =
        ‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2 := by
    intro j hj
    obtain ⟨hj0, hjlt⟩ := Finset.mem_erase.mp hj
    have hjlt2 : j < 2 * ℓ := Finset.mem_range.mp hjlt
    congr 2
    unfold kummerCharSumZ220
    exact Finset.sum_congr rfl fun p hp => (hrep j hj0 hjlt2 p hp).symm
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓp.pos.ne')
  calc chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)
      = (2 * (ℓ : ℝ))⁻¹ *
          ((2 * (ℓ : ℝ)) *
            chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2ℓne, one_mul]
    _ = (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2 := by
        rw [← hparse]
        congr 1
        exact Finset.sum_congr rfl hterm

/-- **`a = k` form of `chiSq221_eq_fixedMod223_four` (Phase 223).** -/
theorem chiSq221_eq_fixedMod223_mk {k : ℤ} (hk : k ≠ 0) {X ℓ : ℕ}
    (hℓp : ℓ.Prime) (_hℓ3 : 3 ≤ ℓ) {χ : ℕ → ℤ → ℕ → ℕ → ℂ}
    (hrep : ∀ j : ℕ, j ≠ 0 → j < 2 * ℓ →
      ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
        χ ℓ k j p = (powResidueVal169 p ℓ k) ^ j) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) =
      (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2 := by
  have hz : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
      (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 :=
    fun p hp => powResidueVal169_pow_mk221 hℓp hk hp
  have hparse : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSumZ220 powResidueVal169 X ℓ k (Ek' ℓ k) j‖ ^ 2) =
      (2 * (ℓ : ℝ)) *
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) := by
    unfold chiSq221
    exact parseval_signed221 hℓp.pos hz
  have hterm : ∀ j ∈ (Finset.range (2 * ℓ)).erase 0,
      ‖kummerCharSumZ220 powResidueVal169 X ℓ k (Ek' ℓ k) j‖ ^ 2 =
        ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2 := by
    intro j hj
    obtain ⟨hj0, hjlt⟩ := Finset.mem_erase.mp hj
    have hjlt2 : j < 2 * ℓ := Finset.mem_range.mp hjlt
    congr 2
    unfold kummerCharSumZ220
    exact Finset.sum_congr rfl fun p hp => (hrep j hj0 hjlt2 p hp).symm
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓp.pos.ne')
  calc chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)
      = (2 * (ℓ : ℝ))⁻¹ *
          ((2 * (ℓ : ℝ)) *
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2ℓne, one_mul]
    _ = (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2 := by
        rw [← hparse]
        congr 1
        exact Finset.sum_congr rfl hterm

/-- **Main derivation (Phase 223; tier A as an implication):**
`KummerReciprocityHyp223 k + SummedFixedModulusBVHyp223 k ⟹
DyadicChiSqHyp221 k`, with the same constant.  Per family,
`∑_ℓ χ²_ℓ^{(a)} = ∑_ℓ (2ℓ)⁻¹∑_{j≠0}‖∑χ‖² ≤` the combined
fixed-modulus sum (`chiSq221_eq_fixedMod223_*`, the other family's
terms being nonnegative), bounded by the BV input. -/
theorem DyadicChiSqHyp221_of_recip223 {k : ℤ} (hk : k ≠ 0)
    (hrec : KummerReciprocityHyp223 k)
    (hbv : SummedFixedModulusBVHyp223 k) : DyadicChiSqHyp221 k := by
  obtain ⟨M, χ, hper, hrep⟩ := hrec
  obtain ⟨C, hC, X₀, hbvX⟩ := hbv M χ hper hrep
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  have hcomb := hbvX X hX
  have htermnn : ∀ ℓ ∈ levelRange169 X,
      (0 : ℝ) ≤ (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2 := by
    intro ℓ _
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have htermnn4 : ∀ ℓ ∈ levelRange169 X,
      (0 : ℝ) ≤ (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2 := by
    intro ℓ _
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have h4le : (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) ≤
      fixedModChiSqSum223 k χ X := by
    unfold fixedModChiSqSum223
    apply Finset.sum_le_sum
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
    rw [chiSq221_eq_fixedMod223_four hℓp h3
      (fun j hj0 hjlt => (hrep X ℓ hℓp h3 j hj0 hjlt).1)]
    have hnn := htermnn ℓ hℓ
    rw [mul_add]
    exact le_add_of_nonneg_right hnn
  have hkle : (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      fixedModChiSqSum223 k χ X := by
    unfold fixedModChiSqSum223
    apply Finset.sum_le_sum
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
    rw [chiSq221_eq_fixedMod223_mk hk hℓp h3
      (fun j hj0 hjlt => (hrep X ℓ hℓp h3 j hj0 hjlt).2)]
    have hnn := htermnn4 ℓ hℓ
    rw [mul_add]
    exact le_add_of_nonneg_left hnn
  exact ⟨h4le.trans hcomb, hkle.trans hcomb⟩

/-- **Off-diagonal consequence (Phase 223):** reciprocity + summed
BV ⟹ `OffDiagChiSqHyp222 k` (Phase222ChiSq:
`OffDiagChiSqHyp222_of_dyadic222`), i.e. the
`∑_{ℓ∈levelRange} offDiagChiSq222_ℓ` bound at the
`X√X/(log X)^6` scale for both families. -/
theorem OffDiagChiSqHyp222_of_recip223 {k : ℤ} (hk : k ≠ 0)
    (hrec : KummerReciprocityHyp223 k)
    (hbv : SummedFixedModulusBVHyp223 k) : OffDiagChiSqHyp222 k :=
  OffDiagChiSqHyp222_of_dyadic222
    (DyadicChiSqHyp221_of_recip223 hk hrec hbv)

/-- **Signed-remainder consequence (Phase 223):** reciprocity +
summed BV ⟹ `KummerSignedRemainder220 k` for `k ≠ 0`, via Phase
221's `KummerSignedRemainder220_of_dyadicChiSq221`. -/
theorem KummerSignedRemainder220_of_recip223 {k : ℤ} (hk : k ≠ 0)
    (hrec : KummerReciprocityHyp223 k)
    (hbv : SummedFixedModulusBVHyp223 k) : KummerSignedRemainder220 k :=
  KummerSignedRemainder220_of_dyadicChiSq221 hk
    (DyadicChiSqHyp221_of_recip223 hk hrec hbv)

/-! ## 6. The `a = 4` part only (deliverable B) -/

/-- **Reciprocity representation for `a = 4` only (Phase 223):**
the `a = 4` clause of `FixedModulusRep223`. -/
def FixedModulusRepFour223 (k : ℤ) (χ : ℕ → ℤ → ℕ → ℕ → ℂ) : Prop :=
  ∀ (X ℓ : ℕ), ℓ.Prime → 3 ≤ ℓ → ∀ j : ℕ, j ≠ 0 → j < 2 * ℓ →
    ∀ p ∈ apFinset169 X ℓ (E4' ℓ k),
      χ ℓ 4 j p = (powResidueVal169 p ℓ (4 : ℤ)) ^ j

/-- **Summed fixed-modulus BV for `a = 4` only (Phase 223;
open/named):** the `a = 4` summand of `SummedFixedModulusBVHyp223`
bounded on its own. -/
def SummedFixedModulusBVFour223 (k : ℤ) : Prop :=
  ∀ (M : ℕ → ℤ → ℕ → ℕ) (χ : ℕ → ℤ → ℕ → ℕ → ℂ),
    FixedModulusPeriod223 M χ → FixedModulusRepFour223 k χ →
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRange169 X, (2 * (ℓ : ℝ))⁻¹ *
          ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            ‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2) ≤
        C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **Summed `χ²` for `a = 4` only (Phase 223):** the first
component of `DyadicChiSqHyp221`, isolated. -/
def FourChiSqSummedHyp223 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k)) ≤
      C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6

/-- **The full reciprocity hypothesis implies the `a = 4`
hypothesis (Phase 223):** projection of `FixedModulusRep223` to
its first clause. -/
theorem FixedModulusRepFour223_of_rep223 {k : ℤ}
    {χ : ℕ → ℤ → ℕ → ℕ → ℂ} (hrep : FixedModulusRep223 k χ) :
    FixedModulusRepFour223 k χ :=
  fun X ℓ hℓp h3 j hj0 hjlt => (hrep X ℓ hℓp h3 j hj0 hjlt).1

/-- **Deliverable B (Phase 223):** `a = 4` reciprocity (existence
of periodic fixed-modulus data representing `(4/·)_ℓ^j`) + the
`a = 4` summed BV input ⟹ the summed `a = 4` `χ²` bound
`FourChiSqSummedHyp223 k`, same constant, by
`chiSq221_eq_fixedMod223_four` levelwise.  This uses the proved
`μ_ℓ` collapse only through Parseval (the `j ≠ 0` sum over
`2ℓ` exponents); the halved form
`two_mul_chiSq221_four223` rewrites the same quantity with `ℓ`
exponents. -/
theorem FourChiSqSummedHyp223_of_recipFour223 {k : ℤ}
    (hrec : ∃ (M : ℕ → ℤ → ℕ → ℕ) (χ : ℕ → ℤ → ℕ → ℕ → ℂ),
      FixedModulusPeriod223 M χ ∧ FixedModulusRepFour223 k χ)
    (hbv : SummedFixedModulusBVFour223 k) : FourChiSqSummedHyp223 k := by
  obtain ⟨M, χ, hper, hrep⟩ := hrec
  obtain ⟨C, hC, X₀, hbvX⟩ := hbv M χ hper hrep
  refine ⟨C, hC, X₀, fun X hX => ?_⟩
  calc (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ (4 : ℤ) (E4' ℓ k))
      = ∑ ℓ ∈ levelRange169 X, (2 * (ℓ : ℝ))⁻¹ *
          ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            ‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro ℓ hℓ
        obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
        exact chiSq221_eq_fixedMod223_four hℓp h3
          (fun j hj0 hjlt => hrep X ℓ hℓp h3 j hj0 hjlt)
    _ ≤ C * (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 :=
        hbvX X hX

/-! ## 7. Equal-value pairs: derivation with the principal input -/

/-- **Medium-range fixed-modulus BV input (Phase 223;
open/named):** for every periodic representing pair, the
medium-range sum of the *unweighted* squared `j ≠ 0` character
sums (both `a = 4` and `a = k`) is `O(X²/(log X)^{A+1})`.
Heuristic scale check: `∑_{j≠0}‖S_j‖² = 2ℓ·χ²_ℓ ≍ X/log X` per
level and `#med ≲ (log X)^{1/2}`, so the left side is
heuristically `≍ X/(log X)^{1/2}` — the stated scale is generous;
the obstruction for `EqualValuePairHyp222` is the principal term
below, not this input. -/
def MediumFixedModulusBVHyp223 (A : ℕ) (k : ℤ) : Prop :=
  ∀ (M : ℕ → ℤ → ℕ → ℕ) (χ : ℕ → ℤ → ℕ → ℕ → ℂ),
    FixedModulusPeriod223 M χ → FixedModulusRep223 k χ →
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ mediumRange221 X,
          ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            (‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2 +
              ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2)) ≤
        C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)

/-- **Principal-term input (Phase 223; open/named, strong):**
`∑_{ℓ∈med} (N_ℓ^{(4)2} + N_ℓ^{(k)2}) ≤ C·X²/(log X)^{A+1}`.
Required by the exact identity `twoMul_offDiagPairs223`; *not*
supplied by the proved bound `N_ℓ ≤ X/(2ℓ) + 1`
(`apFinset169_card_le172`) at this scale for `A ≥ 1` (header
correction 3). -/
def PrincipalPairHyp223 (A : ℕ) (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ mediumRange221 X,
        (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 +
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2)) ≤
      C * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1)

/-- **Equal-value pair derivation (Phase 223; tier A as an
implication):** `KummerReciprocityHyp223 k` +
`MediumFixedModulusBVHyp223 A k` + `PrincipalPairHyp223 A k` ⟹
`EqualValuePairHyp222 A k`, constant `C₁ + C₂`.  Per level,
`(2ℓ)·OffEqSum_ℓ ≤ (∑_{j≠0}‖∑χ‖² over both families) +
(N_4² + N_k²)` by `twoMul_offDiagPairs223` (dropping `−2ℓN ≤ 0`)
and the representation; summing over the medium range and
applying the two inputs gives the bound.  This makes precise
that `EqualValuePairHyp222` is *not* a consequence of `j ≠ 0`
reciprocity/BV alone. -/
theorem EqualValuePairHyp222_of_recip223 {A : ℕ} {k : ℤ} (hk : k ≠ 0)
    (hrec : KummerReciprocityHyp223 k)
    (hbv : MediumFixedModulusBVHyp223 A k)
    (hprin : PrincipalPairHyp223 A k) : EqualValuePairHyp222 A k := by
  obtain ⟨M, χ, hper, hrep⟩ := hrec
  obtain ⟨C₁, hC₁, X₁, hbvX⟩ := hbv M χ hper hrep
  obtain ⟨C₂, hC₂, X₂, hprinX⟩ := hprin
  refine ⟨C₁ + C₂, by linarith, max X₁ X₂, fun X hX => ?_⟩
  have hX₁ : X₁ ≤ X := (le_max_left X₁ X₂).trans hX
  have hX₂ : X₂ ≤ X := (le_max_right X₁ X₂).trans hX
  have hper : ∀ ℓ ∈ mediumRange221 X,
      (2 * (ℓ : ℝ)) * offDiagSum222 X ℓ k ≤
        (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            (‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2 +
              ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2)) +
          (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 +
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2) := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ :=
      mem_levelRange169.mp (mediumRange221_subset_levelRange169 X hℓ)
    have hℓpos : 0 < ℓ := by omega
    have hid4 := twoMul_offDiagPairs223 (X := X) hℓpos
      (a := (4 : ℤ)) (E := E4' ℓ k) (fun p hp => hzFour222 hℓp hp)
    have hidk := twoMul_offDiagPairs223 (X := X) hℓpos
      (a := k) (E := Ek' ℓ k) (fun p hp => hzMk222 hℓp hk hp)
    have hrep4 : ∀ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2 =
          ‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2 := by
      intro j hj
      obtain ⟨hj0, hjlt⟩ := Finset.mem_erase.mp hj
      have hjlt2 : j < 2 * ℓ := Finset.mem_range.mp hjlt
      congr 2
      unfold kummerCharSum169
      exact Finset.sum_congr rfl fun p hp =>
        ((hrep X ℓ hℓp h3 j hj0 hjlt2).1 p hp).symm
    have hrepk : ∀ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ ^ 2 =
          ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2 := by
      intro j hj
      obtain ⟨hj0, hjlt⟩ := Finset.mem_erase.mp hj
      have hjlt2 : j < 2 * ℓ := Finset.mem_range.mp hjlt
      congr 2
      unfold kummerCharSum169
      exact Finset.sum_congr rfl fun p hp =>
        ((hrep X ℓ hℓp h3 j hj0 hjlt2).2 p hp).symm
    have hnn4 : (0 : ℝ) ≤ (2 * (ℓ : ℝ)) *
        ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) :=
      mul_nonneg (by positivity) (Nat.cast_nonneg _)
    have hnnk : (0 : ℝ) ≤ (2 * (ℓ : ℝ)) *
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) :=
      mul_nonneg (by positivity) (Nat.cast_nonneg _)
    have hsum4 : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2) =
        ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2 :=
      Finset.sum_congr rfl hrep4
    have hsumk : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ ^ 2) =
        ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2 :=
      Finset.sum_congr rfl hrepk
    have hsplit : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          (‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2 +
            ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2)) =
        (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            ‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2) +
          ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2 :=
      Finset.sum_add_distrib
    unfold offDiagSum222
    linarith [hid4, hidk, hsum4, hsumk, hsplit, hnn4, hnnk]
  calc (∑ ℓ ∈ mediumRange221 X, (2 * (ℓ : ℝ)) * offDiagSum222 X ℓ k)
      ≤ ∑ ℓ ∈ mediumRange221 X,
          ((∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
              (‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2 +
                ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2)) +
            (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 +
              ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2)) :=
        Finset.sum_le_sum hper
    _ = (∑ ℓ ∈ mediumRange221 X,
          ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            (‖∑ p ∈ apFinset169 X ℓ (E4' ℓ k), χ ℓ 4 j p‖ ^ 2 +
              ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ k j p‖ ^ 2)) +
          ∑ ℓ ∈ mediumRange221 X,
            (((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) ^ 2 +
              ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ^ 2) :=
        Finset.sum_add_distrib
    _ ≤ C₁ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) +
          C₂ * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) :=
        add_le_add (hbvX X hX₁) (hprinX X hX₂)
    _ = (C₁ + C₂) * (X : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ (A + 1) := by ring

end ProofGen.Erdos479
