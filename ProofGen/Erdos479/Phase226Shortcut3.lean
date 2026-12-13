module

public import ProofGen.Erdos479.Phase225SignedAssembly
public import ProofGen.Erdos479.Phase223Orthogonality
public import ProofGen.Erdos479.Phase225ChiSqRepair

/-!
# Erdős Problem 479: Phase 226 — the proposed `a = k` reciprocity shortcut, audited

## The proposal under test (from the task)

For the `a = k` chi-square statistic `chiSq221^{(k)}` at a prime level `ℓ`
(values `z_p = powResidueVal169 p ℓ k ∈ μ_{2ℓ}` on
`AP = apFinset169 X ℓ (Ek' ℓ k)`, class counts `N_v`, total `N`):

```
∑_{j≠0} ‖S_j‖² = 2ℓ · ∑_v (N_v − N/(2ℓ))² ,      E[χ²] = N(2ℓ−1)/(2ℓ) ~ N
```

under equidistribution, heuristically `∑_ℓ χ²_ℓ ≾ ∑_ℓ N_ℓ`, far below the
dyadic target `C·X√X/(log X)⁶`.  The proposal is that `z_p(k)` is determined
by `p mod lcm(2ℓ, 4|k|)` together with an `ℓ`-th power residue symbol of
`p` modulo `k` — i.e. by `(p/k)_ℓ`, a *Dirichlet character modulo the fixed
`k`* — so that each `S_j` is a Dirichlet character sum at modulus
`L = lcm(2ℓ, 4|k|)`, to which Bombieri–Vinogradov at modulus `L` applies.
Splitting at `L ≤ √X/(log X)^B` (BV range) versus `L` large (trivial bound)
was claimed to close the dyadic scale.

## Audit verdict (read first)

**The proposal fails at three independent points.  This file formalises
what is true (the exact split arithmetic and its actual exponent), the
named hypotheses in their precise needed form, and a formal
counterexample to the modulus claim at its first nontrivial instance.**

1. **The modulus `L = lcm(2ℓ, 4|k|)` does not determine the symbol.**
   At `ℓ = 3`, `k = 6` one has `L = 24`, and the choice-independent cubic
   residuosity data `6^((p−1)/3) = 1` in `ZMod p` (the data that, for
   generator-normalised values `z = ζ^t` with `g^t = 6`, is `3 ∣ t`, i.e.
   `z² = 1`; cf. `dvd_dlog_iff223`, `Phase223Orthogonality.lean:186`) takes
   value `true` at `p = 7` and `false` at `p = 31`, although
   `7 ≡ 31 [MOD 24]` and `6 ∣ p − 1` for both (`cubicSymbolMod24_226s3`
   below, proved by `decide`).  Both primes lie in the relevant AP for
   `a = 6`, `ℓ = 3` under the exception-set identification of
   `TRUTH_GATE.md` §0 (`Ek'` prime divisors in `{2,3}` there).  Hence no
   function periodic modulo `L = 24` — in particular no Dirichlet character
   modulo `L`, and a fortiori none factoring through a character modulo
   `k = 6` — represents the canonical symbol.  Mathematically this is the
   expected phenomenon: `ℓ`-th power reciprocity lives over
   `ℚ(ζ_ℓ)` (Hecke characters of `ℚ(ζ_ℓ)`, conductor an ideal of
   `ℤ[ζ_ℓ]`; `Phase223Orthogonality:413`, `Phase224HeckeUniform`), and
   the prime element `π` above `p` is not determined by the rational
   residue `p mod L` (it is determined only up to units/conjugation, and
   `π mod 𝔣` is not a function of `p mod L`).

2. **For `powResidueVal169` itself, periodicity is a coherence assumption,
   not a consequence of the spec.**  `powResidueVal169` is
   `Classical.choose` of `exists_powResidueVal169`; its proved spec
   (`Phase169AvgCheb:282`) fixes only `z^(2ℓ) = 1`, `z = 1 ↔ a^((p−1)/(2ℓ)) = 1`
   and `a = 4 → z^ℓ = 1`.  Admissible twists change individual values and
   norms (`Phase223Orthogonality:27` correction 1;
   `Phase220Canonical` twist example).  The hypothesis `Recip226s3` below
   therefore asserts, for this specific choice function, an extra
   fixed-modulus coherence at the exact modulus `L`.  By point 1 it cannot
   be justified by reciprocity for the canonical symbol; it is recorded
   as a named hypothesis, and every implication using it is conditional.

3. **Dirichlet-character form is type-wrong for large `ℓ` (Tier C).**
   If `(p/k)_ℓ` were a Dirichlet character modulo `4|k|`, its values at
   units would have order dividing `φ(4|k|)`.  For prime `ℓ > φ(4|k|)`
   no such character takes primitive `ℓ`-th root values, while the
   `ℓ`-th power symbol does (for suitable `p`, whenever it is
   nonprincipal — a Chebotarev statement).  More precisely, for prime
   `ℓ > 4|k|` one has `ℓ ∤ φ(lcm(2ℓ,4|k|))` (writing `L = 2ℓ·m/g`,
   `g ∈ {1,2}`, gives `φ(L) = (ℓ−1)φ(m)` with `ℓ` dividing neither
   factor), so no Dirichlet character modulo `L` itself takes primitive
   `ℓ`-th root values at units either.  A periodic *function* modulo `L`
   is a linear combination of Dirichlet characters, not a character;
   expanding it costs `φ(L)` characters and leaves the `BVChi166` setting
   (`Phase166BV:593`, which bounds `∑_{q≤Q}∑^*_χ ‖ψ(X,χ)‖/φ(q)`,
   `ψ`-weighted over all `n`, with range `Q ≤ √X/(log X)^{A+1}`).

## What is proved here

* **Tier A (unconditional):** the exact centred form of `χ²_ℓ^{(k)}` and
  the Parseval identity `∑_{j≠0}‖S_j‖² = 2ℓ·χ²_ℓ^{(k)}`
  (`sum_normSq_k_eq_two_mul_chiSq226s3`); the trivial bound
  `χ²_ℓ^{(k)} ≤ N_ℓ² ≤ (X/(2ℓ)+1)²` (`chiSqK_le_card_sq226s3`,
  `chiSqK_le_apBound226s3`); the modulus arithmetic
  `L ≤ 2ℓ·4|k|`, `L/(2ℓ) ≤ 4|k|`; the heuristic-scale bounds
  `∑_ℓ N_ℓ^{(k)} ≤ 8·X·log X` (`sum_card_apFinsetK_le226s3`, via the
  proved diagonal) and the target/heuristic ratio identity
  (`target_eq_heuristic226s3`); and the cubic counterexample above.
* **Tier A as implications (named hypotheses `Recip226s3`, `BVModulus226s3`):**
  under a reciprocity representation at exact modulus `L`, the `a = k`
  statistic has the fixed-modulus form
  `χ²_ℓ = (2ℓ)⁻¹∑_{j≠0}‖∑_{p∈AP} χ_{ℓ,j}(p)‖²`
  (`chiSqK_eq_fixedMod226s3`, via `chiSq221_eq_fixedMod223_mk`), and the
  factored Dirichlet form implies that representation
  (`exists_recip226s3_of_dirichletFactor226s3`).  The **exact split** at
  an arbitrary threshold `T` (`sum_chiSqK_le_split226s3`) bounds the
  summed `a = k` statistic by three explicit terms: the BV-range term
  `8|k|C·X√X·log X/(log X)^A`, the trivial-tail term
  `12|k|·X²·log X/T`, and `4√X·log X`.
* **Tier A corollary (the BV range does not close):** at the genuine BV
  threshold `T = √X/(log X)^B` the tail term is
  `12|k|·X√X·(log X)^{B+1}` (`sum_chiSqK_le_of_BVrange226s3`), i.e.
  `(log X)^{B+7}` times the dyadic target scale
  `X√X/(log X)^6` (`largeTerm_gap226s3`).  The two ranges
  `L ≤ √X/(log X)^B` and `L ≳ √X·(log X)^6` (where the trivial tail would
  fit) leave an uncovered middle range of width `(log X)^{B+6}`; with
  `BVChi166`-range input the split misses the target by those log powers.
  This is a proved arithmetic obstruction for *this* split, not a
  disproof of `KChiSqOnly225`.
* **Tier A corollary (what range would close):** with the threshold
  widened to `T = √X·(log X)^7` and log saving `A ≥ 7`
  (`WideBV226s3` — **not** `BVChi166`, whose range is
  `√X/(log X)^{A+1}`; the wide range exceeds it by `(log X)^{A+8}` and is
  conclusion-strength averaged equidistribution), one gets
  `KChiSqOnly225 k` (`KChiSqOnly225_of_wide226s3`), and with the repaired
  `a = 4` input `FourPartHyp225 k` the signed remainder
  (`KummerSignedRemainder220_of_wide226s3`, via `master_of_named225`).
  The shortcut as stated addresses only the `a = k` half; the `a = 4`
  half is untouched.

* **Tier C (analysis, not formalised):** the heuristic
  `E[χ²_ℓ] = ((2ℓ−1)/(2ℓ))·N_ℓ` under random assignment, summed via
  `∑N_ℓ ≤ 8X·log X` (proved above) against the target scale with ratio
  `(log X)^7/√X → 0` (`target_eq_heuristic226s3`): the `a = k` chi-square
  target has room to spare *if* equidistribution holds at the proved
  `∑N_ℓ` scale, but proving that equidistribution is exactly the Hecke
  wall (`TRUTH_GATE.md` §4; `KUM_D_meta.md` K2/K6).  The trivial tail
  bound `χ²_ℓ ≤ N_ℓ²` used above is best possible for abstract
  admissible families (concentrated class counts give `χ² ≍ N²`), so no
  purely trivial large-`ℓ` argument can improve the `B+1` exponent.

Blockers (file:line): `Phase223Orthogonality.lean:27` (choice/coherence),
`:423` (`KummerReciprocityHyp223`, general modulus `M(ℓ,a,j)`),
`Phase166BV.lean:593` (`BVChi166` range/form),
`Phase172RemainderSplit.lean:72` (BV-to-Kummer transfer gap),
`Phase169AvgCheb.lean:282` (spec of `powResidueVal169`).
`KChiSqOnly225`, `Recip226s3`, `BVModulus226s3`, `WideBV226s3`,
`KummerSignedRemainder220` and Erdős 479 remain **open**; no infinitude
is claimed.  Conditional results name their hypotheses throughout.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## 1. Exact `a = k` identities and the trivial bound (Tier A) -/

/-- **Centred form of the `a = k` statistic (Phase 226):** `chiSq221` for
`powResidueVal169` at `a = k` is by definition
`∑_{v∈μ_{2ℓ}}(N_v − N/(2ℓ))²`. -/
theorem chiSqK_eq_sum_sq_sub226s3 {X ℓ : ℕ} {k : ℤ} :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) =
      ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v -
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2 :=
  rfl

/-- **Parseval for the `a = k` sums (Phase 226):**
`∑_{j≠0}‖S_j^{(k)}‖² = (2ℓ)·χ²_ℓ^{(k)}`, from
`parseval_signed221169` at prime `ℓ`, `k ≠ 0`. -/
theorem sum_normSq_k_eq_two_mul_chiSq226s3 {X ℓ : ℕ} (hℓp : ℓ.Prime)
    {k : ℤ} (hk : k ≠ 0) :
    (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖ ^ 2) =
      (2 * (ℓ : ℝ)) *
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) := by
  have hz : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
      (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 :=
    fun p hp => powResidueVal169_pow_mk221 hℓp hk hp
  unfold chiSq221
  exact parseval_signed221169 hℓp.pos hz

/-- **Trivial bound `χ²_ℓ^{(k)} ≤ N²` (Phase 226):** the centred sum is
`∑_v N_v² − N²/(2ℓ) ≤ ∑_v N_v² ≤ (∑_v N_v)·N = N²`, since each
`N_v ≤ N`.  This is the best bound available for abstract admissible
families (concentrated counts give `χ² ≍ N²`). -/
theorem chiSqK_le_card_sq226s3 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) ≤
      (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) ^ 2 := by
  have hℓR : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓp.pos.ne'
  have hz : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
      (powResidueVal169 p ℓ k) ^ (2 * ℓ) = 1 :=
    fun p hp => powResidueVal169_pow_mk221 hℓp hk hp
  have hsumN : (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v) =
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) :=
    sum_residueCount221 hℓp.pos hz
  have hcard : (rootsOfUnityFinset221 (2 * ℓ)).card = 2 * ℓ :=
    card_rootsOfUnityFinset221 (by have := hℓp.pos; omega)
  have hexp := sum_sq_sub_const225 (s := rootsOfUnityFinset221 (2 * ℓ))
    (f := residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k))
    (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ)))
  rw [hsumN, hcard] at hexp
  have hcast : (((2 * ℓ : ℕ)) : ℝ) = 2 * (ℓ : ℝ) := by push_cast; ring
  rw [hcast] at hexp
  have hEq : chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) =
      (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
          (residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v) ^ 2) -
        (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) ^ 2 / (2 * (ℓ : ℝ)) := by
    show (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
          (residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v -
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) / (2 * (ℓ : ℝ))) ^ 2) = _
    rw [hexp]
    field_simp
    ring
  have hNvnn : ∀ v : ℂ,
      0 ≤ residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v := by
    intro v
    unfold residueCount221
    positivity
  have hNvle : ∀ v : ℂ,
      residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v ≤
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) := by
    intro v
    unfold residueCount221
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hsumSq : (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
        (residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v) ^ 2) ≤
      (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) ^ 2 := by
    calc (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
            (residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v) ^ 2)
        ≤ ∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
            residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v *
              ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) := by
          apply Finset.sum_le_sum
          intro v _
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (hNvle v) (hNvnn v)
      _ = (∑ v ∈ rootsOfUnityFinset221 (2 * ℓ),
            residueCount221 powResidueVal169 X ℓ k (Ek' ℓ k) v) *
            ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) :=
          (Finset.sum_mul _ _ _).symm
      _ = (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) *
            (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) := by rw [hsumN]
      _ = (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) ^ 2 := by ring
  have hnn : (0 : ℝ) ≤
      (((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) ^ 2 / (2 * (ℓ : ℝ)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  rw [hEq]
  linarith [hsumSq, hnn]

/-- **Trivial per-level bound in AP form (Phase 226):**
`χ²_ℓ^{(k)} ≤ (X/(2ℓ) + 1)²`, combining `chiSqK_le_card_sq226s3` with
`apFinset169_card_le172`. -/
theorem chiSqK_le_apBound226s3 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ}
    (hk : k ≠ 0) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) ≤
      ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) ^ 2 :=
  (chiSqK_le_card_sq226s3 hℓp hk).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (apFinset169_card_le172 hℓp.pos (Ek' ℓ k)) 2)

/-- **Summed AP counts on the `k` family (Phase 226):**
`∑_ℓ N_ℓ^{(k)} ≤ 8·X·log X` for `X ≥ 16`, from `N_ℓ ≤ 2·diag_ℓ`
(`diagChiSq222` is `((2ℓ−1)/(2ℓ))·N_ℓ ≥ N_ℓ/2`) and the proved
`summed diagonal bound `sum_diagChiSq222_le`.  This is the proved
`∑N_ℓ` scale entering the heuristic reading (header, Tier C). -/
theorem sum_card_apFinsetK_le226s3 {k : ℤ} {X : ℕ} (hX16 : 16 ≤ X) :
    (∑ ℓ ∈ levelRange169 X,
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ)) ≤
      8 * (X : ℝ) * Real.log (X : ℝ) := by
  have hper : ∀ ℓ ∈ levelRange169 X,
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) ≤
        2 * diagChiSq222 X ℓ (Ek' ℓ k) := by
    intro ℓ hℓ
    have hℓpos : 0 < ℓ := by
      have := (mem_levelRange169.mp hℓ).1
      omega
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓpos
    have hfrac : (1 / 2 : ℝ) ≤ (2 * (ℓ : ℝ) - 1) / (2 * (ℓ : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (ℓ : ℝ))]
      linarith
    have hnn : (0 : ℝ) ≤ ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) :=
      Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_right hfrac hnn
    unfold diagChiSq222
    linarith
  calc (∑ ℓ ∈ levelRange169 X,
          ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ))
      ≤ ∑ ℓ ∈ levelRange169 X, 2 * diagChiSq222 X ℓ (Ek' ℓ k) :=
        Finset.sum_le_sum hper
    _ = 2 * ∑ ℓ ∈ levelRange169 X, diagChiSq222 X ℓ (Ek' ℓ k) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (4 * (X : ℝ) * Real.log (X : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (sum_diagChiSq222_le hX16 (fun ℓ => Ek' ℓ k)) (by norm_num)
    _ = 8 * (X : ℝ) * Real.log (X : ℝ) := by ring

/-- **Heuristic/target ratio identity (Phase 226):** the dyadic scale
`X√X/(log X)⁶` equals `(√X/(log X)⁷)·(X·log X)`: a bound at the proved
`∑N_ℓ ≤ 8X·log X` scale would beat the target by the factor
`(log X)⁷/√X` (up to constants), *were* `χ²_ℓ` of order `N_ℓ`
(equidistribution; Tier C). -/
theorem target_eq_heuristic226s3 {X : ℕ} (hL : Real.log (X : ℝ) ≠ 0) :
    (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 =
      (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 7) *
        ((X : ℝ) * Real.log (X : ℝ)) := by
  field_simp

/-! ## 2. The cubic counterexample to periodicity modulo `L` (Tier A) -/

/-- **The proposed modulus fails at `(ℓ, k) = (3, 6)` (Phase 226):**
`L = lcm(6, 24) = 24`; `7 ≡ 31 [MOD 24]`, both primes split mod `6`, yet
`6` is a cubic residue mod `7` (`6² = 1`) and not mod `31`
(`6¹⁰ ≠ 1`).  The cubic residuosity bit is the choice-independent
divisibility datum `3 ∣ t ↔ a^((p−1)/3) = 1` (`dvd_dlog_iff223`), i.e.
`z² = 1` for generator-normalised values; it is not periodic modulo the
proposed `L`.  Hence no periodic-mod-`L` function, and in particular no
Dirichlet character modulo `L` factoring through a character modulo
`k = 6`, represents the canonical symbol at `(3, 6)`. -/
theorem cubicSymbolMod24_226s3 :
    ((6 : ℤ) : ZMod 7) ^ ((7 - 1) / 3) = 1 ∧
      ((6 : ℤ) : ZMod 31) ^ ((31 - 1) / 3) ≠ 1 ∧
      (7 : ℕ) ≡ 31 [MOD Nat.lcm (2 * 3) (4 * (6 : ℤ).natAbs)] ∧
      Nat.Prime 7 ∧ Nat.Prime 31 ∧ 2 * 3 ∣ 7 - 1 ∧ 2 * 3 ∣ 31 - 1 := by
  refine ⟨by decide, by decide, by decide, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-! ## 3. Modulus `L`, reciprocity at `L`, and the Dirichlet-factor form -/

/-- **The proposed modulus (Phase 226):** `L(ℓ, k) = lcm(2ℓ, 4|k|)`. -/
noncomputable def modulusL226s3 (k : ℤ) (ℓ : ℕ) : ℕ :=
  Nat.lcm (2 * ℓ) (4 * k.natAbs)

/-- `2ℓ ∣ L(ℓ, k)`. -/
theorem two_mul_dvd_modulusL226s3 (k : ℤ) (ℓ : ℕ) :
    2 * ℓ ∣ modulusL226s3 k ℓ :=
  Nat.dvd_lcm_left _ _

/-- `4|k| ∣ L(ℓ, k)`. -/
theorem four_natAbs_dvd_modulusL226s3 (k : ℤ) (ℓ : ℕ) :
    4 * k.natAbs ∣ modulusL226s3 k ℓ :=
  Nat.dvd_lcm_right _ _

/-- **Modulus bound (Phase 226):** `(L(ℓ,k) : ℝ) ≤ 8|k|·ℓ` for `ℓ > 0`,
`k ≠ 0`, from `Nat.lcm_le_mul`. -/
theorem modulusL226s3_le {k : ℤ} (hk : k ≠ 0) {ℓ : ℕ} (hℓ : 0 < ℓ) :
    (modulusL226s3 k ℓ : ℝ) ≤ 8 * (k.natAbs : ℝ) * (ℓ : ℝ) := by
  have hkpos : 0 < 4 * k.natAbs := by
    have : 0 < k.natAbs := Int.natAbs_pos.mpr hk
    omega
  have hle : modulusL226s3 k ℓ ≤ (2 * ℓ) * (4 * k.natAbs) :=
    Nat.lcm_le_mul (by omega) hkpos
  have hR : (modulusL226s3 k ℓ : ℝ) ≤ ((2 * ℓ) * (4 * k.natAbs) : ℕ) := by
    exact_mod_cast hle
  push_cast at hR
  calc (modulusL226s3 k ℓ : ℝ) ≤ (2 * (ℓ : ℝ)) * (4 * (k.natAbs : ℝ)) := hR
    _ = 8 * (k.natAbs : ℝ) * (ℓ : ℝ) := by ring

/-- **Ratio bound (Phase 226):** `L(ℓ,k)/(2ℓ) ≤ 4|k|` for `ℓ > 0`,
`k ≠ 0` — the factor converting a summed-over-`j` BV bound at modulus
`L` into a per-level `χ²` bound of order `|k|·X/(log X)^A`. -/
theorem modulusL226s3_div_two_mul_le {k : ℤ} (hk : k ≠ 0) {ℓ : ℕ}
    (hℓ : 0 < ℓ) :
    (modulusL226s3 k ℓ : ℝ) / (2 * (ℓ : ℝ)) ≤ 4 * (k.natAbs : ℝ) := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (ℓ : ℝ))]
  have h := modulusL226s3_le hk hℓ
  calc (modulusL226s3 k ℓ : ℝ) ≤ 8 * (k.natAbs : ℝ) * (ℓ : ℝ) := h
    _ = 4 * (k.natAbs : ℝ) * (2 * (ℓ : ℝ)) := by ring

/-- **`a = k` reciprocity at the exact modulus `L` (Phase 226; open/named):**
there is a function `χ ℓ j p`, periodic in `p` modulo
`L(ℓ,k) = lcm(2ℓ, 4|k|)`, agreeing with `(powResidueVal169 p ℓ k)^j` on
the `Ek'` AP finsets.  This is the precise content of the proposal
"`z_p(k)` depends only on `p mod L`".  It is a coherence assumption on
the `Classical.choose` values (header point 2), and for the canonical
symbol it is false already at `(3, 6)` (header point 1); it is *not*
expected to follow from any reciprocity law at the rational modulus
`L`, the true law being Hecke-theoretic over `ℚ(ζ_ℓ)`. -/
def Recip226s3 (k : ℤ) (χ : ℕ → ℕ → ℕ → ℂ) : Prop :=
  (∀ ℓ j x y, x ≡ y [MOD modulusL226s3 k ℓ] → χ ℓ j x = χ ℓ j y) ∧
    ∀ (X ℓ : ℕ), ℓ.Prime → 3 ≤ ℓ → ∀ j : ℕ, j ≠ 0 → j < 2 * ℓ →
      ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
        χ ℓ j p = (powResidueVal169 p ℓ k) ^ j

/-- **Factored Dirichlet form (Phase 226; open/named):** the values
`(powResidueVal169 p ℓ k)^j` factor as `ε_ℓ(p)·(ψ_ℓ(p))^j` with `ψ`
periodic modulo `L(ℓ,k)` (the proposed `(p/k)_ℓ` factor) and `ε`
periodic modulo `2ℓ` (the supplementary/AP factor).  With `ψ`
merely periodic this is a repackaging of `Recip226s3`; with `ψ` a
genuine Dirichlet character it is type-wrong for large prime `ℓ`
(header point 3, Tier C). -/
def DirichletFactor226s3 (k : ℤ) (ψ ε : ℕ → ℕ → ℂ) : Prop :=
  (∀ ℓ x y, x ≡ y [MOD modulusL226s3 k ℓ] → ψ ℓ x = ψ ℓ y) ∧
    (∀ ℓ x y, x ≡ y [MOD 2 * ℓ] → ε ℓ x = ε ℓ y) ∧
    ∀ (X ℓ : ℕ), ℓ.Prime → 3 ≤ ℓ → ∀ j : ℕ, j ≠ 0 → j < 2 * ℓ →
      ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k),
        (powResidueVal169 p ℓ k) ^ j = ε ℓ p * (ψ ℓ p) ^ j

/-- **Reduction (Phase 226, Tier A as an implication):** the factored
Dirichlet form at modulus `L` gives a reciprocity representation
`Recip226s3` with `χ ℓ j p = ε_ℓ(p)·(ψ_ℓ(p))^j`, periodic modulo `L`
(using `2ℓ ∣ L` to transport the `ε`-periodicity). -/
theorem exists_recip226s3_of_dirichletFactor226s3 {k : ℤ}
    {ψ ε : ℕ → ℕ → ℂ} (h : DirichletFactor226s3 k ψ ε) :
    ∃ χ : ℕ → ℕ → ℕ → ℂ, Recip226s3 k χ := by
  obtain ⟨hψ, hε, hrep⟩ := h
  refine ⟨fun ℓ j p => ε ℓ p * (ψ ℓ p) ^ j, ⟨?_, ?_⟩⟩
  · intro ℓ j x y hxy
    have hxy2 : x ≡ y [MOD 2 * ℓ] :=
      Nat.ModEq.of_dvd (two_mul_dvd_modulusL226s3 k ℓ) hxy
    show ε ℓ x * (ψ ℓ x) ^ j = ε ℓ y * (ψ ℓ y) ^ j
    rw [hε ℓ x y hxy2, hψ ℓ x y hxy]
  · intro X ℓ hℓp h3 j hj0 hjlt p hp
    exact (hrep X ℓ hℓp h3 j hj0 hjlt p hp).symm

/-- **Fixed-modulus form of the `a = k` statistic (Phase 226):** under
`Recip226s3 k χ`, `χ²_ℓ^{(k)} = (2ℓ)⁻¹∑_{j≠0}‖∑_{p∈AP} χ ℓ j p‖²` —
each `S_j` is the fixed-modulus sum.  Via
`chiSq221_eq_fixedMod223_mk`. -/
theorem chiSqK_eq_fixedMod226s3 {k : ℤ} (hk : k ≠ 0) {χ : ℕ → ℕ → ℕ → ℂ}
    (hrec : Recip226s3 k χ) {X ℓ : ℕ} (hℓp : ℓ.Prime) (h3 : 3 ≤ ℓ) :
    chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) =
      (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ j p‖ ^ 2 :=
  chiSq221_eq_fixedMod223_mk (χ := fun _ℓ _a j p => χ _ℓ j p) hk hℓp h3
    (fun j hj0 hjlt => hrec.2 X ℓ hℓp h3 j hj0 hjlt)

/-! ## 4. The BV input at modulus `L` and the exact split (Tier A) -/

/-- **BV-type input at modulus `L`, summed over `j` (Phase 226;
open/named):** for levels whose modulus `L(ℓ,k)` lies in the range
`≤ T X`, `∑_{j≠0}‖∑_{p∈AP} χ ℓ j p‖² ≤ C·L·X/(log X)^A`.  This is the
precise analytic input the proposal needs.  It is **not** `BVChi166`
(`Phase166BV:593`): that bounds `ψ`-weighted primitive Dirichlet sums
averaged over `q ≤ Q ≤ √X/(log X)^{A+1}`, with no AP restriction and no
`ℓ`-varying periodic functions; transporting it to this form needs the
conductor-grouping and `π↔ψ` conversions that are separate walls
(`Phase172RemainderSplit:72`). -/
def BVModulus226s3 (k : ℤ) (χ : ℕ → ℕ → ℕ → ℂ) (A : ℕ) (C : ℝ)
    (T : ℕ → ℝ) : Prop :=
  0 < C ∧
    ∀ (X ℓ : ℕ), 16 ≤ X → ℓ.Prime → 3 ≤ ℓ →
      (modulusL226s3 k ℓ : ℝ) ≤ T X →
      (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ j p‖ ^ 2) ≤
        C * (modulusL226s3 k ℓ : ℝ) * (X : ℝ) / (Real.log (X : ℝ)) ^ A

/-- **The exact split at an arbitrary threshold (Phase 226, Tier A as an
implication):** under `Recip226s3 k χ` and `BVModulus226s3 k χ A C T`,
for every `X ≥ 16` and every threshold value `T X > 0`,

```
∑_{ℓ∈levelRange} χ²_ℓ^{(k)}
  ≤ 8|k|C · X√X·log X/(log X)^A   (BV range: L ≤ T X)
  + 12|k| · X²·log X/(T X)        (trivial tail: χ²_ℓ ≤ N_ℓ²)
  + 4√X·log X                     (the +1 in N_ℓ ≤ X/(2ℓ)+1).
```

Small levels use `chiSqK_eq_fixedMod226s3`, the BV input, and
`L/(2ℓ) ≤ 4|k|`, summed over `#levelRange ≤ 2√X·log X`.  Large levels use
`chiSqK_le_apBound226s3` expanded as `X²/(2ℓ²) + 2`, the tail estimate
`ℓ⁻¹ ≤ 8|k|/(T X)` (from `T X < L ≤ 8|k|ℓ`), and
`∑_{levelRange} ℓ⁻¹ ≤ 3·log X` (`sum_inv_levelRange222`). -/
theorem sum_chiSqK_le_split226s3 {k : ℤ} (hk : k ≠ 0)
    {χ : ℕ → ℕ → ℕ → ℂ} {A : ℕ} {C : ℝ} {T : ℕ → ℝ}
    (hrec : Recip226s3 k χ) (hBV : BVModulus226s3 k χ A C T)
    {X : ℕ} (hX16 : 16 ≤ X) (hT : 0 < T X) :
    (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      (8 * (k.natAbs : ℝ) * C) *
          ((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
            (Real.log (X : ℝ)) ^ A +
        (12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) / T X +
        4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  obtain ⟨hC, hBV'⟩ := hBV
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_of_ge_sixteen221 hX16
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hkpos : (0 : ℝ) < (k.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hk
  have hkR : (0 : ℝ) ≤ (k.natAbs : ℝ) := hkpos.le
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hcardR : ((levelRange169 X).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
    card_levelRange169_le X hX16
  -- Per-level BV-range bound: χ²_ℓ ≤ 4|k|·C·X/(log X)^A.
  have hsmallper : ∀ ℓ ∈ (levelRange169 X).filter
        (fun ℓ => (modulusL226s3 k ℓ : ℝ) ≤ T X),
      chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) ≤
        (4 * (k.natAbs : ℝ) * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
    intro ℓ hℓ
    obtain ⟨hℓlev, hℓT⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓlev
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
    have hbound := hBV' X ℓ hX16 hℓp h3 hℓT
    have hSnn : (0 : ℝ) ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      div_nonneg (mul_nonneg hC.le hXnn) (pow_nonneg hlogpos.le A)
    have hℓne : (2 * (ℓ : ℝ)) ≠ 0 := (by positivity : (0 : ℝ) < 2 * (ℓ : ℝ)).ne'
    have hlogAne : (Real.log (X : ℝ)) ^ A ≠ 0 := pow_ne_zero _ hlogpos.ne'
    calc chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)
        = (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
            ‖∑ p ∈ apFinset169 X ℓ (Ek' ℓ k), χ ℓ j p‖ ^ 2 :=
          chiSqK_eq_fixedMod226s3 hk hrec hℓp h3
      _ ≤ (2 * (ℓ : ℝ))⁻¹ *
            (C * (modulusL226s3 k ℓ : ℝ) * (X : ℝ) /
              (Real.log (X : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = ((modulusL226s3 k ℓ : ℝ) / (2 * (ℓ : ℝ))) *
            (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
          field_simp
      _ ≤ (4 * (k.natAbs : ℝ)) * (C * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_right
            (modulusL226s3_div_two_mul_le hk hℓp.pos) hSnn
      _ = (4 * (k.natAbs : ℝ) * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
          ring
  have hsmall : (∑ ℓ ∈ (levelRange169 X).filter
        (fun ℓ => (modulusL226s3 k ℓ : ℝ) ≤ T X),
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      (8 * (k.natAbs : ℝ) * C) *
          ((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
            (Real.log (X : ℝ)) ^ A := by
    have hconstnn : (0 : ℝ) ≤
        (4 * (k.natAbs : ℝ) * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      div_nonneg (mul_nonneg (by positivity) hXnn) (pow_nonneg hlogpos.le A)
    have hcardsmall : (((levelRange169 X).filter
          (fun ℓ => (modulusL226s3 k ℓ : ℝ) ≤ T X)).card : ℝ) ≤
        2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
      (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
        _ ≤ ((levelRange169 X).card : ℝ)).trans hcardR
    calc (∑ ℓ ∈ (levelRange169 X).filter
            (fun ℓ => (modulusL226s3 k ℓ : ℝ) ≤ T X),
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))
        ≤ ∑ _ℓ ∈ (levelRange169 X).filter
            (fun ℓ => (modulusL226s3 k ℓ : ℝ) ≤ T X),
            (4 * (k.natAbs : ℝ) * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          Finset.sum_le_sum hsmallper
      _ = (((levelRange169 X).filter
              (fun ℓ => (modulusL226s3 k ℓ : ℝ) ≤ T X)).card : ℝ) *
            ((4 * (k.natAbs : ℝ) * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
            ((4 * (k.natAbs : ℝ) * C) * (X : ℝ) / (Real.log (X : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_right hcardsmall hconstnn
      _ = (8 * (k.natAbs : ℝ) * C) *
            ((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
              (Real.log (X : ℝ)) ^ A := by ring
  -- Per-level trivial bound, expanded.
  have hlargeper : ∀ ℓ ∈ levelRange169 X,
      ℓ ∈ (levelRange169 X).filter
          (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X) →
      chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k) ≤
        (X : ℝ) ^ 2 / (2 * (ℓ : ℝ) ^ 2) + 2 := by
    intro ℓ hℓ _
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
    have hℓne : (ℓ : ℝ) ≠ 0 := hℓR.ne'
    have hle := chiSqK_le_apBound226s3 (X := X) hℓp hk
    have ha2 : ((X : ℝ) / (2 * (ℓ : ℝ))) ^ 2 =
        (X : ℝ) ^ 2 / (4 * (ℓ : ℝ) ^ 2) := by
      field_simp
      ring
    have hsq : ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) ^ 2 ≤
        2 * ((X : ℝ) / (2 * (ℓ : ℝ))) ^ 2 + 2 := by
      nlinarith [sq_nonneg ((X : ℝ) / (2 * (ℓ : ℝ)) - 1)]
    refine hle.trans ?_
    rw [ha2] at hsq
    refine hsq.trans_eq ?_
    field_simp
    ring
  -- The tail harmonic estimate over the large levels.
  have hinvle : ∀ ℓ ∈ (levelRange169 X).filter
        (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X),
      (ℓ : ℝ)⁻¹ ≤ 8 * (k.natAbs : ℝ) / T X := by
    intro ℓ hℓ
    obtain ⟨hℓlev, hℓT⟩ := Finset.mem_filter.mp hℓ
    have hℓp : ℓ.Prime := (mem_levelRange169.mp hℓlev).2.2.1
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
    have hTlt : T X < (modulusL226s3 k ℓ : ℝ) := not_le.mp hℓT
    have hTle : T X ≤ 8 * (k.natAbs : ℝ) * (ℓ : ℝ) :=
      hTlt.le.trans (modulusL226s3_le hk hℓp.pos)
    rw [le_div_iff₀ hT]
    have hmul := mul_le_mul_of_nonneg_right hTle (inv_nonneg.mpr hℓR.le)
    have hℓne : (ℓ : ℝ) ≠ 0 := hℓR.ne'
    have heq : (8 * (k.natAbs : ℝ) * (ℓ : ℝ)) * (ℓ : ℝ)⁻¹ =
        8 * (k.natAbs : ℝ) := by
      field_simp
    rw [heq] at hmul
    calc (ℓ : ℝ)⁻¹ * T X = T X * (ℓ : ℝ)⁻¹ := by ring
      _ ≤ 8 * (k.natAbs : ℝ) := hmul
  have hsumInvLarge : (∑ ℓ ∈ (levelRange169 X).filter
        (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X), (ℓ : ℝ)⁻¹) ≤
      3 * Real.log (X : ℝ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => inv_nonneg.mpr (Nat.cast_nonneg i))).trans
      (sum_inv_levelRange222 hX16)
  have hcardlarge : (((levelRange169 X).filter
        (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X)).card : ℝ) ≤
      2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
    (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _) :
      _ ≤ ((levelRange169 X).card : ℝ)).trans hcardR
  have hlarge : (∑ ℓ ∈ (levelRange169 X).filter
        (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X),
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      (12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) / T X +
        4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
    have hmain : (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X),
          (X : ℝ) ^ 2 / (2 * (ℓ : ℝ) ^ 2)) ≤
        (12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) / T X := by
      have hterm : ∀ ℓ ∈ (levelRange169 X).filter
            (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X),
          (X : ℝ) ^ 2 / (2 * (ℓ : ℝ) ^ 2) ≤
            ((X : ℝ) ^ 2 / 2) * ((ℓ : ℝ)⁻¹) *
              (8 * (k.natAbs : ℝ) / T X) := by
        intro ℓ hℓ
        have hℓp : ℓ.Prime :=
          (mem_levelRange169.mp (Finset.mem_filter.mp hℓ).1).2.2.1
        have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓp.pos
        have hsq : ((ℓ : ℝ)⁻¹) ^ 2 ≤
            (ℓ : ℝ)⁻¹ * (8 * (k.natAbs : ℝ) / T X) := by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_left (hinvle ℓ hℓ)
            (inv_nonneg.mpr hℓR.le)
        have hℓne : (ℓ : ℝ) ≠ 0 := hℓR.ne'
        have heq : (X : ℝ) ^ 2 / (2 * (ℓ : ℝ) ^ 2) =
            ((X : ℝ) ^ 2 / 2) * ((ℓ : ℝ)⁻¹) ^ 2 := by
          field_simp
        rw [heq]
        calc ((X : ℝ) ^ 2 / 2) * ((ℓ : ℝ)⁻¹) ^ 2
            ≤ ((X : ℝ) ^ 2 / 2) * ((ℓ : ℝ)⁻¹ * (8 * (k.natAbs : ℝ) / T X)) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = ((X : ℝ) ^ 2 / 2) * ((ℓ : ℝ)⁻¹) *
                (8 * (k.natAbs : ℝ) / T X) := by ring
      calc (∑ ℓ ∈ (levelRange169 X).filter
              (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X),
              (X : ℝ) ^ 2 / (2 * (ℓ : ℝ) ^ 2))
          ≤ ∑ ℓ ∈ (levelRange169 X).filter
              (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X),
              ((X : ℝ) ^ 2 / 2) * ((ℓ : ℝ)⁻¹) *
                (8 * (k.natAbs : ℝ) / T X) :=
            Finset.sum_le_sum hterm
        _ = ((X : ℝ) ^ 2 / 2) * (8 * (k.natAbs : ℝ) / T X) *
              (∑ ℓ ∈ (levelRange169 X).filter
                (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X), (ℓ : ℝ)⁻¹) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro ℓ _
            ring
        _ ≤ ((X : ℝ) ^ 2 / 2) * (8 * (k.natAbs : ℝ) / T X) *
              (3 * Real.log (X : ℝ)) := by
            apply mul_le_mul_of_nonneg_left hsumInvLarge
            positivity
        _ = (12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) / T X := by
            have hTne : T X ≠ 0 := hT.ne'
            field_simp
            ring
    calc (∑ ℓ ∈ (levelRange169 X).filter
            (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X),
            chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))
        ≤ ∑ ℓ ∈ (levelRange169 X).filter
            (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X),
            ((X : ℝ) ^ 2 / (2 * (ℓ : ℝ) ^ 2) + 2) :=
          Finset.sum_le_sum fun ℓ hℓ =>
            hlargeper ℓ (Finset.mem_filter.mp hℓ).1 hℓ
      _ = (∑ ℓ ∈ (levelRange169 X).filter
              (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X),
              (X : ℝ) ^ 2 / (2 * (ℓ : ℝ) ^ 2)) +
            2 * (((levelRange169 X).filter
              (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X)).card : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ (12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) / T X +
            2 * (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) :=
          add_le_add hmain
            (mul_le_mul_of_nonneg_left hcardlarge (by norm_num))
      _ = (12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) / T X +
            4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring
  -- Assemble the split.
  have hsplit := Finset.sum_filter_add_sum_filter_not (levelRange169 X)
    (fun ℓ => (modulusL226s3 k ℓ : ℝ) ≤ T X)
    (fun ℓ => chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))
  rw [← hsplit]
  calc (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ => (modulusL226s3 k ℓ : ℝ) ≤ T X),
          chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) +
        (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ => ¬ (modulusL226s3 k ℓ : ℝ) ≤ T X),
          chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))
      ≤ ((8 * (k.natAbs : ℝ) * C) *
            ((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
              (Real.log (X : ℝ)) ^ A) +
          ((12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) / T X +
            4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) :=
        add_le_add hsmall hlarge
    _ = (8 * (k.natAbs : ℝ) * C) *
            ((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
              (Real.log (X : ℝ)) ^ A +
          (12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) / T X +
          4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by ring

/-! ## 5. Instantiations: the BV range misses, the wide range closes -/

/-- **Gap identity for the trivial tail (Phase 226):** at the BV
threshold the tail term `12|k|·X√X·(log X)^{B+1}` is
`12|k|·(log X)^{B+7}` times the dyadic target scale
`X√X/(log X)^6` — the split misses `KChiSqOnly225` by `(log X)^{B+7}`. -/
theorem largeTerm_gap226s3 {X : ℕ} (B : ℕ) (m : ℝ)
    (hL : Real.log (X : ℝ) ≠ 0) :
    (12 * m) * (X : ℝ) * Real.sqrt (X : ℝ) *
        (Real.log (X : ℝ)) ^ (B + 1) =
      (12 * m) * (Real.log (X : ℝ)) ^ (B + 7) *
        ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
  rw [show B + 7 = (B + 1) + 6 from by ring, pow_add]
  field_simp
  ring

/-- **Tail term at the BV threshold (Phase 226):**
`X²·log X/(√X/(log X)^B) = X√X·(log X)^{B+1}`. -/
theorem tailTerm_BVrange226s3 {X : ℕ} (B : ℕ) (hX : 16 ≤ X) :
    (12 * (1 : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) /
        (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B) =
      (12 * (1 : ℝ)) * ((X : ℝ) * Real.sqrt (X : ℝ)) *
        (Real.log (X : ℝ)) ^ (B + 1) := by
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    (zero_lt_one.trans_le (one_le_log_of_ge_sixteen221 hX))
  have hsqrtpos : (0 : ℝ) < Real.sqrt (X : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < X))
  have hSS : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have hlogne : Real.log (X : ℝ) ≠ 0 := hlogpos.ne'
  have hlogBne : (Real.log (X : ℝ)) ^ B ≠ 0 := pow_ne_zero _ hlogne
  have hsqrtne : Real.sqrt (X : ℝ) ≠ 0 := hsqrtpos.ne'
  have hX2 : (X : ℝ) ^ 2 = (X : ℝ) * Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := by
    calc (X : ℝ) ^ 2 = (X : ℝ) * (X : ℝ) := by ring
      _ = (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by rw [hSS]
      _ = (X : ℝ) * Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := by ring
  rw [hX2, pow_succ]
  field_simp

/-- **Split bound at the genuine BV range (Phase 226, Tier A as an
implication):** under `Recip226s3` and a BV input valid for
`L ≤ √X/(log X)^B`, the summed `a = k` statistic is at most the
BV-range term plus `12|k|·X√X·(log X)^{B+1}` plus `4√X·log X`.  The
middle term exceeds the dyadic target scale by `(log X)^{B+7}`
(`largeTerm_gap226s3` with the `12|k|` factor restored by linearity
in the proof below): **the proposed split does not close
`KChiSqOnly225`** at any fixed `B`, because the trivial tail over
`L > √X/(log X)^B` is too large by those log powers. -/
theorem sum_chiSqK_le_of_BVrange226s3 {k : ℤ} (hk : k ≠ 0)
    {χ : ℕ → ℕ → ℕ → ℂ} {A B : ℕ} {C : ℝ}
    (hrec : Recip226s3 k χ)
    (hBV : BVModulus226s3 k χ A C
      (fun X => Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B))
    {X : ℕ} (hX16 : 16 ≤ X) :
    (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      (8 * (k.natAbs : ℝ) * C) *
          ((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
            (Real.log (X : ℝ)) ^ A +
        (12 * (k.natAbs : ℝ)) * ((X : ℝ) * Real.sqrt (X : ℝ)) *
          (Real.log (X : ℝ)) ^ (B + 1) +
        4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := by
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    (zero_lt_one.trans_le (one_le_log_of_ge_sixteen221 hX16))
  have hsqrtpos : (0 : ℝ) < Real.sqrt (X : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < X))
  have hT : (0 : ℝ) < Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B :=
    div_pos hsqrtpos (pow_pos hlogpos B)
  have hsplit := sum_chiSqK_le_split226s3 hk hrec hBV hX16 hT
  have heq : (12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) /
        (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B) =
      (12 * (k.natAbs : ℝ)) * ((X : ℝ) * Real.sqrt (X : ℝ)) *
        (Real.log (X : ℝ)) ^ (B + 1) := by
    calc (12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) /
            (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B)
        = (k.natAbs : ℝ) *
            ((12 * (1 : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) /
              (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B)) := by ring
      _ = (k.natAbs : ℝ) *
            ((12 * (1 : ℝ)) * ((X : ℝ) * Real.sqrt (X : ℝ)) *
              (Real.log (X : ℝ)) ^ (B + 1)) := by
          rw [tailTerm_BVrange226s3 B hX16]
      _ = (12 * (k.natAbs : ℝ)) * ((X : ℝ) * Real.sqrt (X : ℝ)) *
            (Real.log (X : ℝ)) ^ (B + 1) := by ring
  change (∑ ℓ ∈ levelRange169 X,
        chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k)) ≤
      (8 * (k.natAbs : ℝ) * C) *
          ((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
            (Real.log (X : ℝ)) ^ A +
        (12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) /
          (Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B) +
        4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) at hsplit
  rwa [heq] at hsplit

/-- **Wide-range BV input (Phase 226; open/named, conclusion-strength):**
the BV-modulus bound with the threshold widened to
`T X = √X·(log X)^7`.  This range exceeds the `BVChi166` range
`Q ≤ √X/(log X)^{A+1}` by the factor `(log X)^{A+8}`; assuming it is
assuming averaged equidistribution in the middle range, not a
consequence of Bombieri–Vinogradov. -/
def WideBV226s3 (k : ℤ) (χ : ℕ → ℕ → ℕ → ℂ) (A : ℕ) (C : ℝ) : Prop :=
  BVModulus226s3 k χ A C (fun X => Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 7)

/-- **Tail term at the wide threshold (Phase 226):**
`12|k|·X²·log X/(√X·(log X)^7) = 12|k|·X√X/(log X)^6`. -/
theorem tailTerm_wide226s3 {X : ℕ} (m : ℝ) (hX : 16 ≤ X) :
    (12 * m) * (X : ℝ) ^ 2 * Real.log (X : ℝ) /
        (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 7) =
      (12 * m) * ((X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6) := by
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) :=
    (zero_lt_one.trans_le (one_le_log_of_ge_sixteen221 hX))
  have hsqrtpos : (0 : ℝ) < Real.sqrt (X : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < X))
  have hSS : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg X)
  have hlogne : Real.log (X : ℝ) ≠ 0 := hlogpos.ne'
  have hlog7ne : (Real.log (X : ℝ)) ^ 7 ≠ 0 := pow_ne_zero _ hlogne
  have hsqrtne : Real.sqrt (X : ℝ) ≠ 0 := hsqrtpos.ne'
  have hX2 : (X : ℝ) ^ 2 = (X : ℝ) * Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := by
    calc (X : ℝ) ^ 2 = (X : ℝ) * (X : ℝ) := by ring
      _ = (X : ℝ) * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) := by rw [hSS]
      _ = (X : ℝ) * Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) := by ring
  have hlog7eq : (Real.log (X : ℝ)) ^ 7 =
      Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 6 := by ring
  rw [hX2, hlog7eq]
  field_simp

/-- **Wide range closes the `a = k` dyadic scale (Phase 226, Tier A as
an implication):** under `Recip226s3 k χ`, a wide-range BV input
(`WideBV226s3 k χ A C` with `7 ≤ A`), the summed `a = k` statistic is
`O(X√X/(log X)^6)` — exactly `KChiSqOnly225 k`.  The `4√X·log X`
remainder is absorbed eventually via `(log X)^7 ≤ √X/4`
(`eventually_log_pow_le_sqrt172` at `ε' = 1/4`).  The hypothesis is
conclusion-strength in range (see `WideBV226s3`); this records
precisely which averaged input at modulus `L` would suffice. -/
theorem KChiSqOnly225_of_wide226s3 {k : ℤ} (hk : k ≠ 0)
    {χ : ℕ → ℕ → ℕ → ℂ} {A : ℕ} (hA : 7 ≤ A) {C : ℝ}
    (hrec : Recip226s3 k χ) (hWide : WideBV226s3 k χ A C) :
    KChiSqOnly225 k := by
  obtain ⟨X₂, hX₂⟩ := eventually_log_pow_le_sqrt172 (n := 7) (by norm_num)
    (ε' := (1 : ℝ) / 4) (by norm_num)
  have hkpos : (0 : ℝ) < (k.natAbs : ℝ) := by
    exact_mod_cast Int.natAbs_pos.mpr hk
  have hC : 0 < C := hWide.1
  refine ⟨8 * (k.natAbs : ℝ) * C + 12 * (k.natAbs : ℝ) + 1, by positivity,
    max X₂ 16, fun X hX => ?_⟩
  have hXge2 : X₂ ≤ X := (le_max_left X₂ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₂ 16).trans hX
  obtain ⟨hlog1, hlog7⟩ := hX₂ X hXge2
  have hlogpos : (0 : ℝ) < Real.log (X : ℝ) := by linarith
  have hsqrtpos : (0 : ℝ) < Real.sqrt (X : ℝ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < X))
  have hXnn : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
  have hT : (0 : ℝ) < Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 7 :=
    mul_pos hsqrtpos (pow_pos hlogpos 7)
  set S : ℝ := (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 with hSdef
  have hSpos : (0 : ℝ) < S :=
    div_pos (mul_pos (by exact_mod_cast (by omega : 0 < X)) hsqrtpos)
      (pow_pos hlogpos 6)
  have hsplit := sum_chiSqK_le_split226s3 hk hrec hWide hX16 hT
  -- First term ≤ 8|k|C·S, using log^7 ≤ log^A for A ≥ 7 and log ≥ 1.
  have hterm1 : (8 * (k.natAbs : ℝ) * C) *
        ((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
          (Real.log (X : ℝ)) ^ A ≤
      (8 * (k.natAbs : ℝ) * C) * S := by
    have hnn : (0 : ℝ) ≤ 8 * (k.natAbs : ℝ) * C := by positivity
    have hle : ((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
          (Real.log (X : ℝ)) ^ A ≤ S := by
      have hpow : (Real.log (X : ℝ)) ^ 7 ≤ (Real.log (X : ℝ)) ^ A :=
        pow_le_pow_right₀ hlog1 hA
      have hXnn' : (0 : ℝ) ≤ (X : ℝ) * Real.sqrt (X : ℝ) :=
        mul_nonneg hXnn (Real.sqrt_nonneg _)
      rw [hSdef]
      have hlogAne : (Real.log (X : ℝ)) ^ A ≠ 0 := pow_ne_zero _ hlogpos.ne'
      have hlog6ne : (Real.log (X : ℝ)) ^ 6 ≠ 0 := pow_ne_zero _ hlogpos.ne'
      have heq : ((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
            (Real.log (X : ℝ)) ^ A =
          ((X : ℝ) * Real.sqrt (X : ℝ)) / (Real.log (X : ℝ)) ^ 6 *
            ((Real.log (X : ℝ)) ^ 6 * Real.log (X : ℝ) /
              (Real.log (X : ℝ)) ^ A) := by
        field_simp
      rw [heq]
      have hfrac : (Real.log (X : ℝ)) ^ 6 * Real.log (X : ℝ) /
            (Real.log (X : ℝ)) ^ A ≤ 1 := by
        rw [div_le_one (pow_pos hlogpos A)]
        have h6 : (Real.log (X : ℝ)) ^ 6 * Real.log (X : ℝ) =
            (Real.log (X : ℝ)) ^ 7 := by
          ring
        rw [h6]
        exact hpow
      calc ((X : ℝ) * Real.sqrt (X : ℝ)) / (Real.log (X : ℝ)) ^ 6 *
              ((Real.log (X : ℝ)) ^ 6 * Real.log (X : ℝ) /
                (Real.log (X : ℝ)) ^ A)
          ≤ ((X : ℝ) * Real.sqrt (X : ℝ)) / (Real.log (X : ℝ)) ^ 6 * 1 :=
            mul_le_mul_of_nonneg_left hfrac
              (div_nonneg hXnn' (pow_nonneg hlogpos.le 6))
        _ = (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by ring
    calc (8 * (k.natAbs : ℝ) * C) *
          ((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
            (Real.log (X : ℝ)) ^ A
        = (8 * (k.natAbs : ℝ) * C) *
            (((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
              (Real.log (X : ℝ)) ^ A) := by ring
      _ ≤ (8 * (k.natAbs : ℝ) * C) * S :=
          mul_le_mul_of_nonneg_left hle hnn
  -- Second term = 12|k|·S.
  have hterm2 : (12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) /
        (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 7) =
      (12 * (k.natAbs : ℝ)) * S := by
    rw [hSdef]
    exact tailTerm_wide226s3 (k.natAbs : ℝ) hX16
  -- Remainder 4√X·log X ≤ S eventually: 4·(log X)^7 ≤ X.
  have hterm3 : 4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) ≤ S := by
    have hsqrt_le_X : Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
      calc Real.sqrt (X : ℝ) = Real.sqrt (X : ℝ) * 1 := by ring
        _ ≤ Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ X)))
              (Real.sqrt_nonneg _)
        _ = (X : ℝ) := Real.mul_self_sqrt hXnn
    have h4log7 : 4 * (Real.log (X : ℝ)) ^ 7 ≤ (X : ℝ) := by
      linarith [hlog7, hsqrt_le_X]
    rw [hSdef, le_div_iff₀ (pow_pos hlogpos 6)]
    have hmul := mul_le_mul_of_nonneg_right h4log7 (Real.sqrt_nonneg (X : ℝ))
    have h6 : (Real.log (X : ℝ)) ^ 7 =
        Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 6 := by
      ring
    calc (4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) *
          (Real.log (X : ℝ)) ^ 6
        = (4 * (Real.log (X : ℝ)) ^ 7) * Real.sqrt (X : ℝ) := by
          rw [h6]; ring
      _ ≤ (X : ℝ) * Real.sqrt (X : ℝ) :=
          mul_le_mul_of_nonneg_right h4log7 (Real.sqrt_nonneg _)
  calc (∑ ℓ ∈ levelRange169 X,
          chiSq221 powResidueVal169 X ℓ k (Ek' ℓ k))
      ≤ (8 * (k.natAbs : ℝ) * C) *
            ((X : ℝ) * Real.sqrt (X : ℝ) * Real.log (X : ℝ)) /
              (Real.log (X : ℝ)) ^ A +
          (12 * (k.natAbs : ℝ)) * (X : ℝ) ^ 2 * Real.log (X : ℝ) /
            (Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 7) +
          4 * Real.sqrt (X : ℝ) * Real.log (X : ℝ) := hsplit
    _ ≤ (8 * (k.natAbs : ℝ) * C) * S + (12 * (k.natAbs : ℝ)) * S + S := by
        rw [← hterm2]
        exact add_le_add (add_le_add hterm1 le_rfl) hterm3
    _ = (8 * (k.natAbs : ℝ) * C + 12 * (k.natAbs : ℝ) + 1) *
          (X : ℝ) * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 6 := by
        rw [hSdef]; ring

/-- **Signed remainder via the wide shortcut (Phase 226):** the wide
`a = k` input (`KChiSqOnly225_of_wide226s3`) together with the repaired
`a = 4` input `FourPartHyp225 k` gives `KummerSignedRemainder220 k` by
`master_of_named225`.  The shortcut has no `a = 4` content. -/
theorem KummerSignedRemainder220_of_wide226s3 {k : ℤ} (hk : k ≠ 0)
    {χ : ℕ → ℕ → ℕ → ℂ} {A : ℕ} (hA : 7 ≤ A) {C : ℝ}
    (hrec : Recip226s3 k χ) (hWide : WideBV226s3 k χ A C)
    (h4 : FourPartHyp225 k) : KummerSignedRemainder220 k :=
  master_of_named225 hk (KChiSqOnly225_of_wide226s3 hk hA hrec hWide) h4

end ProofGen.Erdos479
