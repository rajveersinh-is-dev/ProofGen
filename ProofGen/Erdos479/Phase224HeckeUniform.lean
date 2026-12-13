module

public import ProofGen.Erdos479.Phase223Reciprocity
public import ProofGen.Erdos479.Phase223Orthogonality
public import ProofGen.Erdos479.Phase222BDH
public import ProofGen.Erdos479.Phase221DedekindRate
public import ProofGen.Erdos479.Phase90IdealCounting
public import ProofGen.Erdos479.Phase79Continuation
public import Mathlib.NumberTheory.NumberField.HeckeLFunction
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-!
# Erdős Problem 479: Phase 224 — uniform Hecke sums over `ℚ(ζ_ℓ)` after reciprocity

Phase 223 (`Phase223Reciprocity.lean`, `kummerSum_eq_hecke223:237`,
`KummerReciprocityHyp223RC:222`) rewrites, *under its named reciprocity
hypothesis*, the canonical Kummer sum `S_j` as a sum over AP primes `p`
carrying one chosen prime ideal `𝔭_p` above `p` in `K_ℓ = ℚ(ζ_ℓ)` of
`((a/p)·χ(𝔭_p)^((ℓ+1)/2))^j`, for one Hecke character `χ` of `K_ℓ`.
This phase attacks the next layer: what bound on those Hecke sums would
be needed, uniformly in `ℓ`, and what is actually provable per fixed `ℓ`.

## (C) Audit: the Hecke prime ideal theorem is not in Mathlib or the tree

Mathlib inventory (vendored file `Mathlib/NumberTheory/NumberField/HeckeLFunction.lean`,
134 lines, searched this phase):

| Item | Location | Status |
|---|---|---|
| `HeckeCharacter R K` (idele-class continuous homs to `ℂ`) | `:39` | definition only |
| `restrict`, `IsUnramifiedAt` | `:47`, `:52` | definitions + local lemmas (`:57-90`) |
| `localValue v = χ_v(ϖ_v)` | `:97` | definition; independence `IsUnramifiedAt.localValue_eq:102` |
| `localPolynomial`, `localPowerSeries`, `localEulerFactor` | `:111`, `:115`, `:119` | definitions |
| `LFunction χ` (Euler product) | `:125-126` | definition (`ArithmeticFunction.eulerProduct`) |
| `LSeries χ.LFunction` | `:129-130` | definition |

There is **no** Euler-product evaluation theorem for `χ.LFunction`, no
analytic continuation, no nonvanishing on `Re s = 1`, no functional
equation, no convexity bound, and no prime-ideal theorem for
`∑_{N𝔭≤X} χ(𝔭)` or `∑_{N𝔭≤X} (log N𝔭)χ(𝔭)` in Mathlib. In the ProofGen
tree `HeckeCharacter` occurs only as the *type* in Phase 223 above; there
is no `HeckePIT` analogue of Phase 79's `primeIdealTheoremHyp_of_idealCountingHyp`
for `χ.LFunction` (that route is for `ζ_K` only, via `idealCount`).
Accordingly the fixed-`ℓ` Hecke PIT is named below as
`HeckePrimeIdealTheoremHyp224` and is **open**; nothing here proves it.
Note also that Mathlib's `HeckeCharacter` imposes no unitarity:
`|χ.localValue v| ≤ 1` is *not* automatic for a general element of the
type (a continuous hom to `ℂ` may have `|χ| ≠ 1`). For the reciprocity
character the values at the chosen places are roots of unity
(`Phase223Reciprocity` identity), but the trivial bounds in §2 therefore
carry the pointwise unitarity hypothesis explicitly.

## (B) Fixed `ℓ`: what is proved (Tier A)

For prime `ℓ`, `K_ℓ = CyclotomicField ℓ ℚ`:

* `[K_ℓ:ℚ] = ℓ−1` (`finrank_cyclotomic_prime224`, via
  `IsCyclotomicExtension.Rat.finrank` +
  `Nat.totient_prime`), so the counting exponent of Phase 90 is
  `θ = 1 − 1/(ℓ−1) → 1` as `ℓ → ∞`: the strip shrinks with `ℓ`.
* `K_ℓ` is Galois over `ℚ` (`isGalois_cyclotomic224`), hence Phase 45
  isolation applies to it directly — not because it is a KMN field
  (`M4 ℓ k` has degree `≥ ℓ(ℓ−1)`, `Phase95SubfieldBridge`), but because
  it is cyclotomic/Galois.
* Ideal counting `IdealCountingHyp K_ℓ (1−1/(ℓ−1))` (Phase 90,
  `idealCountingHyp_proved`), hence PIT `ψ_{K_ℓ}(x) ~ x`
  (`primeIdealTheoremHyp_cyclotomic224`, via Phases 79+90 as packaged in
  `primeIdealTheoremHyp_all220`), `ψ_{K_ℓ}(x) − x = o(x)`, and the split
  densities `θ_split(x)/x → 1/(ℓ−1)` and
  `#split(x)/π(x) → 1/(ℓ−1)` (`thetaSplitK_cyclotomic_tendsto224`,
  `splitDensity_cyclotomic_tendsto224`, Phase 45
  `tendsto_split_density:836`). These are the trivial-character
  (Dedekind-zeta) statements for the *fixed* field `K_ℓ`.
* Summatory ideal count `A_{K_ℓ}(x) = O_{K_ℓ}(x)` with a per-`ℓ`
  constant (`idealSummatory_cyclotomic_le224`) — the "sum over all
  ideals `≤ X` is `O(X)`" trivial bound. The constant is existential in
  `ℓ`: Phase 223 UniformDedekind gives `κ_K ≤ h_K R_K (2π)^{d_K}` and
  `C_K ≤ 2^{d_K}∑ tubeConst` with **no** bound on `h_K`, `R_K`, or the
  tube constants in terms of `d_K, |discr K|`, so no `ℓ`-uniform
  constant is available in the tree.
* Prime-ideal Hecke sums `heckePrimeSum224`, `heckePsiSum224` (defined
  in §2 over `primeIdealsLe K_ℓ X` via `localValue`): under pointwise
  `‖χ(𝔭)‖ ≤ 1` on the range, `‖∑χ(𝔭)‖ ≤ #{𝔭≤X} ≤ ψ_{K_ℓ}(X)/log 2`,
  eventually `≤ (2/log 2)X` per fixed `ℓ`
  (`norm_heckePrimeSum224_le`, `eventually_norm_heckePrimeSum224_le`),
  and `‖∑ (log N𝔭)χ(𝔭)‖ ≤ ψ_{K_ℓ}(X)` (`norm_heckePsiSum224_le`).
  No cancellation is proved; the `o(X)` improvement is exactly the open
  `HeckePrimeIdealTheoremHyp224`.

## (A) Uniformity requirement and the conditional reduction (Tier A as implication)

The exact range needed downstream is `ℓ ∈ levelRange169 X`:
prime `3 ≤ ℓ ≤ √X·log X` (`mem_levelRange169`,
`Phase169AvgCheb.lean:690`). On this range `d_{K_ℓ} = ℓ−1 ≤ √X log X`,
the reciprocity conductor divides `(a)·λ^(2ℓ−3)` (Phase 223 header), and
Phase 90's `κ_ℓ, C_ℓ` have no polynomial-in-`ℓ` bound. The uniform input
is therefore stated with **one** pair `(C, X₀)` independent of
`ℓ, χ, vchoice, j, X`:

`UniformHeckeHyp224 k` (§4): for every prime level `ℓ ∈ levelRange169 X`,
every Hecke character `χ` of `ℚ(ζ_ℓ)` and every choice `vchoice` of a
place above each AP prime satisfying the reciprocity identity
(`IsRecipChoice224`, §3), and every nonprincipal exponent
(`j ≠ 0` and `j ≠ ℓ`; `j = ℓ` is excluded for both families because at
`a = 4` it is the principal stratum `S_ℓ = N`, and for general `a` it is
the quadratic-character stratum, controlled separately by Phase 220's
Dirichlet package, cf. Phase223Orthogonality correction 2),
`‖attachedHeckeSum224 χ vchoice j‖ ≤ C·X/(log X)²`
for both families `a = 4` on `E4' ℓ k` and `a = k` on `Ek' ℓ k`.

Proved conditional (Tier A as an implication, hypotheses open):
`UniformHeckeHyp224 k` + reciprocity for both families ⟹ the
nonprincipal `χ²` statistics of the **canonical** (`C220`) Kummer sums,
summed over `ℓ ∈ levelRange169 X`, are each
`≤ 2C²·X²√X/(log X)³` (`sum_chiSqNP_le_of_uniform224`), via the attached
identity (§3), Parseval (`parseval_signed221`, generic in the value
family), and `#levelRange169 X ≤ 2√X log X`
(`card_levelRange169_le`).

**Scale audit (honest).** This conclusion is weaker than
`DyadicChiSqHyp221` (`X√X/(log X)^6` for the `powResidueVal169` sums,
Phase221DyadicCS:692) by a factor `X·(log X)³`: a per-exponent bound
`C·X/(log X)²` (the shape a uniform Hecke PIT would give) averages over
`j` to `C²X²/(log X)^4` per level, and there are `≍√X log X` levels.
Reaching the `X^{3/2}/(log X)^6` scale would require the averaged
per-level bound `≍ X/(log X)^7`, i.e. `‖S_j‖² ≪ X/(log X)^7` on average —
a GRH-strength second-moment input, not a consequence of a Hecke PIT in
`o(X)` form. Two further mismatches are recorded, not hidden:
(i) the sums here are the canonical `C220` sums (what reciprocity
identifies), whereas `DyadicChiSqHyp221` concerns `powResidueVal169`;
the NP statistics below are `≤` the full `C220` `χ²` (`chiSqNPFour_le224`,
`chiSqNPMk_le224`), with the `j = ℓ` stratum dropped;
(ii) `SummedFixedModulusBVHyp223` (Phase 223Orthogonality) is a summed
input over `ℚ`, neither implied by nor implying `UniformHeckeHyp224`.

Tier summary: **A** = all fixed-`ℓ` statements of §2, the attached
identity and existence of choices (§3), per-level and summed NP bounds
*from* `UniformHeckeHyp224` (§§4–5); **B** = `UniformHeckeHyp224`,
`KummerReciprocityHyp223RC` (Phase 223), `HeckePrimeIdealTheoremHyp224`
(named, open); **C** = Mathlib inventory above. No infinitude is claimed.
Erdős 479 remains open.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology
open Filter

/-! ## 1. The cyclotomic field `ℚ(ζ_ℓ)`: degree, Galois, counting, PIT -/

set_option linter.style.haveILetI false in
/-- **Degree of `ℚ(ζ_ℓ)` for prime `ℓ` (Phase 224, proved):**
`[CyclotomicField ℓ ℚ : ℚ] = ℓ − 1`, via
`IsCyclotomicExtension.Rat.finrank` (`Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean:46`)
and `Nat.totient_prime`. -/
theorem finrank_cyclotomic_prime224 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Module.finrank ℚ (CyclotomicField ℓ ℚ) = ℓ - 1 := by
  haveI : NeZero ℓ := ⟨hℓ.pos.ne'⟩
  haveI : NeZero (ℓ : ℚ) := ⟨Nat.cast_ne_zero.mpr hℓ.pos.ne'⟩
  haveI : IsCyclotomicExtension {ℓ} ℚ (CyclotomicField ℓ ℚ) :=
    CyclotomicField.isCyclotomicExtension ℓ ℚ
  rw [IsCyclotomicExtension.Rat.finrank ℓ (CyclotomicField ℓ ℚ),
    Nat.totient_prime hℓ]

set_option linter.style.haveILetI false in
/-- **`ℚ(ζ_ℓ)` is Galois over `ℚ` (Phase 224, proved):** from
`IsCyclotomicExtension.isGalois` (`Mathlib/NumberTheory/Cyclotomic/Basic.lean:563`).
This is what Phase 45 isolation consumes; `K_ℓ` is not an `M4`/`Mk`
field (those have degree `≥ ℓ(ℓ−1)`). -/
theorem isGalois_cyclotomic224 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    IsGalois ℚ (CyclotomicField ℓ ℚ) := by
  haveI : NeZero ℓ := ⟨hℓ.pos.ne'⟩
  haveI : NeZero (ℓ : ℚ) := ⟨Nat.cast_ne_zero.mpr hℓ.pos.ne'⟩
  haveI : IsCyclotomicExtension {ℓ} ℚ (CyclotomicField ℓ ℚ) :=
    CyclotomicField.isCyclotomicExtension ℓ ℚ
  exact IsCyclotomicExtension.isGalois {ℓ} ℚ (CyclotomicField ℓ ℚ)

/-- **Ideal counting for `ℚ(ζ_ℓ)` (Phase 224, proved):** Phase 90's
`idealCountingHyp_proved` at the exact exponent `θ = 1 − ((ℓ−1:ℕ):ℝ)⁻¹`.
The exponent tends to `1` as `ℓ → ∞`. -/
theorem idealCountingHyp_cyclotomic224 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    IdealCountingHyp (CyclotomicField ℓ ℚ)
      (1 - (((ℓ - 1 : ℕ) : ℝ))⁻¹) := by
  have h := idealCountingHyp_proved (CyclotomicField ℓ ℚ)
  rwa [finrank_cyclotomic_prime224 hℓ] at h

/-- **PIT for `ℚ(ζ_ℓ)` (Phase 224, proved, fixed `ℓ`):** `ψ_{K_ℓ}(x) ~ x`,
from Phase 90 counting + Phase 79 continuation packaged as
`primeIdealTheoremHyp_all220`. No rate and no uniformity in `ℓ`. -/
theorem primeIdealTheoremHyp_cyclotomic224 {ℓ : ℕ} (_hℓ : ℓ.Prime) :
    PrimeIdealTheoremHyp (CyclotomicField ℓ ℚ) :=
  primeIdealTheoremHyp_all220 (CyclotomicField ℓ ℚ)

/-- **Qualitative ψ-rate for `ℚ(ζ_ℓ)` (Phase 224, proved, fixed `ℓ`):**
`ψ_{K_ℓ}(x) − x = o(x)` (`psiK_sub_isLittleO221`). -/
theorem psiK_cyclotomic_sub_isLittleO224 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Asymptotics.IsLittleO atTop
      (fun x : ℕ => psiK (CyclotomicField ℓ ℚ) x - (x : ℝ)) (fun x : ℕ => (x : ℝ)) :=
  psiK_sub_isLittleO221 (CyclotomicField ℓ ℚ)
    (primeIdealTheoremHyp_cyclotomic224 hℓ)

set_option linter.style.haveILetI false in
/-- **Split density of `ℚ(ζ_ℓ)`, weighted form (Phase 224, proved, fixed
`ℓ`):** `θ_split(x)/x → 1/(ℓ−1)`, by Phase 45 isolation
(`thetaSplit_div_tendsto_of_PIT`) at `[K_ℓ:ℚ] = ℓ−1`. -/
theorem thetaSplitK_cyclotomic_tendsto224 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Tendsto (fun x : ℕ => thetaSplitK (CyclotomicField ℓ ℚ) x / (x : ℝ)) atTop
      (𝓝 (1 / ((ℓ : ℝ) - 1))) := by
  haveI : IsGalois ℚ (CyclotomicField ℓ ℚ) := isGalois_cyclotomic224 hℓ
  have h := thetaSplit_div_tendsto_of_PIT (CyclotomicField ℓ ℚ)
    (primeIdealTheoremHyp_cyclotomic224 hℓ)
  rw [finrank_cyclotomic_prime224 hℓ] at h
  have hcast : (((ℓ - 1 : ℕ) : ℝ)) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub hℓ.one_le, Nat.cast_one]
  rwa [hcast] at h

set_option linter.style.haveILetI false in
/-- **Split density of `ℚ(ζ_ℓ)`, counting form (Phase 224, proved, fixed
`ℓ`):** `#split(x)/π(x) → 1/(ℓ−1)` (`tendsto_split_density`, Phase 45). -/
theorem splitDensity_cyclotomic_tendsto224 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Tendsto (fun X : ℕ => ((splitPrimesLe (CyclotomicField ℓ ℚ) X).card : ℝ) /
      (Nat.primeCounting X : ℝ)) atTop (𝓝 (1 / ((ℓ : ℝ) - 1))) := by
  haveI : IsGalois ℚ (CyclotomicField ℓ ℚ) := isGalois_cyclotomic224 hℓ
  have h := tendsto_split_density (CyclotomicField ℓ ℚ)
    (primeIdealTheoremHyp_cyclotomic224 hℓ)
  rw [finrank_cyclotomic_prime224 hℓ] at h
  have hcast : (((ℓ - 1 : ℕ) : ℝ)) = (ℓ : ℝ) - 1 := by
    rw [Nat.cast_sub hℓ.one_le, Nat.cast_one]
  rwa [hcast] at h

/-- **Summatory ideal count over `ℚ(ζ_ℓ)` is `O_{K_ℓ}(X)` (Phase 224,
proved, fixed `ℓ`):** from `idealCountingHyp_cyclotomic224`, since
`θ = 1 − 1/(ℓ−1) ≤ 1` gives `x^θ ≤ x` for `x ≥ 1`. The constant depends
on `ℓ` (Phase 223 UniformDedekind: no polynomial bound on `κ_ℓ, C_ℓ`). -/
theorem idealSummatory_cyclotomic_le224 {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      idealSummatory (CyclotomicField ℓ ℚ) x ≤ C * x := by
  obtain ⟨κ, hκ, C₀, hC₀, hbound⟩ := idealCountingHyp_cyclotomic224 hℓ
  refine ⟨κ + C₀, by linarith, fun x hx => ?_⟩
  have hθle : (1 - (((ℓ - 1 : ℕ) : ℝ))⁻¹) ≤ 1 := by
    have : (0 : ℝ) ≤ (((ℓ - 1 : ℕ) : ℝ))⁻¹ := by positivity
    linarith
  have hxθ : x ^ (1 - (((ℓ - 1 : ℕ) : ℝ))⁻¹) ≤ x := by
    calc x ^ (1 - (((ℓ - 1 : ℕ) : ℝ))⁻¹) ≤ x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx hθle
      _ = x := Real.rpow_one x
  have h := hbound x hx
  have hle := le_trans (le_abs_self _) h
  have hCθ : C₀ * x ^ (1 - (((ℓ - 1 : ℕ) : ℝ))⁻¹) ≤ C₀ * x :=
    mul_le_mul_of_nonneg_left hxθ hC₀
  linarith

/-! ## 2. Hecke prime sums over `ℚ(ζ_ℓ)`: definitions and trivial bounds -/

/-- The height-one place determined by a prime ideal in the finset
`primeIdealsLe K_ℓ X` (Phase 224): the attach element's membership proof
supplies primality and nonzeroness. -/
noncomputable def heckePlace224 {ℓ X : ℕ}
    (x : {𝔭 : Ideal (𝓞 (CyclotomicField ℓ ℚ)) //
      𝔭 ∈ primeIdealsLe (CyclotomicField ℓ ℚ) X}) :
    IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ)) :=
  ⟨x.1, ((mem_primeIdealsLe (CyclotomicField ℓ ℚ)).mp x.2).1,
    ((mem_primeIdealsLe (CyclotomicField ℓ ℚ)).mp x.2).2.1⟩

/-- **Prime-ideal Hecke sum (Phase 224):** `∑_{N𝔭 ≤ X} χ(𝔭)` over the
prime ideals of `K_ℓ = ℚ(ζ_ℓ)`, with `χ(𝔭) := χ.localValue` at the place
of `𝔭` (Mathlib's only evaluation API, `HeckeLFunction.lean:97`). -/
noncomputable def heckePrimeSum224 {ℓ : ℕ}
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
      (CyclotomicField ℓ ℚ)) (X : ℕ) : ℂ :=
  ∑ x ∈ (primeIdealsLe (CyclotomicField ℓ ℚ) X).attach,
    χ.localValue (heckePlace224 x)

/-- **Log-weighted prime-ideal Hecke sum (Phase 224):**
`∑_{N𝔭 ≤ X} (log N𝔭)·χ(𝔭)`, the Hecke analogue of `ψ_{K_ℓ}`. -/
noncomputable def heckePsiSum224 {ℓ : ℕ}
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
      (CyclotomicField ℓ ℚ)) (X : ℕ) : ℂ :=
  ∑ x ∈ (primeIdealsLe (CyclotomicField ℓ ℚ) X).attach,
    ((Real.log (Ideal.absNorm x.1 : ℝ) : ℝ) : ℂ) *
      χ.localValue (heckePlace224 x)

/-- **Trivial bound for the prime-ideal Hecke sum (Phase 224, proved):**
under pointwise unitarity `‖χ(𝔭)‖ ≤ 1` on the range (not automatic for
a general Mathlib `HeckeCharacter`, see header),
`‖∑χ(𝔭)‖ ≤ #{𝔭 ≤ X}`. No cancellation. -/
theorem norm_heckePrimeSum224_le {ℓ : ℕ}
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
      (CyclotomicField ℓ ℚ)) {X : ℕ}
    (hunit : ∀ x ∈ (primeIdealsLe (CyclotomicField ℓ ℚ) X).attach,
      ‖χ.localValue (heckePlace224 x)‖ ≤ 1) :
    ‖heckePrimeSum224 χ X‖ ≤
      ((primeIdealsLe (CyclotomicField ℓ ℚ) X).card : ℝ) := by
  unfold heckePrimeSum224
  refine le_trans (norm_sum_le _ _) ?_
  calc (∑ x ∈ (primeIdealsLe (CyclotomicField ℓ ℚ) X).attach,
        ‖χ.localValue (heckePlace224 x)‖)
      ≤ ∑ _x ∈ (primeIdealsLe (CyclotomicField ℓ ℚ) X).attach, (1 : ℝ) :=
        Finset.sum_le_sum hunit
    _ = ((primeIdealsLe (CyclotomicField ℓ ℚ) X).card : ℝ) := by simp

/-- **Eventual `O_{K_ℓ}(X)` trivial bound (Phase 224, proved, fixed `ℓ`):**
`‖∑χ(𝔭)‖ ≤ (2/log 2)·X` eventually, from `#{𝔭≤X}·log 2 ≤ ψ_{K_ℓ}(X)`
(`card_primeIdealsLe_le`) and `ψ_{K_ℓ}(X) ≤ 2X` eventually (PIT). The
threshold depends on `ℓ`; no uniformity is claimed. -/
theorem eventually_norm_heckePrimeSum224_le {ℓ : ℕ} (hℓ : ℓ.Prime)
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
      (CyclotomicField ℓ ℚ))
    (hunit : ∀ (X : ℕ) (x : {𝔭 : Ideal (𝓞 (CyclotomicField ℓ ℚ)) //
        𝔭 ∈ primeIdealsLe (CyclotomicField ℓ ℚ) X}),
      ‖χ.localValue (heckePlace224 x)‖ ≤ 1) :
    ∀ᶠ X : ℕ in atTop,
      ‖heckePrimeSum224 χ X‖ ≤ (2 / Real.log 2) * (X : ℝ) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpsi_ev :=
    psiK_le_two_mul_of_PIT (CyclotomicField ℓ ℚ)
      (primeIdealTheoremHyp_cyclotomic224 hℓ)
  filter_upwards [hpsi_ev] with X hpsiX
  have hcard : ((primeIdealsLe (CyclotomicField ℓ ℚ) X).card : ℝ) ≤
      (2 * (X : ℝ)) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    exact le_trans (card_primeIdealsLe_le (CyclotomicField ℓ ℚ) X) hpsiX
  have hunitX : ∀ x ∈ (primeIdealsLe (CyclotomicField ℓ ℚ) X).attach,
      ‖χ.localValue (heckePlace224 x)‖ ≤ 1 :=
    fun x _ => hunit X x
  refine le_trans (norm_heckePrimeSum224_le χ hunitX) ?_
  refine le_trans hcard (le_of_eq ?_)
  ring

/-- **Trivial bound for the log-weighted Hecke sum (Phase 224, proved):**
under pointwise unitarity, `‖∑ (log N𝔭)χ(𝔭)‖ ≤ ψ_{K_ℓ}(X)`, via
`ψ¹_{K_ℓ} ≤ ψ_{K_ℓ}` (`psiK1_le_psiK`). Combined with PIT this is
`O_{K_ℓ}(X)` per fixed `ℓ`, with no cancellation. -/
theorem norm_heckePsiSum224_le {ℓ : ℕ}
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
      (CyclotomicField ℓ ℚ)) {X : ℕ}
    (hunit : ∀ x ∈ (primeIdealsLe (CyclotomicField ℓ ℚ) X).attach,
      ‖χ.localValue (heckePlace224 x)‖ ≤ 1) :
    ‖heckePsiSum224 χ X‖ ≤ psiK (CyclotomicField ℓ ℚ) X := by
  have hterm : ∀ x ∈ (primeIdealsLe (CyclotomicField ℓ ℚ) X).attach,
      ‖((Real.log (Ideal.absNorm x.1 : ℝ) : ℝ) : ℂ) *
          χ.localValue (heckePlace224 x)‖ ≤
        Real.log (Ideal.absNorm x.1 : ℝ) := by
    intro x hx
    obtain ⟨hprime, hne, -⟩ :=
      (mem_primeIdealsLe (CyclotomicField ℓ ℚ)).mp x.2
    have hN2 : 2 ≤ Ideal.absNorm x.1 :=
      absNorm_prime_ge_two (CyclotomicField ℓ ℚ) hprime hne
    have hlognn : (0 : ℝ) ≤ Real.log (Ideal.absNorm x.1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (le_trans (by norm_num : (1 : ℕ) ≤ 2) hN2))
    have hnorm : ‖((Real.log (Ideal.absNorm x.1 : ℝ) : ℝ) : ℂ) *
        χ.localValue (heckePlace224 x)‖ =
        Real.log (Ideal.absNorm x.1 : ℝ) *
          ‖χ.localValue (heckePlace224 x)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlognn]
    rw [hnorm]
    calc Real.log (Ideal.absNorm x.1 : ℝ) *
          ‖χ.localValue (heckePlace224 x)‖
        ≤ Real.log (Ideal.absNorm x.1 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (hunit x hx) hlognn
      _ = Real.log (Ideal.absNorm x.1 : ℝ) := mul_one _
  unfold heckePsiSum224
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum hterm) ?_
  have hattach : (∑ x ∈ (primeIdealsLe (CyclotomicField ℓ ℚ) X).attach,
        Real.log (Ideal.absNorm x.1 : ℝ)) =
      psiK1 (CyclotomicField ℓ ℚ) X := by
    unfold psiK1
    exact Finset.sum_attach _
      (fun 𝔭 => Real.log (Ideal.absNorm 𝔭 : ℝ))
  rw [hattach]
  exact psiK1_le_psiK (CyclotomicField ℓ ℚ) X

/-- **Fixed-`ℓ` Hecke prime ideal theorem input (Phase 224; OPEN, named):**
for a Hecke character `χ` of `K_ℓ`, the log-weighted prime sum is
`o(X)`. This is the PIT for `χ.LFunction`; Mathlib has only the
definitions (`HeckeLFunction.lean:39,97,125,129`), no continuation or
nonvanishing, and the tree has no analogue of Phase 79 for `χ`. Stated
for every `χ` (the intended use is nontrivial `χ`; for the trivial
character the sum is `ψ¹_{K_ℓ} ~ X`, so the hypothesis as stated is
only satisfiable for the intended nontrivial characters — the
nontriviality packaging is part of the open input). -/
def HeckePrimeIdealTheoremHyp224 {ℓ : ℕ}
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
      (CyclotomicField ℓ ℚ)) : Prop :=
  Tendsto (fun X : ℕ => heckePsiSum224 χ X / (X : ℂ)) atTop (𝓝 0)

/-- **PIT does not imply a uniform rate (Phase 224):** restatement of
`pit_not_imply_psiRate221`: the bare qualitative content per fixed field
cannot yield `|ψ−X| ≤ C·X/(log X)²` at any level, growing or fixed. A
quantitative input with constants independent of `ℓ` (as in
`UniformHeckeHyp224` below) is genuinely required. -/
theorem pit_not_imply_heckeRate224 :
    ¬ ∀ a : ℕ → ℝ, Tendsto (fun n => a n / (n : ℝ)) atTop (𝓝 1) →
      ∃ C X₀ : ℕ, ∀ n ≥ X₀,
        |a n - (n : ℝ)| ≤ (C : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
  pit_not_imply_psiRate221

/-! ## 3. Reciprocity choices and the attached Hecke sum -/

/-- **Reciprocity choice datum (Phase 224):** a choice, for each AP prime
`p`, of a place `vchoice p` above `p` in `ℚ(ζ_ℓ)` satisfying the four
clauses exported from Phase 223's `KummerReciprocity223`: norm `p`,
lying over `(p)`, unramified for `χ`, and the reciprocity identity
`(powResidueValC220 p ℓ a)² = χ.localValue v`. -/
def IsRecipChoice224 {ℓ X : ℕ} {E : Finset ℕ} (a : ℤ)
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
      (CyclotomicField ℓ ℚ))
    (vchoice : ∀ p : ℕ, p ∈ apFinset169 X ℓ E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ))) : Prop :=
  ∀ p (hp : p ∈ apFinset169 X ℓ E),
    Ideal.absNorm (vchoice p hp).asIdeal = p ∧
      (vchoice p hp).asIdeal ∣
        Ideal.span {(p : 𝓞 (CyclotomicField ℓ ℚ))} ∧
      χ.IsUnramifiedAt (vchoice p hp) ∧
      (powResidueValC220 p ℓ a) ^ 2 = χ.localValue (vchoice p hp)

/-- **Attached Hecke sum (Phase 224):** the right-hand side of Phase 223's
`kummerSum_eq_hecke223`, as a standalone definition:
`∑_{attach} (supplementary223 p a · χ(vchoice p)^((ℓ+1)/2))^j`. -/
noncomputable def attachedHeckeSum224 {ℓ X : ℕ} {E : Finset ℕ} (a : ℤ)
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
      (CyclotomicField ℓ ℚ))
    (vchoice : ∀ p : ℕ, p ∈ apFinset169 X ℓ E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ)))
    (j : ℕ) : ℂ :=
  ∑ x ∈ (apFinset169 X ℓ E).attach,
    (supplementary223 x.1 a *
      (χ.localValue (vchoice x.1 x.2)) ^ ((ℓ + 1) / 2)) ^ j

/-- **Attached sum = Kummer sum (Phase 224, proved):** for a reciprocity
choice, the attached Hecke sum equals the canonical Kummer sum,
termwise by the CRT decomposition
(`powResidueValC220_eq_supplementary_mul223`) and the choice identity. -/
theorem kummerCharSumC220_eq_attached224 {ℓ X : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    {a : ℤ} {E : Finset ℕ}
    (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0)
    (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
      (CyclotomicField ℓ ℚ))
    (vchoice : ∀ p : ℕ, p ∈ apFinset169 X ℓ E →
      IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ)))
    (hchoice : IsRecipChoice224 a χ vchoice) (j : ℕ) :
    kummerCharSumC220 X ℓ a E j = attachedHeckeSum224 a χ vchoice j := by
  have hodd : Odd ℓ := hℓp.odd_of_ne_two (by omega)
  unfold kummerCharSumC220 attachedHeckeSum224
  rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro x _
  obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp x.2
  rw [powResidueValC220_eq_supplementary_mul223 hℓp.pos hpprime hdvd
    (haE x.1 x.2) hodd, (hchoice x.1 x.2).2.2.2]

/-- **Existence of a reciprocity choice from Phase 223's hypothesis
(Phase 224, proved conditional on `KummerReciprocityHyp223RC`):** there
are `χ, vchoice` with `IsRecipChoice224 χ vchoice` and the attached-sum
identity for every `j`. Proof: the `choose` pattern of
`kummerSum_eq_hecke223`. -/
theorem exists_choice_attached224 {ℓ : ℕ} (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    {a : ℤ} (hrec : KummerReciprocityHyp223RC ℓ a) {X : ℕ} {E : Finset ℕ}
    (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) :
    ∃ χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
        (CyclotomicField ℓ ℚ),
      ∃ vchoice : ∀ p : ℕ, p ∈ apFinset169 X ℓ E →
          IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ)),
        IsRecipChoice224 a χ vchoice ∧
          ∀ j : ℕ, kummerCharSumC220 X ℓ a E j =
            attachedHeckeSum224 a χ vchoice j := by
  obtain ⟨χ, -, hχ⟩ := hrec
  have hex : ∀ p : ℕ, ∀ _hp : p ∈ apFinset169 X ℓ E,
      ∃ v : IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ)),
        Ideal.absNorm v.asIdeal = p ∧
          v.asIdeal ∣ Ideal.span {(p : 𝓞 (CyclotomicField ℓ ℚ))} ∧
          χ.IsUnramifiedAt v ∧
          (powResidueValC220 p ℓ a) ^ 2 = χ.localValue v := by
    intro p hp
    obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
    exact hχ p hpprime hdvd (haE p hp)
  choose vchoice hvchoice using hex
  have hchoice : IsRecipChoice224 a χ vchoice := fun p hp => hvchoice p hp
  exact ⟨χ, vchoice, hchoice, fun j =>
    kummerCharSumC220_eq_attached224 hℓp hℓ3 haE χ vchoice hchoice j⟩

/-- **Root property of the canonical value on `E4'` (Phase 224):**
`(powResidueValC220 p ℓ 4)^(2ℓ) = 1` on the AP finset, from the C220 spec. -/
theorem powC220_pow_two_mul_four224 {ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ} {X p : ℕ}
    (hp : p ∈ apFinset169 X ℓ (E4' ℓ k)) :
    (powResidueValC220 p ℓ (4 : ℤ)) ^ (2 * ℓ) = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  exact (powResidueValC220_spec p ℓ (4 : ℤ) hℓp.pos hpprime hdvd
    (four_intCast_ne_zero_of_not_mem_E4' hℓp k hpprime hpE)).1

/-- **Root property of the canonical value on `Ek'` (Phase 224).** -/
theorem powC220_pow_two_mul_mk224 {ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ} (hk : k ≠ 0)
    {X p : ℕ} (hp : p ∈ apFinset169 X ℓ (Ek' ℓ k)) :
    (powResidueValC220 p ℓ k) ^ (2 * ℓ) = 1 := by
  obtain ⟨-, -, hpprime, hpE, hdvd⟩ := mem_apFinset169.mp hp
  exact (powResidueValC220_spec p ℓ k hℓp.pos hpprime hdvd
    (k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hpprime hpE)).1

/-! ## 4. Nonprincipal `χ²` for the canonical sums and the uniform hypothesis -/

/-- **Nonprincipal `χ²`, `a = 4` family (Phase 224):**
`(2ℓ)⁻¹∑_{j≠0,ℓ} ‖S_j‖²` for the canonical `C220` sums on `E4' ℓ k`.
Both `j = 0` and `j = ℓ` are excluded: both are principal for `a = 4`
(`S_0 = S_ℓ = N`). -/
noncomputable def chiSqNPFour224 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
    ‖kummerCharSumC220 X ℓ (4 : ℤ) (E4' ℓ k) j‖ ^ 2

/-- **Nonprincipal `χ²`, `a = k` family (Phase 224):**
`(2ℓ)⁻¹∑_{j≠0,ℓ} ‖S_j‖²` for the canonical `C220` sums on `Ek' ℓ k`.
The `j = ℓ` quadratic stratum is excluded here as well (Phase 220
Dirichlet package controls it separately); see header. -/
noncomputable def chiSqNPMk224 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
    ‖kummerCharSumC220 X ℓ k (Ek' ℓ k) j‖ ^ 2

theorem chiSqNPFour224_nonneg (X ℓ : ℕ) (k : ℤ) : 0 ≤ chiSqNPFour224 X ℓ k := by
  unfold chiSqNPFour224
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem chiSqNPMk224_nonneg (X ℓ : ℕ) (k : ℤ) : 0 ≤ chiSqNPMk224 X ℓ k := by
  unfold chiSqNPMk224
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- **Full `χ²` for the canonical family in Parseval form (Phase 224,
proved):** `chiSq221 powResidueValC220 = (2ℓ)⁻¹∑_{j≠0}‖S_j‖²`, by
`parseval_signed221` (generic in the value family). -/
theorem chiSq221_C220_eq224 {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ} {E : Finset ℕ}
    (hz : ∀ p ∈ apFinset169 X ℓ E, (powResidueValC220 p ℓ a) ^ (2 * ℓ) = 1) :
    chiSq221 powResidueValC220 X ℓ a E =
      (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSumC220 X ℓ a E j‖ ^ 2 := by
  have hparse : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSumC220 X ℓ a E j‖ ^ 2) =
      (2 * (ℓ : ℝ)) * chiSq221 powResidueValC220 X ℓ a E := by
    unfold chiSq221
    exact parseval_signed221 (z := powResidueValC220) hℓ hz
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓ.ne')
  calc chiSq221 powResidueValC220 X ℓ a E
      = (2 * (ℓ : ℝ))⁻¹ * ((2 * (ℓ : ℝ)) *
          chiSq221 powResidueValC220 X ℓ a E) := by
        rw [← mul_assoc, inv_mul_cancel₀ h2ℓne, one_mul]
    _ = (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSumC220 X ℓ a E j‖ ^ 2 := by
        rw [← hparse]

/-- **NP `χ²` (four family) is at most the full canonical `χ²` (Phase 224,
proved):** drop the nonprincipal restriction; the `j = ℓ` term is
nonnegative. -/
theorem chiSqNPFour_le224 {X ℓ : ℕ} (hℓp : ℓ.Prime) (k : ℤ) :
    chiSqNPFour224 X ℓ k ≤ chiSq221 powResidueValC220 X ℓ (4 : ℤ) (E4' ℓ k) := by
  rw [chiSq221_C220_eq224 hℓp.pos (fun p hp => powC220_pow_two_mul_four224 hℓp hp)]
  unfold chiSqNPFour224
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    (fun j _ _ => sq_nonneg _)

/-- **NP `χ²` (`k` family) is at most the full canonical `χ²` (Phase 224,
proved).** -/
theorem chiSqNPMk_le224 {X ℓ : ℕ} (hℓp : ℓ.Prime) {k : ℤ} (hk : k ≠ 0) :
    chiSqNPMk224 X ℓ k ≤ chiSq221 powResidueValC220 X ℓ k (Ek' ℓ k) := by
  rw [chiSq221_C220_eq224 hℓp.pos (fun p hp => powC220_pow_two_mul_mk224 hℓp hk hp)]
  unfold chiSqNPMk224
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
    (fun j _ _ => sq_nonneg _)

/-- **Uniform Hecke input (Phase 224; OPEN, named, Tier B):** one pair
`(C, X₀)` independent of `ℓ ∈ levelRange169 X` (prime `3 ≤ ℓ ≤ √X log X`),
of the reciprocity character `χ` and choice `vchoice`
(`IsRecipChoice224`), of the exponent `j`, and of `X`, such that every
nonprincipal attached Hecke sum (`j ≠ 0`, `j ≠ ℓ`) for both families
`a = 4` on `E4' ℓ k` and `a = k` on `Ek' ℓ k` is
`≤ C·X/(log X)²`. This is the exact uniformity that fixed-`ℓ` Hecke PIT
(`HeckePrimeIdealTheoremHyp224`, `o(X)` with `ℓ`-dependent threshold)
does not supply: the constants `κ_ℓ, C_ℓ` of Phase 90 and the conductor
of `χ` (dividing `(a)λ^(2ℓ−3)`) both grow with `ℓ` (header, Phase 223
UniformDedekind). -/
def UniformHeckeHyp224 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ ∈ levelRange169 X,
    (∀ (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
        (CyclotomicField ℓ ℚ))
      (vchoice : ∀ p : ℕ, p ∈ apFinset169 X ℓ (E4' ℓ k) →
        IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ))),
      IsRecipChoice224 (4 : ℤ) χ vchoice →
      ∀ j : ℕ, j ≠ 0 → j ≠ ℓ → j < 2 * ℓ →
        ‖attachedHeckeSum224 (4 : ℤ) χ vchoice j‖ ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ∧
    (∀ (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
        (CyclotomicField ℓ ℚ))
      (vchoice : ∀ p : ℕ, p ∈ apFinset169 X ℓ (Ek' ℓ k) →
        IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ))),
      IsRecipChoice224 k χ vchoice →
      ∀ j : ℕ, j ≠ 0 → j ≠ ℓ → j < 2 * ℓ →
        ‖attachedHeckeSum224 k χ vchoice j‖ ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2)

/-! ## 5. Per-level and summed bounds from the uniform hypothesis -/

/-- Shared per-level sum bound (Phase 224): if every term in a finset `S`
of exponents has `‖S_j‖² ≤ R²`, then `(2ℓ)⁻¹∑_{j∈S}‖S_j‖² ≤ R²` provided
`#S ≤ 2ℓ`. -/
theorem inv_two_mul_sum_le_of_forall224 {ℓ : ℕ} (hℓ : 0 < ℓ) {S : Finset ℕ}
    (hcard : S.card ≤ 2 * ℓ) {R : ℝ} {f : ℕ → ℂ}
    (hf : ∀ j ∈ S, ‖f j‖ ^ 2 ≤ R ^ 2) :
    (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ S, ‖f j‖ ^ 2 ≤ R ^ 2 := by
  have h2ℓne : (2 * (ℓ : ℝ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hℓ.ne')
  have hsum : (∑ j ∈ S, ‖f j‖ ^ 2) ≤ (2 * (ℓ : ℝ)) * R ^ 2 := by
    calc (∑ j ∈ S, ‖f j‖ ^ 2) ≤ ∑ _j ∈ S, R ^ 2 := Finset.sum_le_sum hf
      _ = (S.card : ℝ) * R ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (ℓ : ℝ)) * R ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg R)
          have hcast : ((2 * ℓ : ℕ) : ℝ) = 2 * (ℓ : ℝ) := by push_cast; ring
          exact_mod_cast hcard
  calc (2 * (ℓ : ℝ))⁻¹ * ∑ j ∈ S, ‖f j‖ ^ 2
      ≤ (2 * (ℓ : ℝ))⁻¹ * ((2 * (ℓ : ℝ)) * R ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = R ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ h2ℓne, one_mul]

/-- **Per-level NP bound, four family (Phase 224, Tier A as implication):**
at a prime level `ℓ`, the uniform bound for the four family plus Phase
223 reciprocity at `a = 4` give
`chiSqNPFour224 X ℓ k ≤ (C·X/(log X)²)²`. -/
theorem chiSqNPFour_le_of_uniform224 {k : ℤ} {C : ℝ} {X ℓ : ℕ}
    (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    (hrec : KummerReciprocityHyp223RC ℓ (4 : ℤ))
    (hbound : ∀ (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
        (CyclotomicField ℓ ℚ))
      (vchoice : ∀ p : ℕ, p ∈ apFinset169 X ℓ (E4' ℓ k) →
        IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ))),
      IsRecipChoice224 (4 : ℤ) χ vchoice →
      ∀ j : ℕ, j ≠ 0 → j ≠ ℓ → j < 2 * ℓ →
        ‖attachedHeckeSum224 (4 : ℤ) χ vchoice j‖ ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :
    chiSqNPFour224 X ℓ k ≤ (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 := by
  have haE : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), (((4 : ℤ)) : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact four_intCast_ne_zero_of_not_mem_E4' hℓp k hpprime hpE
  obtain ⟨χ, vchoice, hchoice, heq⟩ :=
    exists_choice_attached224 hℓp hℓ3 hrec haE
  unfold chiSqNPFour224
  apply inv_two_mul_sum_le_of_forall224 hℓp.pos
  · calc (((Finset.range (2 * ℓ)).erase 0).erase ℓ).card
        ≤ (Finset.range (2 * ℓ)).card :=
          Finset.card_le_card
            ((Finset.erase_subset ℓ _).trans (Finset.erase_subset 0 _))
      _ = 2 * ℓ := Finset.card_range _
  · intro j hj
    obtain ⟨hjℓ, hj0mem⟩ := Finset.mem_erase.mp hj
    obtain ⟨hj0, hjrange⟩ := Finset.mem_erase.mp hj0mem
    have hjlt : j < 2 * ℓ := Finset.mem_range.mp hjrange
    rw [heq j]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hbound χ vchoice hchoice j hj0 hjℓ hjlt) 2

/-- **Per-level NP bound, `k` family (Phase 224, Tier A as implication):**
the analogue of `chiSqNPFour_le_of_uniform224` at `a = k`. -/
theorem chiSqNPMk_le_of_uniform224 {k : ℤ} (hk : k ≠ 0) {C : ℝ} {X ℓ : ℕ}
    (hℓp : ℓ.Prime) (hℓ3 : 3 ≤ ℓ)
    (hrec : KummerReciprocityHyp223RC ℓ k)
    (hbound : ∀ (χ : NumberField.HeckeCharacter (𝓞 (CyclotomicField ℓ ℚ))
        (CyclotomicField ℓ ℚ))
      (vchoice : ∀ p : ℕ, p ∈ apFinset169 X ℓ (Ek' ℓ k) →
        IsDedekindDomain.HeightOneSpectrum (𝓞 (CyclotomicField ℓ ℚ))),
      IsRecipChoice224 k χ vchoice →
      ∀ j : ℕ, j ≠ 0 → j ≠ ℓ → j < 2 * ℓ →
        ‖attachedHeckeSum224 k χ vchoice j‖ ≤
          C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) :
    chiSqNPMk224 X ℓ k ≤ (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 := by
  have haE : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), (k : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact k_intCast_ne_zero_of_not_mem_Ek' hℓp hk hpprime hpE
  obtain ⟨χ, vchoice, hchoice, heq⟩ :=
    exists_choice_attached224 hℓp hℓ3 hrec haE
  unfold chiSqNPMk224
  apply inv_two_mul_sum_le_of_forall224 hℓp.pos
  · calc (((Finset.range (2 * ℓ)).erase 0).erase ℓ).card
        ≤ (Finset.range (2 * ℓ)).card :=
          Finset.card_le_card
            ((Finset.erase_subset ℓ _).trans (Finset.erase_subset 0 _))
      _ = 2 * ℓ := Finset.card_range _
  · intro j hj
    obtain ⟨hjℓ, hj0mem⟩ := Finset.mem_erase.mp hj
    obtain ⟨hj0, hjrange⟩ := Finset.mem_erase.mp hj0mem
    have hjlt : j < 2 * ℓ := Finset.mem_range.mp hjrange
    rw [heq j]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (hbound χ vchoice hchoice j hj0 hjℓ hjlt) 2

/-- **Summed conditional bound (Phase 224, Tier A as implication; main
deliverable A):** `UniformHeckeHyp224 k` + Phase 223 reciprocity for
both families `a = 4` and `a = k` at every prime level `ℓ ≥ 3` imply
that the nonprincipal canonical `χ²` statistics summed over
`ℓ ∈ levelRange169 X` (prime `3 ≤ ℓ ≤ √X·log X`) are each
`≤ 2C²·X²√X/(log X)³`. Scale audit in the header: this is weaker than
`DyadicChiSqHyp221` by `X·(log X)³`, and concerns the canonical `C220`
values, not `powResidueVal169`. -/
theorem sum_chiSqNP_le_of_uniform224 {k : ℤ} (hk : k ≠ 0)
    (hrec4 : ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      KummerReciprocityHyp223RC ℓ (4 : ℤ))
    (hrekk : ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      KummerReciprocityHyp223RC ℓ k)
    (huni : UniformHeckeHyp224 k) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ levelRange169 X, chiSqNPFour224 X ℓ k) ≤
        C' * (X : ℝ) ^ 2 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 ∧
      (∑ ℓ ∈ levelRange169 X, chiSqNPMk224 X ℓ k) ≤
        C' * (X : ℝ) ^ 2 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
  obtain ⟨C, _hC, X₀, hbound⟩ := huni
  refine ⟨2 * C ^ 2, by positivity, max X₀ 16, fun X hX => ?_⟩
  have hX0 : X₀ ≤ X := (le_max_left X₀ 16).trans hX
  have hX16 : 16 ≤ X := (le_max_right X₀ 16).trans hX
  have hlog1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 (by omega)
  have hlogne : Real.log (X : ℝ) ≠ 0 := ne_of_gt (zero_lt_one.trans_le hlog1)
  have hcard := card_levelRange169_le X hX16
  have hRnn : (0 : ℝ) ≤ (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 := sq_nonneg _
  have hperFour : ∀ ℓ ∈ levelRange169 X,
      chiSqNPFour224 X ℓ k ≤ (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
    exact chiSqNPFour_le_of_uniform224 hℓp h3 (hrec4 ℓ hℓp h3)
      ((hbound X hX0 ℓ hℓ).1)
  have hperMk : ∀ ℓ ∈ levelRange169 X,
      chiSqNPMk224 X ℓ k ≤ (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 := by
    intro ℓ hℓ
    obtain ⟨h3, -, hℓp, -⟩ := mem_levelRange169.mp hℓ
    exact chiSqNPMk_le_of_uniform224 hk hℓp h3 (hrekk ℓ hℓp h3)
      ((hbound X hX0 ℓ hℓ).2)
  have heq : (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
        (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 =
      (2 * C ^ 2) * (X : ℝ) ^ 2 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
    field_simp
  have hsumFour : (∑ ℓ ∈ levelRange169 X, chiSqNPFour224 X ℓ k) ≤
      (2 * C ^ 2) * (X : ℝ) ^ 2 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
    calc (∑ ℓ ∈ levelRange169 X, chiSqNPFour224 X ℓ k)
        ≤ ∑ _ℓ ∈ levelRange169 X,
            (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 :=
          Finset.sum_le_sum hperFour
      _ = ((levelRange169 X).card : ℝ) *
            (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
            (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard hRnn
      _ = (2 * C ^ 2) * (X : ℝ) ^ 2 * Real.sqrt (X : ℝ) /
            (Real.log (X : ℝ)) ^ 3 := heq
  have hsumMk : (∑ ℓ ∈ levelRange169 X, chiSqNPMk224 X ℓ k) ≤
      (2 * C ^ 2) * (X : ℝ) ^ 2 * Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
    calc (∑ ℓ ∈ levelRange169 X, chiSqNPMk224 X ℓ k)
        ≤ ∑ _ℓ ∈ levelRange169 X,
            (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 :=
          Finset.sum_le_sum hperMk
      _ = ((levelRange169 X).card : ℝ) *
            (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Real.sqrt (X : ℝ) * Real.log (X : ℝ))) *
            (C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard hRnn
      _ = (2 * C ^ 2) * (X : ℝ) ^ 2 * Real.sqrt (X : ℝ) /
            (Real.log (X : ℝ)) ^ 3 := heq
  exact ⟨hsumFour, hsumMk⟩

end ProofGen.Erdos479
