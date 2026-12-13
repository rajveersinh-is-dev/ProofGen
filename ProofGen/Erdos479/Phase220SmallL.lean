module

public import ProofGen.Erdos479.Phase172RemainderSplit
public import ProofGen.Erdos479.Phase90IdealCounting
public import ProofGen.Erdos479.Phase45Isolation
public import ProofGen.Erdos479.Phase96Exceptions
public import ProofGen.Erdos479.Phase39Density

/-!
# Erdős Problem 479: Phase 220 — Small-ℓ Kummer tranche: uniformity audit (K4)

## Question audited

KUM_E/K4 (`research/kummer_hunt/KUM_E_literature.md:401-424`) proposes
carving the small levels `ℓ ≤ (log X)^A` out of
`KummerCharRemainder172 k` (`Phase172RemainderSplit.lean:160-163`),
mirroring `APDevSmallHyp172` (`:185-189`), on the strength of
fixed-field effective Chebotarev (Thorner–Zaman unconditional;
Grenié–Molteni under GRH) made uniform in `ℓ` by Zaman's effective
Hecke zero estimates (arXiv:1502.05679) times the tree's
discriminant control (Phase 96/97).  KUM_A Idea 4
(`research/kummer_hunt/KUM_A_analytic.md:353-438`) proposes the
in-tree analogue: a quantitative Newman–Zagier argument for
`ζ_{K_ℓ}`, `K_ℓ = M4 ℓ k` resp. `Mk ℓ k`, using only Phase 79
continuation (`Re s > θ_K`), Phase 78 3-4-1 nonvanishing, and the
Phase 154 Gaussian Phragmén–Lindelöf lemma, with `A < 1/4`.

## Verdict: Tier B (audit + conditional assembly + proved trivial tranche)

No uniform-in-`ℓ` rate for `ζ_{K_ℓ}` — indeed no rate at all for any
`ζ_K`, `K ≠ ℚ` — is available in the tree.  The exact inventory:

| Input needed for a uniform small-ℓ rate | In tree? | Location / status |
|---|---|---|
| Ideal counting `A_K(x)=κx+O(x^θ)`, `θ=1−1/d_K`, every `K` | **YES, qualitative-in-`K`** | `idealCountingHyp_proved`, `Phase90IdealCounting.lean:363`. Constant `C` is existential (sum of per-class tube constants via `choose`, `:365-400`); **no bound on `C, κ` in terms of `d_K, discr K` is stated or proved.** |
| Continuation of `ζ_K` to `Re s > θ_K` | **YES** | `ZetaKContinuationHyp_of_idealCountingHyp`, `Phase79Continuation.lean:458`; holomorphic extension `zetaExtension` (`:320`), differentiability (`:423`). **No norm/growth bound on `ζ_K(1+it)` is stated.** |
| Nonvanishing on `Re s = 1` | **YES, qualitative** | `ZetaKNonvanishingHyp_of_continuation`, `Phase78Nonvanishing.lean:460`, from the 3-4-1 product `≥1` (`:218`) on `Re>1`. **No quantitative lower bound `|ζ_K(1+it)| ≫ (log(|t|+2))^{-B}` with `K`-dependent `B` is stated.** |
| PIT `ψ_K(x) ~ x` | **YES, no rate** | `primeIdealTheoremHyp_of_idealCountingHyp`, `Phase79Continuation.lean:473`; def `Phase44SplitDensity.lean:80` is a bare `Tendsto`. Via Wiener–Ikehara (`Phase77WienerIkehara.lean:995`), which is inherently rate-free. |
| Split density `1/d_K` | **YES, no rate** | `tendsto_split_density`, `Phase45Isolation.lean:836`; decomposition error `(2n√x + n·#ramifiedPrimes)·log x` (`:437`), and `#ramifiedPrimes ≤ |discr|` (`:425`, crude divisor count). For `M4`: `card_ramifiedPrimes_le` only. |
| `log|discr_{M4 ℓ}|` bound | **NO** | Phase 96 controls only the *set* of prime divisors: `primeFactors_discr_M4_subset ⊆ {2,ℓ}` (`Phase96Exceptions.lean:238`), card `≤2` (`:281`); `Mk`: `⊆{2,ℓ}∪pf(k)` (`:254`). Exponents of `2,ℓ` in `discr` are unbounded by anything in tree, so `log|discr| ≪ ℓ²log ℓ` (KUM_A Idea 4's needed input) is **heuristic, not proved**. |
| Effective Hecke zeros (Zaman) / Newman–Zagier for `ζ_K` | **NO** | Tree zero-free campaign (Phases 150-185) is for `ζ` only; the Phase 154 lemma `norm_le_of_boundary_poly_gauss` is generic-entire, but its `ζ_K` inputs (bounds on `Re s = 1`, strip growth uniform in `K`) do not exist. Mathlib has no Dedekind-zeta continuation/nonvanishing/FE (Phase 77 header `:24`). |
| Degree growth | **YES (lower bounds)** | `[M4 ℓ k:ℚ] ≥ ℓ(ℓ−1)` (`le_finrank_M4`, `Phase95SubfieldBridge.lean:267`); `[Mk] ≥ ℓ(ℓ−1)` under `k` not an `ℓ`-th power in `ℚ` (`:313`); `[Fcyc ℓ 1 k:ℚ] = ℓ−1` exactly (`finrank_fcyc`, Phase 95 `:299` pattern, reproved below as `finrank_Fcyc220`). Hence strip widths `1−θ_K = 1/d_K ≤ 1/(ℓ(ℓ−1))` for `M4` (proved below): the continuation strip *shrinks quadratically in `ℓ`*. |

Consequences (own computation, labelled heuristic where marked):

1. **Qualitative PIT cannot give the target shape, for any `ℓ`.**
   PIT is `ψ_K(x) − x = o(x)`. The signed deviation needs
   `O(x/(log x)²)` per level. `o(x)` does not imply
   `O(x/(log x)²)` — proved below as an abstract
   sequence counterexample (`not_rate_of_tendsto220`): there are
   sequences with `a_n/n → 1` violating every bound
   `|a_n − n| ≤ C·n/(log n)²`. So the missing ingredient is a
   genuine rate theorem, not bookkeeping.
2. **Even the *signed* quantity is not `kummerDev172`.**
   `kummerDev172` is a sum of *norms* of `S_j` for the arbitrary
   `Classical.choose` phases `powResidueVal169`
   (`Phase169AvgCheb.lean:279`); PIT/split-density control the
   *signed* sums (choice-independent). KUM_A Idea 1 shows an
   adversarial admissible choice makes the norm sum `≳ X/log X`
   already at `ℓ=3`. So no PIT input, however quantitative, bounds
   `Σ_j‖S_j‖` without a canonical-phase identity (reciprocity) —
   which does not exist in tree (gap K3).
3. **Uniformity arithmetic [heuristic, not in tree].** If a
   Newman–Zagier rate existed with constants polynomial in the
   Phase 90 data, the error per level would be
   `X·exp(O(log C_K + log κ_K) − c·(log X)^{1/2}/(loglog X)^{1/2}·(1−θ_K)^{O(1)})`
   with `1−θ_{M4_ℓ} ≤ 1/(ℓ(ℓ−1))` (proved below) — but *neither*
   `log C_K, log κ_K ≪ ℓ²log ℓ` *nor* `log|discr| ≪ ℓ²log ℓ` is
   proved, and with `C_K` completely unbounded in `ℓ` from tree
   inputs the saving is swamped for *every* growing `L(X)`.
   Honest range deliverable from tree inputs alone: **fixed finite
   level sets only** (Tier A trivial tranche below), giving
   `O_{|S|}(X/log X)` — exactly one `log X` short of
   `X/(log X)²`. KUM_A's `A < 1/4` range would require building
   the Newman theorem for `ζ_K` *and* proving the three missing
   `K`-uniform bounds above; that is a multi-phase programme, not
   this phase.

## What is proved here

- **Audit instantiations (unconditional):** `fieldTheta220`,
  `idealCountingHyp_Fcyc220` (`θ = 1 − 1/(ℓ−1)` exactly for
  `ℚ(ζ_{2ℓ})`), `primeIdealTheoremHyp_M4_220`,
  `primeIdealTheoremHyp_Mk_220`, `primeIdealTheoremHyp_Fcyc220`,
  split-density `Tendsto` for `M4`/`Mk`
  (`tendsto_splitPrimesLe_M4_220`, `..._Mk_220`).
- **Degree/strip audit (unconditional):** `finrank_Fcyc220`,
  `stripWidth_M4_220`: `(finrank ℚ (M4 ℓ k):ℝ)⁻¹ ≤ ((ℓ(ℓ−1):ℕ):ℝ)⁻¹`.
- **Trivial finite tranche (Tier A, unconditional):**
  `norm_kummerCharSum169_le_card220` and
  `kummerDev172_le220`: for prime `ℓ ≥ 3`, `k ≠ 0`,
  `kummerDev172 X ℓ k ≤ 2·max(#AP₄,#AP_k) ≤ X/ℓ + 2`, and
  eventually `≤ 4X/log X` via `#AP ≤ π(X) ≤ 2X/log X`
  (`primeCounting_bounds_eventually`, `Phase39Density.lean:38`).
  Hence any *fixed finite* set of levels contributes
  `O(X/log X)` — gap to `X/(log X)²` is exactly one factor
  `log X`, and closing it needs cancellation in the norm sums
  (blocked by item 2 above), not PIT.
- **Named tranche hypotheses + assembly (Tier A conditional):**
  `smallCut220 X := ⌊(log X)^{1/4}⌋₊` (KUM_A Idea 4's `A=1/4`
  boundary), `KummerSmallHyp220`, `KummerMidHyp220`,
  `KummerTailHyp220`, and
  `KummerCharRemainder172_of_tranches220` — pure Finset splitting,
  mirroring `APDeviationHyp172_of_small172`
  (`Phase172RemainderSplit.lean:643`). All three tranche hyps
  remain **open**; no unbelievability is claimed for them beyond
  the audit above.
- **Qualitative-vs-rate gap (unconditional):**
  `not_rate_of_tendsto220`.

Nothing here proves `KummerCharRemainder172`; Erdős 479 remains
open. [R]/heuristic items above are labelled and are not used in
any proved statement.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology

/-! ## 1. Audit instantiations: counting, continuation/PIT, split density -/

/-- **Field theta (Phase 220):** the Phase 90 counting exponent
`θ_K = 1 − (finrank ℚ K)⁻¹` for a number field `K`. -/
noncomputable def fieldTheta220 (K : Type*) [Field K] [NumberField K] : ℝ :=
  1 - ((Module.finrank ℚ K : ℝ))⁻¹

/-- `fieldTheta220 K < 1` for every number field `K` (Phase 90
exponent is always admissible for Phase 79). -/
theorem fieldTheta220_lt_one (K : Type*) [Field K] [NumberField K] :
    fieldTheta220 K < 1 := by
  have hdpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hinv : (0 : ℝ) < ((Module.finrank ℚ K : ℝ))⁻¹ :=
    inv_pos.mpr (by exact_mod_cast hdpos)
  unfold fieldTheta220
  linarith

/-- **Counting for every field, in `fieldTheta220` form (Phase 220):**
repackaging of `idealCountingHyp_proved`
(`Phase90IdealCounting.lean:363`). The constant/exponent data are
exactly as strong as Phase 90: existential `κ, C` with no bound in
`K` stated. This is the uniformity blocker recorded in the header. -/
theorem idealCountingHyp_field220 (K : Type*) [Field K] [NumberField K] :
    IdealCountingHyp K (fieldTheta220 K) :=
  idealCountingHyp_proved K

/-- **PIT for every field (Phase 220):** Phase 79 + Phase 90,
pointwise per field, no uniformity and no rate. -/
theorem primeIdealTheoremHyp_all220 (K : Type*) [Field K] [NumberField K] :
    PrimeIdealTheoremHyp K :=
  primeIdealTheoremHyp_of_idealCountingHyp K (fieldTheta220_lt_one K)
    (idealCountingHyp_field220 K)

/-- **PIT for `M4 ℓ k` (Phase 220):** the `a = 4` Kummer field at
prime level `ℓ`, pointwise. -/
theorem primeIdealTheoremHyp_M4_220 {ℓ : ℕ} (k : ℤ) :
    PrimeIdealTheoremHyp (M4 ℓ k) :=
  primeIdealTheoremHyp_all220 (M4 ℓ k)

/-- **PIT for `Mk ℓ k` (Phase 220):** the `a = k` Kummer field at
level `ℓ`, pointwise. -/
theorem primeIdealTheoremHyp_Mk_220 {ℓ : ℕ} (k : ℤ) :
    PrimeIdealTheoremHyp (Mk ℓ k) :=
  primeIdealTheoremHyp_all220 (Mk ℓ k)

/-- **Exact degree of the cyclotomic subfield (Phase 220):**
`[Fcyc ℓ 1 k : ℚ] = ℓ − 1` for prime `ℓ ≥ 3`
(`finrank_fcyc` + `totient_two_mul_eq_sub_one`). -/
theorem finrank_Fcyc220 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (k : ℤ) :
    Module.finrank ℚ (Fcyc ℓ 1 k) = ℓ - 1 := by
  rw [finrank_fcyc hℓ.ne_zero one_ne_zero k, Nat.lcm_one_right]
  exact totient_two_mul_eq_sub_one hℓ h3

/-- **PIT for `ℚ(ζ_{2ℓ})` (Phase 220):** via the exact degree, the
counting exponent is `θ = 1 − 1/(ℓ−1)`; PIT itself is pointwise. -/
theorem primeIdealTheoremHyp_Fcyc220 {ℓ : ℕ} (_hℓ : ℓ.Prime) (_h3 : 3 ≤ ℓ)
    (k : ℤ) :
    PrimeIdealTheoremHyp (Fcyc ℓ 1 k) :=
  primeIdealTheoremHyp_all220 (Fcyc ℓ 1 k)

/-- **Counting for `ℚ(ζ_{2ℓ})` with the exact exponent (Phase 220):**
`IdealCountingHyp (Fcyc ℓ 1 k) (1 − ((ℓ−1:ℕ):ℝ)⁻¹)`. Note the
exponent tends to `1` as `ℓ → ∞`: this is the cyclotomic instance
of the strip-width shrinkage below. -/
theorem idealCountingHyp_Fcyc220 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    (k : ℤ) :
    IdealCountingHyp (Fcyc ℓ 1 k) (1 - (((ℓ - 1 : ℕ) : ℝ))⁻¹) := by
  have h := idealCountingHyp_field220 (Fcyc ℓ 1 k)
  unfold fieldTheta220 at h
  rwa [finrank_Fcyc220 hℓ h3 k] at h

/-- **Strip width for `M4` (Phase 220):** `1/d_{M4_ℓ} ≤ 1/(ℓ(ℓ−1))`
from `le_finrank_M4`. The continuation strip for `ζ_{M4_ℓ}`
(Phase 79, `Re s > 1 − 1/d`) therefore has width
`O(1/ℓ²)` — any Newman-type saving that loses a factor polynomial
in the width degrades quadratically in `ℓ`. -/
theorem stripWidth_M4_220 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) :
    ((Module.finrank ℚ (M4 ℓ k) : ℝ))⁻¹ ≤
      (((ℓ * (ℓ - 1) : ℕ)) : ℝ)⁻¹ := by
  have hle : ℓ * (ℓ - 1) ≤ Module.finrank ℚ (M4 ℓ k) :=
    le_finrank_M4 hℓ h3 hk
  have hpos : (0 : ℝ) < ((ℓ * (ℓ - 1) : ℕ) : ℝ) := by
    have : 0 < ℓ * (ℓ - 1) := by
      apply Nat.mul_pos hℓ.pos
      omega
    exact_mod_cast this
  have hdpos : (0 : ℝ) < (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  exact (inv_le_inv₀ hdpos hpos).mpr (by exact_mod_cast hle)

/-- **Strip width for `Mk` (Phase 220):** same bound under the
non-`ℓ`-th-power hypothesis `hkpow` of `le_finrank_Mk`. -/
theorem stripWidth_Mk_220 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) {k : ℤ}
    (hk : k ≠ 0) (hkpow : ∀ t : ℚ, t ^ ℓ ≠ (k : ℚ)) :
    ((Module.finrank ℚ (Mk ℓ k) : ℝ))⁻¹ ≤
      (((ℓ * (ℓ - 1) : ℕ)) : ℝ)⁻¹ := by
  have hle : ℓ * (ℓ - 1) ≤ Module.finrank ℚ (Mk ℓ k) :=
    le_finrank_Mk hℓ h3 hk hkpow
  have hpos : (0 : ℝ) < ((ℓ * (ℓ - 1) : ℕ) : ℝ) := by
    have : 0 < ℓ * (ℓ - 1) := by
      apply Nat.mul_pos hℓ.pos
      omega
    exact_mod_cast this
  have hdpos : (0 : ℝ) < (Module.finrank ℚ (Mk ℓ k) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  exact (inv_le_inv₀ hdpos hpos).mpr (by exact_mod_cast hle)

/-- **Split density for `M4 ℓ k` (Phase 220):** qualitative
Chebotarev from PIT + Galois (`tendsto_split_density`,
`Phase45Isolation.lean:836`). Controls the *signed* split count
only; see header item 2 for why this does not bound
`kummerDev172` (a norm sum). -/
theorem tendsto_splitPrimesLe_M4_220 {ℓ : ℕ} (hℓ : ℓ.Prime) (_h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (M4 ℓ k) X).card : ℝ) /
        (Nat.primeCounting X : ℝ))
      Filter.atTop (nhds (1 / (Module.finrank ℚ (M4 ℓ k) : ℝ))) := by
  haveI : IsGalois ℚ (M4 ℓ k) := isGalois_M4 hℓ hk
  exact tendsto_split_density (M4 ℓ k) (primeIdealTheoremHyp_M4_220 k)

/-- **Split density for `Mk ℓ k` (Phase 220):** same, for the
`a = k` field. -/
theorem tendsto_splitPrimesLe_Mk_220 {ℓ : ℕ} (hℓ : ℓ.Prime) (_h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (_hkpow : ∀ t : ℚ, t ^ ℓ ≠ (k : ℚ)) :
    Filter.Tendsto
      (fun X : ℕ => ((splitPrimesLe (Mk ℓ k) X).card : ℝ) /
        (Nat.primeCounting X : ℝ))
      Filter.atTop (nhds (1 / (Module.finrank ℚ (Mk ℓ k) : ℝ))) := by
  haveI : IsGalois ℚ (Mk ℓ k) := isGalois_Mk hℓ hk
  exact tendsto_split_density (Mk ℓ k) (primeIdealTheoremHyp_Mk_220 k)

/-! ## 2. The trivial finite tranche: norm sums bounded by AP counts -/

/-- The chosen phase has norm `1` under the spec hypotheses
(`powResidueVal169_spec`, `Phase169AvgCheb.lean:282`). -/
theorem norm_powResidueVal169_eq_one220 {p ℓ : ℕ} (hℓ : 0 < ℓ)
    (hp : p.Prime) (hdvd : 2 * ℓ ∣ p - 1) {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    ‖powResidueVal169 p ℓ a‖ = 1 := by
  have hzpow := (powResidueVal169_spec p ℓ a hℓ hp hdvd ha).1
  have hnorm : ‖powResidueVal169 p ℓ a‖ ^ (2 * ℓ) = 1 := by
    rw [← norm_pow, hzpow, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)).mp hnorm

/-- **Trivial norm bound (Phase 220):** under `(a : ZMod p) ≠ 0` on
the AP finset, `‖S_j‖ ≤ #AP`. This is all the tree gives for the
*norm* sums without reciprocity/cancellation. -/
theorem norm_kummerCharSum169_le_card220 {X ℓ : ℕ} (hℓ : 0 < ℓ) {a : ℤ}
    {E : Finset ℕ}
    (haE : ∀ p ∈ apFinset169 X ℓ E, (a : ZMod p) ≠ 0) (j : ℕ) :
    ‖kummerCharSum169 X ℓ a E j‖ ≤ ((apFinset169 X ℓ E).card : ℝ) := by
  unfold kummerCharSum169
  calc ‖∑ p ∈ apFinset169 X ℓ E, (powResidueVal169 p ℓ a) ^ j‖
      ≤ ∑ p ∈ apFinset169 X ℓ E, ‖(powResidueVal169 p ℓ a) ^ j‖ :=
        norm_sum_le _ _
    _ = ∑ _p ∈ apFinset169 X ℓ E, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        obtain ⟨-, -, hpprime, -, hdvd⟩ := mem_apFinset169.mp hp
        rw [norm_pow, norm_powResidueVal169_eq_one220 hℓ hpprime hdvd (haE p hp),
          one_pow]
    _ = ((apFinset169 X ℓ E).card : ℝ) := by simp

/-- `kummerDev172` is nonnegative (Phase 220). -/
theorem kummerDev172_nonneg220 (X ℓ : ℕ) (k : ℤ) :
    0 ≤ kummerDev172 X ℓ k := by
  unfold kummerDev172
  refine add_nonneg ?_ ?_ <;>
    refine mul_nonneg (by positivity) ?_
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- **Per-level trivial bound by AP counts (Phase 220):** for prime
`ℓ` and `k ≠ 0`, `kummerDev172 X ℓ k ≤ #AP₄ + #AP_k`. The weights
`(2ℓ)⁻¹` against `< 2ℓ` terms and the trivial bound `‖S_j‖ ≤ #AP`
give each half `≤ #AP`. -/
theorem kummerDev172_le_add_card220 {ℓ : ℕ} (hℓ : ℓ.Prime) (_h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerDev172 X ℓ k ≤
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) +
        ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) := by
  have hℓpos : 0 < ℓ := hℓ.pos
  have ha4 : ∀ p ∈ apFinset169 X ℓ (E4' ℓ k), ((4 : ℤ) : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact four_intCast_ne_zero_of_not_mem_E4' hℓ k hpprime hpE
  have hak : ∀ p ∈ apFinset169 X ℓ (Ek' ℓ k), (k : ZMod p) ≠ 0 := by
    intro p hp
    obtain ⟨-, -, hpprime, hpE, -⟩ := mem_apFinset169.mp hp
    exact k_intCast_ne_zero_of_not_mem_Ek' hℓ hk hpprime hpE
  have hcard4 : (((Finset.range (2 * ℓ)).erase 0).erase ℓ).card ≤ 2 * ℓ := by
    refine le_trans (Finset.card_le_card (Finset.erase_subset _ _)) ?_
    refine le_trans (Finset.card_le_card (Finset.erase_subset _ _)) ?_
    exact le_of_eq (Finset.card_range (2 * ℓ))
  have hcardk : ((Finset.range (2 * ℓ)).erase 0).card ≤ 2 * ℓ := by
    refine le_trans (Finset.card_le_card (Finset.erase_subset _ _)) ?_
    exact le_of_eq (Finset.card_range (2 * ℓ))
  have hsum4 : (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
        ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖) ≤
      (2 * ℓ : ℝ) * ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) fun j _ =>
        norm_kummerCharSum169_le_card220 hℓpos ha4 j) ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard4)
      (Nat.cast_nonneg _)
  have hsumk : (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
        ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖) ≤
      (2 * ℓ : ℝ) * ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) := by
    refine le_trans (Finset.sum_le_card_nsmul _ _
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) fun j _ =>
        norm_kummerCharSum169_le_card220 hℓpos hak j) ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcardk)
      (Nat.cast_nonneg _)
  have h2ℓ : (0 : ℝ) < 2 * (ℓ : ℝ) := by
    have : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓpos
    linarith
  have hhalf4 : (2 * (ℓ : ℝ))⁻¹ *
        (∑ j ∈ ((Finset.range (2 * ℓ)).erase 0).erase ℓ,
          ‖kummerCharSum169 X ℓ (4 : ℤ) (E4' ℓ k) j‖) ≤
      ((apFinset169 X ℓ (E4' ℓ k)).card : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left hsum4 (by positivity)) ?_
    rw [← mul_assoc, inv_mul_cancel₀ h2ℓ.ne', one_mul]
  have hhalfk : (2 * (ℓ : ℝ))⁻¹ *
        (∑ j ∈ (Finset.range (2 * ℓ)).erase 0,
          ‖kummerCharSum169 X ℓ k (Ek' ℓ k) j‖) ≤
      ((apFinset169 X ℓ (Ek' ℓ k)).card : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left hsumk (by positivity)) ?_
    rw [← mul_assoc, inv_mul_cancel₀ h2ℓ.ne', one_mul]
  unfold kummerDev172
  exact add_le_add hhalf4 hhalfk

/-- **Per-level bound `X/ℓ + 2` (Phase 220):** combining the AP-card
bound with `#AP ≤ X/(2ℓ) + 1` (`apFinset169_card_le172`,
`Phase172RemainderSplit.lean:339`). Unconditional, but `X/ℓ` at
fixed `ℓ` is `Θ(X)` — useless at the `X/(log X)²` scale; see the
`X/log X` version below. -/
theorem kummerDev172_le_div_add_two220 {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ)
    {k : ℤ} (hk : k ≠ 0) (X : ℕ) :
    kummerDev172 X ℓ k ≤ (X : ℝ) / (ℓ : ℝ) + 2 := by
  have hcard4 := apFinset169_card_le172 (X := X) hℓ.pos (E4' ℓ k)
  have hcardk := apFinset169_card_le172 (X := X) hℓ.pos (Ek' ℓ k)
  have hℓne : (ℓ : ℝ) ≠ 0 := by exact_mod_cast hℓ.pos.ne'
  have h := kummerDev172_le_add_card220 hℓ h3 hk X
  refine h.trans ?_
  have heq : (2 : ℝ) * ((X : ℝ) / (2 * (ℓ : ℝ)) + 1) =
      (X : ℝ) / (ℓ : ℝ) + 2 := by field_simp
  rw [← heq]
  linarith [hcard4, hcardk]

/-- `#apFinset169 ≤ π(X)` (Phase 220). -/
theorem apFinset169_card_le_primeCounting220 (X ℓ : ℕ) (E : Finset ℕ) :
    ((apFinset169 X ℓ E).card : ℝ) ≤ (Nat.primeCounting X : ℝ) := by
  have hsub : apFinset169 X ℓ E ⊆
      (Finset.range (X + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨-, hpX, hpprime, -, -⟩ := mem_apFinset169.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpprime⟩
  have hπ : Nat.primeCounting X =
      ((Finset.range (X + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting_eq_primeCounting'_succ]
    exact Nat.count_eq_card_filter_range Nat.Prime (X + 1)
  have hcard := Finset.card_le_card hsub
  rw [hπ]
  exact_mod_cast hcard

/-- **Eventually `kummerDev172 ≤ 4X/log X` per level (Phase 220):**
via `#AP ≤ π(X) ≤ 2X/log X` eventually
(`primeCounting_bounds_eventually`, `Phase39Density.lean:38`, from
PNT-equivalence). This is the best bound the *trivial* input gives:
one factor `log X` short of the `X/(log X)²` target. -/
theorem kummerDev172_eventually_le220 {k : ℤ} (hk : k ≠ 0) :
    ∃ Xπ : ℕ, ∀ X ≥ Xπ, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      kummerDev172 X ℓ k ≤ 4 * (X : ℝ) / Real.log (X : ℝ) := by
  obtain ⟨Xπ, hπ⟩ := primeCounting_bounds_eventually
  refine ⟨Xπ, fun X hX ℓ hℓ h3 => ?_⟩
  have hle := kummerDev172_le_add_card220 hℓ h3 hk X
  have hA4 := (apFinset169_card_le_primeCounting220 X ℓ (E4' ℓ k)).trans
    (hπ X hX).2
  have hAk := (apFinset169_card_le_primeCounting220 X ℓ (Ek' ℓ k)).trans
    (hπ X hX).2
  refine hle.trans ?_
  have heq : (4 : ℝ) * (X : ℝ) / Real.log (X : ℝ) =
      2 * (X : ℝ) / Real.log (X : ℝ) + 2 * (X : ℝ) / Real.log (X : ℝ) := by
    ring
  rw [heq]
  exact add_le_add hA4 hAk

/-- **Finite-set tranche (Tier A, Phase 220):** for any *fixed finite*
set `S` of prime levels `≥ 3`, `Σ_{ℓ∈S} kummerDev172 X ℓ k ≤
C_S·X/log X` eventually, with `C_S = 4·#S`. This is the honest
small-ℓ tranche available from tree inputs: the gap to
`C·X/(log X)²` is exactly one factor `log X`, and (header items
1-2) neither qualitative PIT (signed, rate-free) nor a uniform
Newman rate (absent) closes it for the norm sum. -/
theorem sum_kummerDev_fixed_finset220 {k : ℤ} (hk : k ≠ 0) (S : Finset ℕ)
    (hS : ∀ ℓ ∈ S, ℓ.Prime ∧ 3 ≤ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ S, kummerDev172 X ℓ k) ≤ C * (X : ℝ) / Real.log (X : ℝ) := by
  obtain ⟨Xπ, hπ⟩ := kummerDev172_eventually_le220 hk
  refine ⟨4 * (S.card : ℝ), by positivity, Xπ, fun X hX => ?_⟩
  have hper : ∀ ℓ ∈ S, kummerDev172 X ℓ k ≤
      4 * (X : ℝ) / Real.log (X : ℝ) := by
    intro ℓ hℓS
    exact hπ X hX ℓ (hS ℓ hℓS).1 (hS ℓ hℓS).2
  calc (∑ ℓ ∈ S, kummerDev172 X ℓ k)
      ≤ ∑ _ℓ ∈ S, (4 * (X : ℝ) / Real.log (X : ℝ)) :=
        Finset.sum_le_sum hper
    _ = (4 * (S.card : ℝ)) * (X : ℝ) / Real.log (X : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

/-! ## 3. Named small/mid/tail tranche hypotheses and assembly -/

/-- **Small-level cutoff (Phase 220):** `L(X) = ⌊(log X)^{1/4}⌋₊`,
the boundary `A = 1/4` of KUM_A Idea 4. No proved bound at this
growing cutoff is claimed (see header verdict); it is the named
target shape only. -/
noncomputable def smallCut220 (X : ℕ) : ℕ :=
  ⌊(Real.log (X : ℝ)) ^ ((1 : ℝ) / 4)⌋₊

/-- **Named small-ℓ Kummer tranche (Phase 220; open):** the Kummer
part summed over levels `ℓ ≤ smallCut220 X` only is
`O(X/(log X)²)`. Mirror of `APDevSmallHyp172`
(`Phase172RemainderSplit.lean:185`). -/
def KummerSmallHyp220 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ℓ ≤ smallCut220 X),
        kummerDev172 X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Named middle-ℓ Kummer tranche (Phase 220; open):** levels
in the rest (`ℓ > smallCut220 X`) with `ℓ ≤ levelCut172 X`.
Rest-relative form, so the three-tranche partition below is exact
for every `X` (when `smallCut220 X ≤ levelCut172 X`, eventually,
this is the usual `smallCut220 X < ℓ ≤ levelCut172 X`). -/
def KummerMidHyp220 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ (levelRange169 X).filter
        (fun ℓ => ¬ℓ ≤ smallCut220 X ∧ ℓ ≤ levelCut172 X),
        kummerDev172 X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Named tail-ℓ Kummer tranche (Phase 220; open):** levels in
the rest with `ℓ > levelCut172 X` (rest-relative, cf.
`KummerMidHyp220`). Unlike the AP tail (`tailAPDev172_le`), no
unconditional Kummer tail at this cutoff is proved in tree. -/
def KummerTailHyp220 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ (levelRange169 X).filter
        (fun ℓ => ¬ℓ ≤ smallCut220 X ∧ ¬ℓ ≤ levelCut172 X),
        kummerDev172 X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Named rest-of-levels Kummer tranche (Phase 220; open):**
levels `ℓ > smallCut220 X`. -/
def KummerRestHyp220 (k : ℤ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
    (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ smallCut220 X),
        kummerDev172 X ℓ k) ≤
      C * (X : ℝ) / (Real.log (X : ℝ)) ^ 2

/-- **Assembly (Phase 220):** small tranche + rest tranche ⟹
`KummerCharRemainder172 k` (pure Finset split, mirroring
`APDeviationHyp172_of_small172`). -/
theorem KummerCharRemainder172_of_small_rest220 {k : ℤ}
    (hs : KummerSmallHyp220 k) (hr : KummerRestHyp220 k) :
    KummerCharRemainder172 k := by
  obtain ⟨C₁, hC₁, X₁, hsbound⟩ := hs
  obtain ⟨C₂, hC₂, X₂, hrbound⟩ := hr
  refine ⟨C₁ + C₂, by linarith, max X₁ X₂, fun X hX => ?_⟩
  have hX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX₂ : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have hsplit : (∑ ℓ ∈ levelRange169 X, kummerDev172 X ℓ k) =
      (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ℓ ≤ smallCut220 X),
        kummerDev172 X ℓ k) +
      (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ smallCut220 X),
        kummerDev172 X ℓ k) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  calc (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ℓ ≤ smallCut220 X),
          kummerDev172 X ℓ k) +
        (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => ¬ℓ ≤ smallCut220 X),
          kummerDev172 X ℓ k)
      ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (hsbound X hX₁) (hrbound X hX₂)
    _ = (C₁ + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Rest from middle + tail (Phase 220):** `KummerMidHyp220` +
`KummerTailHyp220` ⟹ `KummerRestHyp220` (pure Finset split of
the rest filter at `levelCut172 X`). -/
theorem KummerRestHyp220_of_mid_tail220 {k : ℤ}
    (hm : KummerMidHyp220 k) (ht : KummerTailHyp220 k) :
    KummerRestHyp220 k := by
  obtain ⟨C₁, hC₁, X₁, hmbound⟩ := hm
  obtain ⟨C₂, hC₂, X₂, htbound⟩ := ht
  refine ⟨C₁ + C₂, by linarith, max X₁ X₂, fun X hX => ?_⟩
  have hX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  have hX₂ : X₂ ≤ X := le_trans (le_max_right _ _) hX
  have hmid_eq : (levelRange169 X).filter
        (fun ℓ => ¬ℓ ≤ smallCut220 X ∧ ℓ ≤ levelCut172 X) =
      ((levelRange169 X).filter (fun ℓ => ¬ℓ ≤ smallCut220 X)).filter
        (fun ℓ => ℓ ≤ levelCut172 X) := by
    ext ℓ
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · intro h
      exact ⟨h.1.1, h.1.2, h.2⟩
  have htail_eq : (levelRange169 X).filter
        (fun ℓ => ¬ℓ ≤ smallCut220 X ∧ ¬ℓ ≤ levelCut172 X) =
      ((levelRange169 X).filter (fun ℓ => ¬ℓ ≤ smallCut220 X)).filter
        (fun ℓ => ¬ℓ ≤ levelCut172 X) := by
    ext ℓ
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · intro h
      exact ⟨h.1.1, h.1.2, h.2⟩
  have hsplit : (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ => ¬ℓ ≤ smallCut220 X), kummerDev172 X ℓ k) =
      (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ => ¬ℓ ≤ smallCut220 X ∧ ℓ ≤ levelCut172 X),
          kummerDev172 X ℓ k) +
      (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ => ¬ℓ ≤ smallCut220 X ∧ ¬ℓ ≤ levelCut172 X),
          kummerDev172 X ℓ k) := by
    rw [hmid_eq, htail_eq]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  calc (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ => ¬ℓ ≤ smallCut220 X ∧ ℓ ≤ levelCut172 X),
          kummerDev172 X ℓ k) +
        (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ => ¬ℓ ≤ smallCut220 X ∧ ¬ℓ ≤ levelCut172 X),
          kummerDev172 X ℓ k)
      ≤ C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 +
          C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 :=
        add_le_add (hmbound X hX₁) (htbound X hX₂)
    _ = (C₁ + C₂) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by ring

/-- **Three-tranche assembly (Phase 220):** small + middle + tail
⟹ `KummerCharRemainder172 k`. All three tranche hypotheses
remain open; this is the K4 mirror of
`KMNCharRemainder169_of_APDevSmall_Kummer172`. -/
theorem KummerCharRemainder172_of_tranches220 {k : ℤ}
    (hs : KummerSmallHyp220 k) (hm : KummerMidHyp220 k)
    (ht : KummerTailHyp220 k) :
    KummerCharRemainder172 k :=
  KummerCharRemainder172_of_small_rest220 hs
    (KummerRestHyp220_of_mid_tail220 hm ht)

/-! ## 4. The qualitative-vs-rate gap, as an abstract sequence fact -/

/-- **Qualitative `Tendsto` does not imply the `X/(log X)²` rate
(Phase 220):** there is a sequence `a n` with `a n / n → 1` (the
PIT shape, `PrimeIdealTheoremHyp`) violating every bound
`|a n − n| ≤ C·n/(log n)²`. Hence no argument whose only analytic
input is qualitative PIT — for `ζ_K` or any other `L`-function —
can produce the small-ℓ tranche target; a genuine rate theorem
(Newman–Zagier/Hadamard with `K`-uniform constants) is required,
and the audit in §1 shows its inputs are absent from tree.
Counterexample: `a n = n + n/(log n + 1)`. -/
theorem not_rate_of_tendsto220 :
    ¬ ∀ a : ℕ → ℝ, Filter.Tendsto (fun n => a n / (n : ℝ))
        Filter.atTop (nhds 1) →
      ∃ C X₀ : ℕ, ∀ n ≥ X₀,
        |a n - (n : ℝ)| ≤ (C : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 := by
  intro hrate
  set a : ℕ → ℝ := fun n => (n : ℝ) + (n : ℝ) / (Real.log (n : ℝ) + 1) with hadef
  have hlogtop : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) + 1)
      Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono _
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact fun n => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1)
  have hlim : Filter.Tendsto (fun n => a n / (n : ℝ)) Filter.atTop (nhds 1) := by
    have heq : (fun n => a n / (n : ℝ)) =ᶠ[Filter.atTop]
        (fun n => (1 : ℝ) + (Real.log (n : ℝ) + 1)⁻¹) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn0 : ((n : ℝ)) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [hadef]
      field_simp
    have hinv : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ) + 1)⁻¹)
        Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hlogtop
    have hsum := Filter.Tendsto.const_add (1 : ℝ) hinv
    rw [add_zero] at hsum
    exact Filter.Tendsto.congr' heq.symm hsum
  obtain ⟨C, X₀, hC⟩ := hrate a hlim
  have hlogev : ∀ᶠ n : ℕ in Filter.atTop,
      max (2 * |(C : ℝ)|) 1 < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop _
  obtain ⟨n, hnlog, hnX⟩ :=
    (hlogev.and (Filter.eventually_ge_atTop (max X₀ 3))).exists
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hnX
  have hnX₀ : n ≥ X₀ := le_trans (le_max_left _ _) hnX
  have hn0R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set L : ℝ := Real.log (n : ℝ) with hLdef
  have hL1 : (1 : ℝ) < L := lt_of_le_of_lt (le_max_right _ _) hnlog
  have hLC : 2 * |(C : ℝ)| < L := lt_of_le_of_lt (le_max_left _ _) hnlog
  have hLpos : (0 : ℝ) < L := by linarith
  have hr := hC n hnX₀
  have hdiff : a n - (n : ℝ) = (n : ℝ) / (L + 1) := by
    rw [hadef]
    simp [hLdef]
  rw [hdiff, abs_of_nonneg
    (div_nonneg hn0R.le (by linarith : (0 : ℝ) ≤ L + 1))] at hr
  have hcancel : (1 : ℝ) / (L + 1) ≤ (C : ℝ) / L ^ 2 := by
    have hmul : (n : ℝ) * ((1 : ℝ) / (L + 1)) ≤ (n : ℝ) * ((C : ℝ) / L ^ 2) := by
      have e1 : (n : ℝ) * ((1 : ℝ) / (L + 1)) = (n : ℝ) / (L + 1) := by ring
      have e2 : (n : ℝ) * ((C : ℝ) / L ^ 2) = (C : ℝ) * (n : ℝ) / L ^ 2 := by ring
      rw [e1, e2]
      exact hr
    exact (mul_le_mul_iff_of_pos_left hn0R).mp hmul
  have hcross : L ^ 2 ≤ (C : ℝ) * (L + 1) := by
    have h := (div_le_div_iff₀ (by linarith : (0 : ℝ) < L + 1)
      (pow_pos hLpos 2)).mp hcancel
    linarith [h]
  have hupper : (C : ℝ) * (L + 1) ≤ (2 * |(C : ℝ)|) * L := by
    calc (C : ℝ) * (L + 1) ≤ |(C : ℝ)| * (L + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self _)
            (by linarith : (0 : ℝ) ≤ L + 1)
      _ ≤ |(C : ℝ)| * (2 * L) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = (2 * |(C : ℝ)|) * L := by ring
  have hlt : (2 * |(C : ℝ)|) * L < L ^ 2 := by
    have h := mul_lt_mul_of_pos_right hLC hLpos
    have heq : L * L = L ^ 2 := by ring
    rw [heq] at h
    exact h
  linarith [hcross, hupper, hlt]

end ProofGen.Erdos479
