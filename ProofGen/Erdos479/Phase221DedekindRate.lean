module

public import ProofGen.Erdos479.Phase220SmallL
public import ProofGen.Erdos479.Phase79Continuation
public import ProofGen.Erdos479.Phase45Isolation
public import ProofGen.Erdos479.Phase95SubfieldBridge

/-!
# Erdős Problem 479: Phase 221 — Dedekind-ζ rate for `K_ℓ = ℚ(ζ_{2ℓ})`-fields: inventory, proved upper bound, conditional assembly

## Inventory (exact, verified against the tree)

Naming trap first: in this tree `zetaK m n k` (`Phase53LocalFactor.lean:1114`) is the
cyclotomic root-of-unity *element* of `KMN m n k`, **not** a zeta function. The
Dedekind zeta is Mathlib's `NumberField.dedekindZeta K` (imported at
`Phase44SplitDensity.lean:4`), and its in-tree analytic continuation is Phase 79's
`zetaExtension K κ` (`Phase79Continuation.lean:320`), differentiable on `Re s > θ`
(`differentiableAt_zetaExtension :423`), packaged as `ZetaKContinuationHyp` (`:458`).

| Input | In tree? | Location / status |
|---|---|---|
| Ideal counting `A_K(x)=κx+O(x^θ)`, `θ=1−1/d_K`, every `K` | **YES, existential constants** | `idealCountingHyp_proved`, `Phase90IdealCounting.lean:363`. `κ, C` come from `Classical.choose` over class reps (`:365-400`); **no bound on `κ_K, C_K` in terms of `d_K`/discr is stated anywhere.** |
| Continuation to `Re s > θ_K = 1−1/d_K` | **YES** | `zetaExtension` (`Phase79Continuation.lean:320`), `differentiableAt_zetaExtension` (`:423`), `ZetaKContinuationHyp_of_idealCountingHyp` (`:458`). |
| Growth bound on the extension on `Re s ≥ 1` | **NONE before this file** | No `norm_zetaExtension`/`norm_zetaRemainder` bound exists in the tree (grep: only the internal integrability bound `integrableOn_idealError_mul_cpow`, `Phase79Continuation.lean:163`). **Proved here** (§1): `‖zetaRemainder‖ ≤ ‖s‖·C/(1−θ)`, `‖zetaExtension‖ ≤ ‖s‖‖κ‖ + ‖s−1‖‖s‖C/(1−θ)` on `Re s ≥ 1`. With Phase 90's `θ=1−1/d` the constant is `C_K·d_K` — per-field proved, **uniformity in `ℓ` absent** because `C_K, κ_K` are existential. |
| Nonvanishing on `Re s = 1` | **YES, qualitative only** | 3-4-1 product `‖ζ_K(σ)‖³‖ζ_K(σ+it)‖⁴‖ζ_K(σ+2it)‖ ≥ 1` for `σ>1` (`norm_dedekindZeta_product_ge_one`, `Phase78Nonvanishing.lean:218`); limit gives `ZetaKNonvanishingHyp` (`:460`). **No quantitative lower bound** `‖ζ_K(1+it)‖ ≫ (log(|t|+2))^{−B}` and **no zero-free strip** for `ζ_K` exist (grep `zetaK_ne_zero`: 0 hits; nearest is `dedekindZeta_ne_zero_of_one_lt_re`, `Phase77WienerIkehara.lean:354`, `Re>1` only). |
| PIT `ψ_K(x) ~ x` | **YES, no rate** | Def `PrimeIdealTheoremHyp`, `Phase44SplitDensity.lean:80` (bare `Tendsto`); `primeIdealTheoremHyp_of_idealCountingHyp`, `Phase79Continuation.lean:473`. §2 here: sharpest unconditional form is `ψ_K(x)−x = o(x)` (`psiK_sub_isLittleO221`). |
| Isolation bound | **YES, quantitative in `x`** | `psiK_decomp_bound`, `Phase45Isolation.lean:437`: `|ψ_K − d·θ_split| ≤ (2d√x + d·#ram)·log x`, where `ramifiedPrimes K` = **divisors** of `discr K` (`:349-350`), crudely `≤ |discr K|` (`:425`). |
| `φ`-type discr control for `M4 ℓ` | **PARTIAL** | Prime factors `⊆ {2,ℓ}` (`primeFactors_discr_M4_subset`, `Phase96Exceptions.lean:238`, card `≤2` at `:281`) — but this bounds `primeFactors`, **not** the divisor count `τ(|discr|)` that Phase 45 consumes, and no bound on `|discr_{M4_ℓ}|` or its exponents exists in tree (Phase 97 gives explicit *conductors*, no size bound). |
| Degree | lower bound only | `[M4 ℓ k:ℚ] ≥ ℓ(ℓ−1)` (`le_finrank_M4`, `Phase95SubfieldBridge.lean:267`), so strip width `1/d ≤ 1/(ℓ(ℓ−1))`. |

## Verdict on an unconditional range: **none** (Tier B/C, honest)

The best provable rate from tree inputs is the qualitative `ψ_K(x) = x + o(x)` per
fixed field (§2). It does **not** yield `O(x/(log x)²)` at any level, growing or
fixed: `not_rate_of_tendsto220` (`Phase220SmallL.lean:591`) proves abstractly that
`a_n/n → 1` does not imply `|a_n − n| ≤ C·n/(log n)²`. Quantitative PIT for
`ζ_K` (Newman–Zagier) is absent; its Phase 154 interpolation lemma is generic-entire
for `ζ` only, and the `ζ_K` inputs above (uniform `κ_K, C_K`, quantitative lower
bound, `τ(|discr|)` bound) are missing. **Hence there is no `ℓ`-range,
`ℓ ≤ (log X)^A` included, on which tree inputs beat `X/(log X)²`.**

## Requirement table: what would give `ℓ ≤ (log X)^A`, `A < 1/4`

| # | Required input (exact form consumed in §5) | Status |
|---|---|---|
| R1 | Uniform ψ-rate: `|ψ_{M4_ℓ}(X) − X| ≤ C·ℓ²·X/(log X)³` for prime `ℓ≥3`, `ℓ ≤ (log X)^A`, `X ≥ X₀`, `C` independent of `ℓ,X` (the output a Newman–Zagier argument for `ζ_{M4_ℓ}` must produce) | **OPEN named** — bundled in `DedekindNZHyp221` |
| R2 | Upper bound on extension on `Re=1` with `ℓ`-explicit constants (for a Newman proof of R1): `‖H_K(1+it)‖ ≪_K (1+|t|)` | **Per-field proved here** (§1) with constant `‖κ_K‖ + C_K·d_K`; `ℓ`-uniformity blocked by existential Phase 90 `κ,C` |
| R3 | Quantitative lower bound `‖H_K(1+it)‖ ≫_K (log(|t|+2))^{−B_K}` (Newman input) | **OPEN** — Phase 78 is qualitative (limit argument, no rate) |
| R4 | Ramified divisor bound: `#(divisors of discr_{M4_ℓ}) = #(ramifiedPrimes (M4 ℓ k)) ≤ ℓ⁴` | **OPEN named** — bundled in `DedekindNZHyp221`; Phase 96 controls prime *factors* only |
| R5 | Quantitative `θ_split → #(split)` (card) conversion | **OPEN** — tree has only `=o(X)` (`Phase45Isolation.lean:699`); Phase 175/176 conversion is AP-specific (`thetaAP`) |

## What is proved here

- **§1 (new, unconditional):** norm bounds for `zetaRemainder`/`zetaExtension` on
  `Re s ≥ 1` from the Phase 79 integral representation (R2, per-field form).
- **§2:** `ψ_K(x) − x = o(x)` from qualitative PIT; abstract PIT↛rate restated.
- **§3:** generic assembly `ψ`-deviation `E` ⇒ `|θ_split(x) − x/d| ≤ E/d + (2√x+#ram)log x`
  from `psiK_decomp_bound`.
- **§4:** absorption: `2√X log X ≤ X/(log X)²` eventually, and
  `(log X)^{4A}·log X ≤ X/(log X)²` eventually for `A < 1/4`.
- **§5 (Tier B conditional):** `DedekindNZHyp221 k hk A` (R1+R4) ⟹
  `|thetaSplitK (M4 ℓ k) X − X/[M4_ℓ:ℚ]| ≤ C'·X/(log X)²` for all prime
  `ℓ ≥ 3` with `ℓ ≤ (log X)^A`, `0 < A < 1/4`. The conclusion is the **weighted**
  split count `thetaSplitK`; the card form needs R5 and is not claimed.

Nothing here proves `KummerCharRemainder172`, a Newman rate for `ζ_K`, or any
piece of Erdős 479. No `sorry`/`admit`/`native_decide`/custom axiom is used.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical
open scoped NumberField Topology
open Filter Asymptotics MeasureTheory

variable (K : Type*) [Field K] [NumberField K]

/-! ## 1. Growth of the Phase 79 extension on `Re s ≥ 1` (new) -/

/-- **Remainder bound (Phase 221):** on `Re s ≥ 1`, under the counting error
bound `‖E(x)‖ ≤ C·x^θ` (`θ < 1`), the Phase 79 remainder integral satisfies
`‖zetaRemainder K κ s‖ ≤ ‖s‖ · C/(1−θ)`. This is R2 in per-field form: with
Phase 90's `θ = 1 − 1/d_K` the constant is `C_K·d_K`, and uniformity in `K`
fails exactly because Phase 90's `C_K, κ_K` are existential. -/
theorem norm_zetaRemainder_le221 {κ θ C : ℝ} (hθ : θ < 1) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖zetaRemainder K κ s‖ ≤ ‖s‖ * (C / (1 - θ)) := by
  have hθs : θ < s.re := hθ.trans_le hs
  have hint : IntegrableOn (fun x : ℝ => idealError K κ x * (x : ℂ) ^ (-(s + 1)))
      (Set.Ioi 1) :=
    integrableOn_idealError_mul_cpow K hC hbound hθs
  have hg : IntegrableOn (fun x : ℝ => C * x ^ (θ - 2)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
  have hpt : ∀ x ∈ Set.Ioi (1 : ℝ),
      ‖idealError K κ x * (x : ℂ) ^ (-(s + 1))‖ ≤ C * x ^ (θ - 2) := by
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := hx.le
    have hxpos : (0 : ℝ) < x := zero_lt_one.trans hx
    calc ‖idealError K κ x * (x : ℂ) ^ (-(s + 1))‖
        = ‖idealError K κ x‖ * x ^ (-(s.re + 1)) := by
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
          simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      _ ≤ (C * x ^ θ) * x ^ (-(s.re + 1)) :=
          mul_le_mul_of_nonneg_right (hbound x hx1) (Real.rpow_nonneg hxpos.le _)
      _ = C * x ^ (θ - s.re - 1) := by
          rw [mul_assoc, ← Real.rpow_add hxpos]
          ring_nf
      _ ≤ C * x ^ (θ - 2) := by
          apply mul_le_mul_of_nonneg_left _ hC
          exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hInt : (∫ x in Set.Ioi (1 : ℝ), C * x ^ (θ - 2)) = C / (1 - θ) := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (show θ - 2 < -1 by linarith)
      zero_lt_one]
    simp only [Real.one_rpow]
    have h1 : (θ - 2 + 1 : ℝ) = -(1 - θ) := by ring
    rw [h1, neg_div_neg_eq, mul_one_div]
  unfold zetaRemainder
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
  refine le_trans (norm_integral_le_integral_norm _) ?_
  rw [← hInt]
  exact setIntegral_mono_on hint.norm hg measurableSet_Ioi hpt

/-- **Extension bound (Phase 221):** on `Re s ≥ 1`,
`‖zetaExtension K κ s‖ ≤ ‖s‖·|κ| + ‖s−1‖·‖s‖·(C/(1−θ))`, from
`zetaExtension = sκ + (s−1)·zetaRemainder` (`Phase79Continuation.lean:320`)
and `norm_zetaRemainder_le221`. At `s = 1 + it` this is `O_K(1+|t|)` with the
explicit per-field constant above — the upper-bound half of a Newman argument
for `ζ_K`; the matching quantitative lower bound (R3) does not exist in tree. -/
theorem norm_zetaExtension_le221 {κ θ C : ℝ} (hθ : θ < 1) (hC : 0 ≤ C)
    (hbound : ∀ x : ℝ, 1 ≤ x → ‖idealError K κ x‖ ≤ C * x ^ θ)
    {s : ℂ} (hs : 1 ≤ s.re) :
    ‖zetaExtension K κ s‖ ≤ ‖s‖ * |κ| + ‖s - 1‖ * ‖s‖ * (C / (1 - θ)) := by
  have hR := norm_zetaRemainder_le221 K hθ hC hbound hs
  unfold zetaExtension
  refine le_trans (norm_add_le _ _) ?_
  have h1 : ‖s * (κ : ℂ)‖ = ‖s‖ * |κ| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : ‖(s - 1) * zetaRemainder K κ s‖ ≤ ‖s - 1‖ * ‖s‖ * (C / (1 - θ)) := by
    rw [norm_mul]
    calc ‖s - 1‖ * ‖zetaRemainder K κ s‖
        ≤ ‖s - 1‖ * (‖s‖ * (C / (1 - θ))) :=
          mul_le_mul_of_nonneg_left hR (norm_nonneg _)
      _ = ‖s - 1‖ * ‖s‖ * (C / (1 - θ)) := by ring
  rw [h1]
  exact add_le_add le_rfl h2

/-! ## 2. The sharpest unconditional rate: qualitative PIT only -/

/-- **Qualitative ψ-rate (Phase 221):** PIT (`ψ_K(x)/x → 1`) is exactly
`ψ_K(x) − x = o(x)`. This is the best rate tree inputs give for any `K`
(including `M4 ℓ k`, via `primeIdealTheoremHyp_all220`): there is **no**
`O(x/(log x)²)` rate in tree for `ζ_K`, at any level, fixed or growing. -/
theorem psiK_sub_isLittleO221 (hPIT : PrimeIdealTheoremHyp K) :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : ℕ => psiK K x - (x : ℝ)) (fun x : ℕ => (x : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hPIT) c hc
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with x hx
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hdist := hN x hxN
  rw [Real.dist_eq] at hdist
  have heq : psiK K x - (x : ℝ) = (psiK K x / (x : ℝ) - 1) * (x : ℝ) := by
    field_simp
  rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos hxpos, Real.norm_eq_abs,
    abs_of_pos hxpos]
  exact mul_le_mul_of_nonneg_right hdist.le hxpos.le

/-- **PIT does not imply a rate (Phase 221):** restatement of
`not_rate_of_tendsto220` (`Phase220SmallL.lean:591`) in the form relevant
here: the bare Tendsto content of `PrimeIdealTheoremHyp` cannot yield
`|ψ_K(x) − x| ≤ C·x/(log x)²` for any field — the counterexample sequence
`a n = n + n/(log n + 1)` satisfies the Tendsto shape and violates every
such bound. A Newman-type theorem for `ζ_K` (R1–R3) is genuinely required. -/
theorem pit_not_imply_psiRate221 :
    ¬ ∀ a : ℕ → ℝ, Filter.Tendsto (fun n => a n / (n : ℝ))
        Filter.atTop (nhds 1) →
      ∃ C X₀ : ℕ, ∀ n ≥ X₀,
        |a n - (n : ℝ)| ≤ (C : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2 :=
  not_rate_of_tendsto220

/-- Qualitative rate for the `a = 4` Kummer fields (Phase 221). -/
theorem psiK_M4_sub_isLittleO221 {ℓ : ℕ} (k : ℤ) :
    Asymptotics.IsLittleO Filter.atTop
      (fun x : ℕ => psiK (M4 ℓ k) x - (x : ℝ)) (fun x : ℕ => (x : ℝ)) :=
  psiK_sub_isLittleO221 (M4 ℓ k) (primeIdealTheoremHyp_M4_220 k)

/-! ## 3. From a ψ-deviation to a `thetaSplitK` deviation (Phase 45 isolation) -/

/-- **Generic assembly (Phase 221):** for Galois `K`, a ψ-deviation bound
`|ψ_K(x) − x| ≤ E` gives
`|thetaSplitK K x − x/d_K| ≤ E/d_K + (2√x + #ram)·log x`,
by splitting `θ − x/d = (ψ−x)/d − (ψ − dθ)/d` and applying
`psiK_decomp_bound` (`Phase45Isolation.lean:437`). The `E/d` term is where a
Newman rate enters; the isolation error is unconditional. -/
theorem thetaSplitK_dev_le_of_psi221 [IsGalois ℚ K] {x : ℕ} (hx : 1 ≤ x)
    {E : ℝ} (hE : |psiK K x - (x : ℝ)| ≤ E) :
    |thetaSplitK K x - (x : ℝ) / (Module.finrank ℚ K : ℝ)| ≤
      E / (Module.finrank ℚ K : ℝ) +
        (2 * (Nat.sqrt x : ℝ) + ((ramifiedPrimes K).card : ℝ)) *
          Real.log (x : ℝ) := by
  set d : ℝ := (Module.finrank ℚ K : ℝ) with hddef
  have hdpos : (0 : ℝ) < d := by
    rw [hddef]
    exact_mod_cast Module.finrank_pos
  have hdne : d ≠ 0 := hdpos.ne'
  have hdec := psiK_decomp_bound K hx
  rw [← hddef] at hdec
  have heq : thetaSplitK K x - (x : ℝ) / d
      = (psiK K x - (x : ℝ)) / d - (psiK K x - d * thetaSplitK K x) / d := by
    field_simp
    ring
  rw [heq]
  refine le_trans (abs_sub _ _) ?_
  have h1 : |(psiK K x - (x : ℝ)) / d| ≤ E / d := by
    rw [abs_div, abs_of_pos hdpos]
    exact div_le_div_of_nonneg_right hE hdpos.le
  have h2 : |(psiK K x - d * thetaSplitK K x) / d|
      ≤ (2 * d * (Nat.sqrt x : ℝ) + d * ((ramifiedPrimes K).card : ℝ)) *
          Real.log (x : ℝ) / d := by
    rw [abs_div, abs_of_pos hdpos]
    exact div_le_div_of_nonneg_right hdec hdpos.le
  refine (add_le_add h1 h2).trans ?_
  have h3 : (2 * d * (Nat.sqrt x : ℝ) + d * ((ramifiedPrimes K).card : ℝ)) *
        Real.log (x : ℝ) / d
      = (2 * (Nat.sqrt x : ℝ) + ((ramifiedPrimes K).card : ℝ)) *
          Real.log (x : ℝ) := by
    field_simp
  rw [h3]

/-! ## 4. Absorption lemmas (eventually, along `ℕ`) -/

/-- `1 ≤ log X` for `X ≥ 3` (Phase 221). -/
theorem one_le_log_nat221 {X : ℕ} (hX : 3 ≤ X) : (1 : ℝ) ≤ Real.log (X : ℝ) := by
  refine (Real.le_log_iff_exp_le (by exact_mod_cast (by omega : 0 < X))).mpr ?_
  refine le_trans Real.exp_one_lt_three.le ?_
  exact_mod_cast hX

/-- `(Nat.sqrt X : ℝ) ≤ Real.sqrt X` (Phase 221). -/
theorem natCast_sqrt_le221 (X : ℕ) :
    ((Nat.sqrt X : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) := by
  apply Real.le_sqrt_of_sq_le
  have h : (Nat.sqrt X) ^ 2 ≤ X := Nat.sqrt_le' X
  exact_mod_cast h

/-- **Sqrt absorption (Phase 221):** eventually
`2·√X·log X ≤ X / ((log X)^A · (log X)²)` for `A < 1/4` (in fact any fixed
`A ≤ 1` works here; the `A < 1/4` constraint bites in the ramified term).
Via `(log X)^4/√X = 16·(log √X)^4/√X → 0`
(`Real.isLittleO_pow_log_id_atTop`, `n = 4`). -/
theorem eventually_two_sqrt_mul_log_le221 {A : ℝ} (hA : A < 1 / 4) :
    ∀ᶠ X : ℕ in Filter.atTop,
      2 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) ≤
        (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
  have hlim : Filter.Tendsto
      (fun X : ℕ => 32 * ((Real.log (Real.sqrt (X : ℝ))) ^ 4 /
        Real.sqrt (X : ℝ))) Filter.atTop (nhds 0) := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 4)).comp_tendsto
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have h2 := h.tendsto_div_nhds_zero.const_mul 32
    simpa [Function.comp_def] using h2
  have htend : Filter.Tendsto
      (fun X : ℕ => (2 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ)) /
        ((X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2)))
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop 1] with X hX
      exact div_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (Real.log_nonneg (by exact_mod_cast hX)))
        (div_nonneg (Nat.cast_nonneg X)
          (mul_nonneg
            (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hX)) A)
            (pow_nonneg (Real.log_nonneg (by exact_mod_cast hX)) 2)))
    · filter_upwards [Filter.eventually_ge_atTop 3] with X hX
      have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      have hL1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX
      have hLpos : (0 : ℝ) < Real.log (X : ℝ) := zero_lt_one.trans_le hL1
      have hA1 : (Real.log (X : ℝ)) ^ A ≤ Real.log (X : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : A ≤ 1)
        rwa [Real.rpow_one] at h
      have hsqrtX : (0 : ℝ) < Real.sqrt (X : ℝ) := Real.sqrt_pos.mpr hXpos
      have heq : (2 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ)) /
            ((X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2))
          = 2 * (Nat.sqrt X : ℝ) * ((Real.log (X : ℝ)) ^ A *
              (Real.log (X : ℝ)) ^ 3) / (X : ℝ) := by
        field_simp
      rw [heq]
      have hstep1 : 2 * (Nat.sqrt X : ℝ) * ((Real.log (X : ℝ)) ^ A *
            (Real.log (X : ℝ)) ^ 3) / (X : ℝ)
          ≤ 2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 4 / (X : ℝ) := by
        apply div_le_div_of_nonneg_right _ hXpos.le
        have hs := natCast_sqrt_le221 X
        have hpow : ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 3)
            ≤ (Real.log (X : ℝ)) ^ 4 := by
          have h := mul_le_mul_of_nonneg_right hA1
            (pow_nonneg hLpos.le 3)
          refine h.trans (le_of_eq ?_)
          ring
        exact mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num)) hpow
          (mul_nonneg (Real.rpow_nonneg hLpos.le A) (pow_nonneg hLpos.le 3))
          (by positivity)
      refine hstep1.trans (le_of_eq ?_)
      have hlogsqrt : Real.log (X : ℝ) = 2 * Real.log (Real.sqrt (X : ℝ)) := by
        rw [Real.log_sqrt hXpos.le]
        ring
      have h4 : (2 * Real.log (Real.sqrt (X : ℝ))) ^ 4
          = 16 * (Real.log (Real.sqrt (X : ℝ))) ^ 4 := by ring
      rw [hlogsqrt, h4]
      calc 2 * Real.sqrt (X : ℝ) * (16 * (Real.log (Real.sqrt (X : ℝ))) ^ 4) /
              (X : ℝ)
          = 32 * (Real.log (Real.sqrt (X : ℝ))) ^ 4 *
              (Real.sqrt (X : ℝ) / (X : ℝ)) := by ring
        _ = 32 * (Real.log (Real.sqrt (X : ℝ))) ^ 4 *
              (Real.sqrt (X : ℝ))⁻¹ := by rw [Real.sqrt_div_self]
        _ = 32 * ((Real.log (Real.sqrt (X : ℝ))) ^ 4 /
              Real.sqrt (X : ℝ)) := by rw [div_eq_mul_inv]; ring
  have hlt : ∀ᶠ X : ℕ in Filter.atTop,
      (2 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ)) /
        ((X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2)) < 1 :=
    (tendsto_order.1 htend).2 1 one_pos
  filter_upwards [hlt, Filter.eventually_ge_atTop 3] with X hXlt hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hL1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX
  have hdenpos : (0 : ℝ) < (X : ℝ) / ((Real.log (X : ℝ)) ^ A *
      (Real.log (X : ℝ)) ^ 2) :=
    div_pos hXpos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hL1) A)
      (pow_pos (zero_lt_one.trans_le hL1) 2))
  exact (div_lt_one hdenpos).mp hXlt |>.le

/-- **Ramified absorption (Phase 221):** eventually
`(log X)^{4A}·log X ≤ X / ((log X)^A · (log X)²)` for `A < 1/4`. The
`A < 1/4` is used through `5A + 3 < 5` (so `(log X)^{5A+3} ≤ (log X)^5`)
and `(log X)^5 = o(X)` (`Real.isLittleO_pow_log_id_atTop`, `n = 5`). -/
theorem eventually_rpow_mul_log_le221 {A : ℝ} (hA0 : 0 < A) (hA : A < 1 / 4) :
    ∀ᶠ X : ℕ in Filter.atTop,
      (Real.log (X : ℝ)) ^ (4 * A) * Real.log (X : ℝ) ≤
        (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
  have hlt5 : ∀ᶠ X : ℕ in Filter.atTop,
      (Real.log (X : ℝ)) ^ 5 < (X : ℝ) := by
    have h := (Real.isLittleO_pow_log_id_atTop (n := 5)).comp_tendsto
      tendsto_natCast_atTop_atTop
    have htend : Filter.Tendsto
        (fun X : ℕ => (Real.log (X : ℝ)) ^ 5 / (X : ℝ))
        Filter.atTop (nhds 0) := by
      simpa [Function.comp_def] using h.tendsto_div_nhds_zero
    filter_upwards [(tendsto_order.1 htend).2 1 one_pos,
      Filter.eventually_ge_atTop 1] with X hX1 hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    exact (div_lt_one hXpos).mp hX1
  filter_upwards [hlt5, Filter.eventually_ge_atTop 3] with X hX5 hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hL1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := zero_lt_one.trans_le hL1
  have hdenpos : (0 : ℝ) < (Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos hLpos A) (pow_pos hLpos 2)
  rw [le_div_iff₀ hdenpos]
  have heq : ((Real.log (X : ℝ)) ^ (4 * A) * Real.log (X : ℝ)) *
        ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2)
      = (Real.log (X : ℝ)) ^ (5 * A + 3) := by
    have e1 : Real.log (X : ℝ) = (Real.log (X : ℝ)) ^ (1 : ℝ) :=
      (Real.rpow_one _).symm
    have e2 : (Real.log (X : ℝ)) ^ 2 = (Real.log (X : ℝ)) ^ ((2 : ℕ) : ℝ) :=
      (Real.rpow_natCast _ _).symm
    have e3 : ((Real.log (X : ℝ)) ^ (4 * A) * (Real.log (X : ℝ)) ^ A)
        = (Real.log (X : ℝ)) ^ (5 * A) := by
      rw [← Real.rpow_add hLpos]
      congr 1
      ring
    calc ((Real.log (X : ℝ)) ^ (4 * A) * Real.log (X : ℝ)) *
          ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2)
        = ((Real.log (X : ℝ)) ^ (4 * A) * (Real.log (X : ℝ)) ^ A) *
            (Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 2) := by ring
      _ = (Real.log (X : ℝ)) ^ (5 * A) * (Real.log (X : ℝ)) ^ 3 := by
          rw [e3]
          congr 1
          ring
      _ = (Real.log (X : ℝ)) ^ (5 * A + 3) := by
          have e3' : (Real.log (X : ℝ)) ^ 3
              = (Real.log (X : ℝ)) ^ (((3 : ℕ)) : ℝ) :=
            (Real.rpow_natCast _ _).symm
          rw [e3', ← Real.rpow_add hLpos]
          congr 1
  rw [heq]
  refine le_trans ?_ hX5.le
  have hle : (Real.log (X : ℝ)) ^ (5 * A + 3)
      ≤ (Real.log (X : ℝ)) ^ (((5 : ℕ)) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; linarith)
  rwa [Real.rpow_natCast] at hle

/-! ## 5. The conditional Newman hypothesis and assembly (Tier B) -/

/-- **Dedekind Newman–Zagier hypothesis (Phase 221; OPEN, named).** The two
uniform inputs a quantitative Newman argument for `ζ_{M4_ℓ}` would have to
deliver, with constants independent of `ℓ` and `X`:
(1) a uniform ψ-rate with an explicit `ℓ²` prefactor (R1; the `ℓ²` is
absorbed by `d_{M4_ℓ} ≥ ℓ(ℓ−1)` in the assembly), and
(2) the ramified divisor bound `#(ramifiedPrimes (M4 ℓ k)) ≤ ℓ⁴` (R4).
The `ζ_K`-level inputs behind (1) — per-field upper bound on `Re=1`
(proved in §1 with constant `C_K·d_K`) and a quantitative lower bound
(R3, absent) — are *not* assumed here; this hypothesis is the packaged
ψ-level output. It is **not** claimed to hold in tree. -/
def DedekindNZHyp221 (k : ℤ) (_hk : k ≠ 0) (A : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
    (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
    |psiK (M4 ℓ k) X - (X : ℝ)| ≤ C * (ℓ : ℝ) ^ 2 * (X : ℝ) /
        (Real.log (X : ℝ)) ^ 3 ∧
      ((ramifiedPrimes (M4 ℓ k)).card : ℝ) ≤ (ℓ : ℝ) ^ 4

set_option linter.style.haveILetI false in
/-- **Per-level conditional θ deviation (Phase 221, Tier B):**
`DedekindNZHyp221` ⟹ for prime `ℓ ≥ 3` with `ℓ ≤ (log X)^A` (`0 < A < 1/4`),
`|thetaSplitK (M4 ℓ k) X − X/[M4_ℓ:ℚ]| ≤ C₁·X/((log X)^A·(log X)²)`
eventually. Assembly: §3 generic isolation bound + `ℓ²/d ≤ 3/2` from
`le_finrank_M4` + §4 absorptions. The conclusion is the weighted split count
`thetaSplitK`; the unweighted card form needs R5 and is not claimed. -/
theorem thetaSplitK_M4_dev_le_of_dedekindNZ221 {k : ℤ} (hk : k ≠ 0)
    {A : ℝ} (hA0 : 0 < A) (hA : A < 1 / 4)
    (hNZ : DedekindNZHyp221 k hk A) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
      |thetaSplitK (M4 ℓ k) X -
          (X : ℝ) / (Module.finrank ℚ (M4 ℓ k) : ℝ)| ≤
        C₁ * (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
  obtain ⟨C, hC, XNZ, hNZ'⟩ := hNZ
  have hsqrt_ev := eventually_two_sqrt_mul_log_le221 hA
  have hram_ev := eventually_rpow_mul_log_le221 hA0 hA
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.1 hsqrt_ev
  obtain ⟨X₂, hX₂⟩ := Filter.eventually_atTop.1 hram_ev
  refine ⟨(3 / 2) * C + 2, by positivity, max (max XNZ (max X₁ X₂)) 3,
    fun X hX ℓ hℓ h3 hℓA => ?_⟩
  have hXNZ : XNZ ≤ X := by omega
  have hX1 : X₁ ≤ X := by omega
  have hX2 : X₂ ≤ X := by omega
  have hX3 : 3 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hL1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := zero_lt_one.trans_le hL1
  haveI : IsGalois ℚ (M4 ℓ k) := isGalois_M4 hℓ hk
  obtain ⟨hpsi, hram⟩ := hNZ' X hXNZ ℓ hℓ h3 hℓA
  have hx1 : 1 ≤ X := by omega
  have hgen := thetaSplitK_dev_le_of_psi221 (M4 ℓ k) hx1 hpsi
  refine hgen.trans ?_
  -- `E/d ≤ (3/2)·C·X/(log X)³` from `d ≥ ℓ(ℓ−1)`
  have hdpos : (0 : ℝ) < (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
    exact_mod_cast Module.finrank_pos
  have hdge : (ℓ : ℝ) * ((ℓ : ℝ) - 1) ≤ (Module.finrank ℚ (M4 ℓ k) : ℝ) := by
    have h := le_finrank_M4 hℓ h3 hk
    have hcast : ((ℓ * (ℓ - 1) : ℕ) : ℝ) ≤
        (Module.finrank ℚ (M4 ℓ k) : ℝ) := by exact_mod_cast h
    have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ℓ)
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one] at hcast
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
  have hℓ3R : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast h3
  have hl2d : (ℓ : ℝ) ^ 2 / (Module.finrank ℚ (M4 ℓ k) : ℝ) ≤ 3 / 2 := by
    rw [div_le_iff₀ hdpos]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdge (by norm_num : (0:ℝ) ≤ 3 / 2))
    nlinarith [hℓR, hℓ3R]
  have hEd : (C * (ℓ : ℝ) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 3) /
        (Module.finrank ℚ (M4 ℓ k) : ℝ)
      ≤ (3 / 2) * C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by
    have heq : (C * (ℓ : ℝ) ^ 2 * (X : ℝ) / (Real.log (X : ℝ)) ^ 3) /
          (Module.finrank ℚ (M4 ℓ k) : ℝ)
        = C * ((ℓ : ℝ) ^ 2 / (Module.finrank ℚ (M4 ℓ k) : ℝ)) *
            ((X : ℝ) / (Real.log (X : ℝ)) ^ 3) := by ring
    rw [heq]
    have hnn1 : (0 : ℝ) ≤ C := hC
    have hnn2 : (0 : ℝ) ≤ (X : ℝ) / (Real.log (X : ℝ)) ^ 3 :=
      div_nonneg hXpos.le (pow_nonneg hLpos.le 3)
    have hmul := mul_le_mul_of_nonneg_right hl2d hnn2
    calc C * ((ℓ : ℝ) ^ 2 / (Module.finrank ℚ (M4 ℓ k) : ℝ)) *
            ((X : ℝ) / (Real.log (X : ℝ)) ^ 3)
        = C * (((ℓ : ℝ) ^ 2 / (Module.finrank ℚ (M4 ℓ k) : ℝ)) *
            ((X : ℝ) / (Real.log (X : ℝ)) ^ 3)) := by ring
      _ ≤ C * ((3 / 2) * ((X : ℝ) / (Real.log (X : ℝ)) ^ 3)) :=
          mul_le_mul_of_nonneg_left hmul hnn1
      _ = (3 / 2) * C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 := by ring
  have hpsi_part : (3 / 2) * C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3
      ≤ (3 / 2) * C * (X : ℝ) /
          ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) _ _
    · exact mul_pos (Real.rpow_pos_of_pos hLpos A) (pow_pos hLpos 2)
    · have hA1 : (Real.log (X : ℝ)) ^ A ≤ Real.log (X : ℝ) := by
        have h := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith : A ≤ 1)
        rwa [Real.rpow_one] at h
      calc (Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2
          ≤ Real.log (X : ℝ) * (Real.log (X : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hA1 (pow_nonneg hLpos.le 2)
        _ = (Real.log (X : ℝ)) ^ 3 := by ring
  -- isolation error parts
  have hsqrt_part : 2 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ)
      ≤ (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := hX₁ X hX1
  have hram_part : ((ramifiedPrimes (M4 ℓ k)).card : ℝ) * Real.log (X : ℝ)
      ≤ (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
    have hℓ4 : (ℓ : ℝ) ^ 4 ≤ (Real.log (X : ℝ)) ^ (4 * A) := by
      have h := pow_le_pow_left₀ hℓR.le hℓA 4
      refine h.trans (le_of_eq ?_)
      rw [← Real.rpow_natCast ((Real.log (X : ℝ)) ^ A) 4,
        ← Real.rpow_mul hLpos.le]
      congr 1
      push_cast
      ring
    have hmul : ((ramifiedPrimes (M4 ℓ k)).card : ℝ) * Real.log (X : ℝ)
        ≤ (Real.log (X : ℝ)) ^ (4 * A) * Real.log (X : ℝ) :=
      mul_le_mul_of_nonneg_right (le_trans hram hℓ4) hLpos.le
    exact hmul.trans (hX₂ X hX2)
  have hdecomp : (2 * (Nat.sqrt X : ℝ) + ((ramifiedPrimes (M4 ℓ k)).card : ℝ)) *
        Real.log (X : ℝ)
      ≤ 2 * ((X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2)) := by
    rw [add_mul]
    have h2sqrt : 2 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ)
        ≤ (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) :=
      (by linarith [hsqrt_part] : 2 * (Nat.sqrt X : ℝ) * Real.log (X : ℝ) ≤ _)
    linarith [h2sqrt, hram_part]
  refine (add_le_add hEd hdecomp).trans ?_
  have hsum : (3 / 2) * C * (X : ℝ) / (Real.log (X : ℝ)) ^ 3 +
        2 * ((X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2))
      ≤ ((3 / 2) * C + 2) * (X : ℝ) /
          ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
    have h1 := hpsi_part
    have h2 : (2 : ℝ) * ((X : ℝ) / ((Real.log (X : ℝ)) ^ A *
        (Real.log (X : ℝ)) ^ 2))
        = 2 * (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
      ring
    rw [h2] at *
    have e : ((3 / 2) * C + 2) * (X : ℝ) /
          ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2)
        = (3 / 2) * C * (X : ℝ) /
            ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) +
          2 * (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
      ring
    rw [e]
    exact add_le_add h1 le_rfl
  exact hsum

/-- **Summed small-ℓ conditional deviation (Phase 221, Tier B):**
`DedekindNZHyp221` ⟹ the `thetaSplitK`-deviation summed over prime levels
`ℓ ≤ (log X)^A` in `levelRange169 X` is `O(X/(log X)²)`. This is the
`M4`-weighted analogue of the small tranche `KummerSmallHyp220`; it is
**not** `KummerCharRemainder172` (norm sums of `S_j`, §2/header item 2 of
Phase 220) and its card form needs R5. The `#levels ≤ (log X)^A + 1 ≤
2(log X)^A` bound is what forces the per-level gain of `(log X)^{-A}` in
`thetaSplitK_M4_dev_le_of_dedekindNZ221`. -/
theorem sum_thetaSplitK_M4_dev_le_of_dedekindNZ221 {k : ℤ} (hk : k ≠ 0)
    {A : ℝ} (hA0 : 0 < A) (hA : A < 1 / 4)
    (hNZ : DedekindNZHyp221 k hk A) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      (∑ ℓ ∈ (levelRange169 X).filter
          (fun ℓ : ℕ => (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ A),
        |thetaSplitK (M4 ℓ k) X -
            (X : ℝ) / (Module.finrank ℚ (M4 ℓ k) : ℝ)|) ≤
        C₂ * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
  obtain ⟨C₁, hC₁, X₁, hper⟩ := thetaSplitK_M4_dev_le_of_dedekindNZ221 hk hA0 hA hNZ
  refine ⟨2 * C₁, by positivity, max X₁ 3, fun X hX => ?_⟩
  have hX1 : X₁ ≤ X := by omega
  have hX3 : 3 ≤ X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hL1 : (1 : ℝ) ≤ Real.log (X : ℝ) := one_le_log_nat221 hX3
  have hLpos : (0 : ℝ) < Real.log (X : ℝ) := zero_lt_one.trans_le hL1
  have hrpow1 : (1 : ℝ) ≤ (Real.log (X : ℝ)) ^ A :=
    Real.one_le_rpow hL1 hA0.le
  have hrpowpos : (0 : ℝ) < (Real.log (X : ℝ)) ^ A := Real.rpow_pos_of_pos hLpos A
  set S := (levelRange169 X).filter (fun ℓ : ℕ => (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ A)
    with hSdef
  have hper' : ∀ ℓ ∈ S,
      |thetaSplitK (M4 ℓ k) X - (X : ℝ) / (Module.finrank ℚ (M4 ℓ k) : ℝ)|
        ≤ C₁ * (X : ℝ) / ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2) := by
    intro ℓ hℓS
    have hℓmem := Finset.mem_filter.mp hℓS
    have hℓrange := (mem_levelRange169).mp hℓmem.1
    exact hper X hX1 ℓ hℓrange.2.2.1 hℓrange.1 hℓmem.2
  have hcard : ((S.card : ℝ)) ≤ 2 * (Real.log (X : ℝ)) ^ A := by
    have hsub : S ⊆ Finset.range (⌊(Real.log (X : ℝ)) ^ A⌋₊ + 1) := by
      intro ℓ hℓS
      have hℓmem := Finset.mem_filter.mp hℓS
      rw [Finset.mem_range]
      have hle : ℓ ≤ ⌊(Real.log (X : ℝ)) ^ A⌋₊ :=
        Nat.le_floor hℓmem.2
      omega
    have hcardle : S.card ≤ ⌊(Real.log (X : ℝ)) ^ A⌋₊ + 1 := by
      refine le_trans (Finset.card_le_card hsub) ?_
      rw [Finset.card_range]
    have hfloor : ((⌊(Real.log (X : ℝ)) ^ A⌋₊ : ℝ)) ≤ (Real.log (X : ℝ)) ^ A :=
      Nat.floor_le hrpowpos.le
    have hcast : ((S.card : ℝ)) ≤ ((⌊(Real.log (X : ℝ)) ^ A⌋₊ + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcardle
    push_cast at hcast
    linarith [hfloor, hrpow1]
  calc (∑ ℓ ∈ S, |thetaSplitK (M4 ℓ k) X -
            (X : ℝ) / (Module.finrank ℚ (M4 ℓ k) : ℝ)|)
      ≤ ∑ _ℓ ∈ S, (C₁ * (X : ℝ) / ((Real.log (X : ℝ)) ^ A *
          (Real.log (X : ℝ)) ^ 2)) :=
        Finset.sum_le_sum hper'
    _ = (S.card : ℝ) * (C₁ * (X : ℝ) / ((Real.log (X : ℝ)) ^ A *
          (Real.log (X : ℝ)) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (Real.log (X : ℝ)) ^ A) * (C₁ * (X : ℝ) /
          ((Real.log (X : ℝ)) ^ A * (Real.log (X : ℝ)) ^ 2)) := by
        apply mul_le_mul_of_nonneg_right hcard
        exact div_nonneg (mul_nonneg hC₁ hXpos.le) (by positivity)
    _ = (2 * C₁) * (X : ℝ) / (Real.log (X : ℝ)) ^ 2 := by
        field_simp

end ProofGen.Erdos479
