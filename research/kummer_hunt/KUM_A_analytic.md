# KUM_A — Analytic hunt for the Kummer remainder `KummerCharRemainder172`

**Lens:** analytic number theory. **Scope read:**
`ProofGen/Erdos479/AGENTS.md`, `erdos-479-research/STATUS.md` (to Phase 219),
`research/breakthrough/IDEA_A_analytic.md` (Ideas 1–10, esp. Idea 9 on this
target), `research/wall1_leads/LEADS_OBSTRUCTIONS.md` (L2, L3, L14, L15),
`research/wall1_leads/LEADS_STRUCTURAL.md` (L11, L14),
`research/phase169/*.md`, `research/phase170/*.md`, and the Lean files
`Phase169AvgCheb.lean`, `Phase170NotAvgCheb.lean`, `Phase172RemainderSplit.lean`,
`Phase183APDevSmall.lean`, `Phase219APDevSmall.lean`, `Phase219LogPrincipal.lean`,
`Phase219SectorSplit.lean`, `Phase45Isolation.lean`, `Phase78Nonvanishing.lean`,
`Phase79Continuation.lean`, `Phase90IdealCounting.lean`,
`Phase95SubfieldBridge.lean`, `Phase133Hilbert.lean:3006`
(`largeSieve_prim_sharp`), plus Mathlib `HeckeLFunction.lean` /
`DedekindZeta.lean` (existence checks below). No Lean file was edited; this is
a research map, not a proof claim. Computational suggestions are labelled
evidence-only.

## 0. The target, exactly, and its scale

`levelRange169 X` (`Phase169AvgCheb.lean:686`) is the primes
`3 ≤ ℓ ≤ √X·log X`. For such `ℓ`, `apFinset169 X ℓ E` is the primes
`p ≤ X`, `p ∉ E`, `2ℓ ∣ p−1`; `kummerCharSum169 X ℓ a E j`
(`Phase169AvgCheb.lean:330`) is `S_j = Σ_{p∈AP} z_p^j` with
`z_p = powResidueVal169 p ℓ a`. The target (`Phase172RemainderSplit.lean:133,160`):

```
kummerDev172 X ℓ k =
  (2ℓ)⁻¹ Σ_{j≠0,ℓ} ‖S_j^{(a=4)}‖  +  (2ℓ)⁻¹ Σ_{j≠0} ‖S_j^{(a=k)}‖
KummerCharRemainder172 k :  Σ_{ℓ∈levelRange169 X} kummerDev172 X ℓ k ≤ C·X/(log X)²
```

Scale audit (write `N_ℓ = #AP ≈ X/((ℓ−1)·log X)`):

| bound | per-ℓ `kummerDev` | summed over `ℓ ≤ √X log X` | verdict |
|---|---|---|---|
| trivial `‖S_j‖ ≤ N_ℓ` | `≤ N_ℓ` | `≈ X·loglog X/log X` | too big by `(log X)(loglog X)` |
| random-phase model `‖S_j‖ ≈ √N_ℓ` | `≈ √(X/(ℓ log X))` | `≈ X^{3/4}/log X` | true with slack `X^{1/4}/log X`; dominated by **large** ℓ |
| per-ℓ GRH `‖S_j‖ ≪ √X·ℓ·log ℓ` (log conductor of `ℚ(ζ_{2ℓ},a^{1/2ℓ})` is `~ℓ log ℓ`, degree `~ℓ²`) | `≪ √X·ℓ·log ℓ` | `≫ X` | works only for `ℓ ≤ (log X)^A` |

So the target is plausible **for a canonical choice of the phases `z_p`**, needs
averaging over `ℓ` (not per-ℓ GRH), and the large-ℓ end is where the mass is.
Two structural facts drive everything below:

1. **The phases are not canonical.** `powResidueVal169` (`Phase169AvgCheb.lean:279`)
   is `Classical.choose` of an existence proof; the only available properties
   are `powResidueVal169_spec` (`:282`): `z^{2ℓ}=1`, `z=1 ↔ a^{(p−1)/2ℓ}=1`,
   `a=4 ⇒ z^ℓ=1`. Changing the generator of `(ZMod p)ˣ` per `p` multiplies the
   discrete log by a unit mod `2ℓ`, i.e. replaces `z_p` by a per-`p` Galois
   conjugate. The **signed** sum `(2ℓ)⁻¹Σ_j S_j` is choice-independent (it is
   the split count, `elemCard_filter_cast169`), but `Σ_j‖S_j‖` is not.
   Idea 1 turns this into a proved obstruction and a restatement.
2. **Qualitative PIT for every fixed field is now in-tree.** Phase 90
   (`idealCountingHyp_proved`, `Phase90IdealCounting.lean:363`, θ = 1−1/d) +
   Phase 79 (`primeIdealTheoremHyp_of_idealCountingHyp`, `:473`) give
   `PrimeIdealTheoremHyp K` for **every** number field `K`, and Phase 45
   (`tendsto_split_density`, `Phase45Isolation.lean:836`) turns PIT + Galois
   into split-prime density `1/[K:ℚ]`. IDEA_A (written pre-219) did not have
   this assembly. Idea 2 exploits it at `ℓ=3` immediately.

Dead ends **not** re-proposed: direct `largeSieve_prim_sharp` on `S_j`
(`p`-dependent coefficients, Phase 169 blocker; LEADS L14 on `conductorCoeff168`);
mod-9/fixed-modulus cubic decomposition (LEADS L15, proved impossible);
second moment `Σ|S_j|²` *including* `j=0` (main term `N_ℓ²`, IDEA_A Idea 9);
per-ℓ GRH summed over the full range (scale table above); CS repair at
SecondMoment strength (Phases 167–168); `Phase141` package (vacuous).

---

## Idea 1 — Normalisation audit: the norm-sum target is choice-dependent; restate signed

**(1) Title.** `KummerCharRemainder172` as stated quantifies over an arbitrary
per-`p` trivialisation of `μ_{2ℓ}((ZMod p)ˣ)`; an adversarial admissible choice
violates it already at `ℓ=3`. Restate with the signed (choice-independent)
Kummer deviation, which is what downstream actually consumes.

**(2) Description.** Define the adversarial admissible value, for prime `ℓ ≥ 3`:
`z'(p,ℓ,a) = 1` if `a^{(p−1)/2ℓ}=1` in `ZMod p`, else `exp(2πi/ℓ)` if `a=4`,
else `exp(2πi/(2ℓ))`. It satisfies every clause of `powResidueVal169_spec`
(with `ℓ` prime `≥3`). At `ℓ=3`, `a=4`: `z' ∈ {1,ω}`, `ω=e^{2πi/3}`, so with
`x = #{p∈AP : residue}`, `y = #AP−x`, `S_1 = x+yω`, `‖S_1‖² = x²−xy+y² ≥ (x+y)²/4`
(since `xy ≤ (x+y)²/4`), i.e. `‖S_1‖ ≥ #AP/2`; likewise `S_2`, and `S_4=S_1`,
`S_5=S_2` (as `z³=1`). Hence the `a=4` part of `kummerDev` at `ℓ=3` is `≥ #AP/3`.
By Phase 170's unconditional `apFinset169_three_card_lower170`
(`Phase170NotAvgCheb.lean:350`, `#AP ≥ (49/100)X/log X` eventually, `k≠0`), the
single `ℓ=3` term is `≥ c·X/log X`, contradicting `≤ C·X/(log X)²` for any fixed
`C`. So there **exists** an admissible choice function refuting the bound.
Honest limit: this does not disprove the bound for the specific
`Classical.choose` term — whose value is opaque — but it proves the bound
**cannot be proved from `powResidueVal169_spec` alone** (every lemma about
`powResidueVal169` in-tree uses only the spec), and the cyclic-group
trivialisation has the same per-`p` ambiguity mathematically: reciprocity
canonically trivialises `μ_ℓ` over **prime ideals** of `ℚ(ζ_ℓ)`, not over
rational primes `p` (choosing one `𝔭|p` per `p` is exactly the ambiguity).

Fix: define the signed deviation
`kummerSignedDev172 X ℓ k = ‖(2ℓ)⁻¹ Σ_{j≠0,ℓ} S_j^{(4)}‖ + ‖(2ℓ)⁻¹ Σ_{j≠0} S_j^{(k)}‖`
(norm of the sum, not sum of norms). By `elemCard_filter_cast169` applied to any
admissible `z`, each signed sum equals a rational split-count deviation
(`|splitNonexc − APcount/ℓ|` resp. `|splitNonexc − APcount/(2ℓ)|`), hence is
choice-independent. The Phase 169 deviation proof
(`abs_deviation_le169`, `Phase169AvgCheb.lean:560`) goes through verbatim with
`‖(2ℓ)⁻¹Σ S_j‖` in place of `(2ℓ)⁻¹Σ‖S_j‖` (its `hterm2` becomes an equality),
giving `CorrectedAveragedChebotarev169` from `APDevSmallHyp172` + signed
remainder, with the Phase 172 master unchanged downstream.

**(3) Why new.** Phases 169–172 never audit the choice-dependence of
`powResidueVal169`; LEADS L3 notes `S_{j+ℓ}=S_j` symmetries and that the
*signed* sum for `a=4` is `ℓ·N₁−N`, but does not observe that the **norm sum in
the named hypothesis varies with the choice**, nor give the `ℓ=3` adversarial
lower bound. IDEA_A Idea 9 proposes attacking the norm sum as stated.

**(4) Expected impact.** Statement-integrity gate for the whole Kummer wall:
without it, analytic work may target an unprovable (from spec) statement.
The signed restatement is strictly weaker, choice-independent, and sufficient
for `UBAveragedHypFour` via Phase 171/172. All ideas below target the signed
deviation. Also immediately simplifies `a=4`: signed deviation at `ℓ` is
`|N_{split,ℓ} − N_{AP,ℓ}/ℓ|` (split primes of `M4 ℓ k`), a Chebotarev count.

**(5) Effort.** **S** for the adversarial obstruction (one `ℓ=3` term +
Phase 170 AP lower bound); **S** for the signed restatement + assembly
(refactor Phase 169's `elemSplit_*`/`abs_deviation_le169` to an arbitrary
admissible `z`).

**(6) Exact next Lean step.** New file
`ProofGen/Erdos479/Phase220KummerNorm.lean`, importing `Phase172RemainderSplit`,
`Phase170NotAvgCheb`:

```lean
noncomputable def kummerDevZ172 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (k : ℤ) : ℝ := ...
  -- Phase172 kummerDev172 with powResidueVal169 replaced by z

theorem exists_admissible_not_kummerBound220 {k : ℤ} (hk : k ≠ 0) :
    ∃ z : ℕ → ℕ → ℤ → ℂ,
      (∀ p ℓ a, ℓ.Prime → 3 ≤ ℓ → p.Prime → 2*ℓ ∣ p-1 → (a : ZMod p) ≠ 0 →
        z p ℓ a ^ (2*ℓ) = 1 ∧ (z p ℓ a = 1 ↔ (a : ZMod p)^((p-1)/(2*ℓ)) = 1)
          ∧ (a = 4 → z p ℓ a ^ ℓ = 1)) ∧
      ¬ ∃ C X₀, 0 < C ∧ ∀ X ≥ X₀,
        (∑ ℓ ∈ levelRange169 X, kummerDevZ172 z X ℓ k) ≤ C * X / (Real.log X)^2
  -- ℓ=3 term: Finset.single_le_sum + apFinset169_three_card_lower170
  -- + ‖x + y*ω‖² = x²−xy+y² ≥ (x+y)²/4

noncomputable def kummerSignedDev172 (X ℓ : ℕ) (k : ℤ) : ℝ :=
  ‖((2*ℓ : ℂ))⁻¹ * ∑ j ∈ ((Finset.range (2*ℓ)).erase 0).erase ℓ,
      kummerCharSum169 X ℓ 4 (E4' ℓ k) j‖
  + ‖((2*ℓ : ℂ))⁻¹ * ∑ j ∈ (Finset.range (2*ℓ)).erase 0,
      kummerCharSum169 X ℓ k (Ek' ℓ k) j‖

def KummerSignedRemainder172 (k : ℤ) : Prop :=
  ∃ C, 0 < C ∧ ∃ X₀, ∀ X ≥ X₀,
    (∑ ℓ ∈ levelRange169 X, kummerSignedDev172 X ℓ k) ≤ C * X / (Real.log X)^2

theorem corrected169_of_APDevSmall_signed220 {k : ℤ} (hk : k ≠ 0)
    (hAP : APDevSmallHyp172 k) (hS : KummerSignedRemainder172 k) :
    CorrectedAveragedChebotarev169 k
  -- Phase169 abs_deviation_le169 with hterm2 as equality; Phase172 tailAPDev172_le
```

Files to read first: `Phase169AvgCheb.lean:155–330` (choice + spec),
`:555–680` (deviation bound to refactor), `Phase172RemainderSplit.lean:129–163`,
`Phase170NotAvgCheb.lean:350–461`.

---

## Idea 2 — Fixed-ℓ signed deviation is already qualitative Chebotarev: PIT∀K + isolation at ℓ=3

**(1) Title.** For each **fixed** prime `ℓ`, the signed Kummer deviation is
`o(X/log X)`, unconditionally, by assembling Phase 90 counting → Phase 79 PIT →
Phase 45 isolation for `K = M4 ℓ k` (resp. `Mk ℓ k`), plus the exact degree.
At `ℓ=3` this discharges the `Re`-form of `CubicCharSumSmall170` and proves
`¬AveragedChebotarevHypFour k` (`k≠0`) with no cubic reciprocity.

**(2) Description.** `M4 3 k = ℚ(ζ₆, 4^{1/6}) = ℚ(ω, ∛2)` is Galois over `ℚ`
(`isGalois_M4`, `Phase95SubfieldBridge.lean:454`), a number field for all `ℓ,k`
(`numberField_M4_all:101`), of exact degree `6`: `≥6` is `le_finrank_M4:267`
(`ℓ(ℓ−1)`), and `≤6` from the tower `ℚ ⊆ ℚ(ζ₆) ⊆ M4` with
`[ℚ(ζ₆):ℚ]=2` and generator `β=α²`, `β³=4` over `ℚ(ζ₆)` (degree `≤3`).
PIT for `M4 3 k` is unconditional:
`primeIdealTheoremHyp_of_idealCountingHyp` (`Phase79Continuation.lean:473`)
with `θ = 1−(finrank)⁻¹ < 1` from `idealCountingHyp_proved`
(`Phase90IdealCounting.lean:363`) — the generic-`K` scheme of
`forall_primeIdealTheoremHyp_KMN_proved219` (`Phase219SectorSplit.lean:115`),
instantiated at `K := M4 3 k`. Phase 45 isolation
(`tendsto_split_density`, `Phase45Isolation.lean:836`, needs `[IsGalois ℚ K]`)
then gives `#splitPrimesLe (M4 3 k) X / π(X) → 1/6`.

Convert to `S_1`: for `a=4`, `z_p³=1` and `|z_p|=1`, so `S_4=S_1`, `S_5=S_2=conj S_1`
(LEADS L2), and `elemSplit_M4_three170` (`Phase170NotAvgCheb.lean:389`) gives, in
real form, `splitNonexc = APcount/3 + (2/3)·Re S_1`. Phase 170 gives
`APcount ~ X/(2 log X)` (`tendsto_apFinset169_three170:277`) and
`splitcount ~ π(X)/6 ~ X/(6 log X)`; the exception correction is `≤2`. Hence
`Re S_1 = o(X/log X)`, in particular `|Re S_1| ≤ X/(100 log X)` eventually.
Feeding this into the Phase 170 reduction (`splitM4_three_ge170:406` needs only
the real-part form — cf. LEADS L2) yields `ℓ3SplitLowerHyp170 k`, hence
`¬AveragedChebotarevHypFour k` for all `k≠0`
(`not_AveragedChebotarevHypFour_of_ℓ3SplitLowerHyp170:153`), **unconditionally**.

Same assembly at any fixed prime `ℓ ≥ 3`: exact degree `ℓ(ℓ−1)` for `M4`
(upper bound: tower `ℚ(ζ_{2ℓ})` degree `ℓ−1`, `β=α²`, `β^ℓ=4`), PIT, isolation
⇒ signed deviation `|splitπ_ℓ − APπ_ℓ/ℓ| = o(X/log X)` per fixed `ℓ` (for `Mk`,
degree from the Phase 73 arithmetic-complete formula, cases on `k`).

**(3) Why new.** Phase 170 records cubic equidistribution as blocked on missing
cubic reciprocity/Chebotarev; IDEA_A Idea 9 proposes ℓ=3 only as a
GRH-conditional template. The post-219 PIT∀K assembly (Phase 90 proved counting
only reached KMN fields in the `forall_..._KMN` packaging; Phase 45 isolation
was stated conditional on PIT) makes fixed-field Chebotarev available now.
No reciprocity is needed because `ψ_K ~ x` plus the elementary fiber bound
`psiK_decomp_bound` (`Phase45Isolation.lean:437`) already isolates split primes.

**(4) Expected impact.** Immediate unconditional headline (`¬AC` for `k≠0`,
closing Phase 170 Tier C(ii) in `Re`-form) and the template for the small-ℓ
range of the signed remainder: fixed `ℓ` is qualitative; Idea 4 upgrades the
rate uniformly for `ℓ ≤ (log X)^A`. Also validates the signed restatement
(Idea 1) against a proved case.

**(5) Effort.** **S/M** (assembly of existing theorems + `finrank (M4 3 k) = 6`
upper bound + `Re`-form reduction; no new analysis).

**(6) Exact next Lean step.** New file
`ProofGen/Erdos479/Phase220FixedEll.lean`, importing `Phase45Isolation`,
`Phase79Continuation`, `Phase90IdealCounting`, `Phase95SubfieldBridge`,
`Phase170NotAvgCheb`:

```lean
theorem finrank_M4_three220 (k : ℤ) (hk : k ≠ 0) :
    Module.finrank ℚ (M4 3 k) = 6
  -- ≥: le_finrank_M4; ≤: tower via Fcyc 3 1 k (finrank 2) and β=α², β^3=4

theorem primeIdealTheoremHyp_M4_220 {ℓ : ℕ} (k : ℤ) :
    PrimeIdealTheoremHyp (M4 ℓ k) :=
  primeIdealTheoremHyp_of_idealCountingHyp (M4 ℓ k)
    (θ := 1 - ((Module.finrank ℚ (M4 ℓ k) : ℝ))⁻¹) (by ...) idealCountingHyp_proved

theorem tendsto_splitM4_density220 {k : ℤ} (hk : k ≠ 0) :
    Filter.Tendsto (fun X => ((splitPrimesLe (M4 3 k) X).card : ℝ)
        / (Nat.primeCounting X : ℝ)) Filter.atTop (𝓝 (1/6)) := by
  haveI : IsGalois ℚ (M4 3 k) := isGalois_M4 (by norm_num) hk
  simpa [finrank_M4_three220 k hk] using
    tendsto_split_density (M4 3 k) (primeIdealTheoremHyp_M4_220 k)

theorem reS1_three_isLittleO220 {k : ℤ} (hk : k ≠ 0) :
    Asymptotics.IsLittleO Filter.atTop
      (fun X => (kummerCharSum169 X 3 4 (E4' 3 k) 1).re)
      (fun X => (X : ℝ) / Real.log (X : ℝ))

theorem not_AveragedChebotarevHypFour220 {k : ℤ} (hk : k ≠ 0) :
    ¬ AveragedChebotarevHypFour k
  -- via ℓ3SplitLowerHyp170_of_reCubic (Phase170 coefficients 49/300−1/150)
```

Files to read first: `Phase45Isolation.lean:436–440,751,836`,
`Phase79Continuation.lean:470–476`, `Phase90IdealCounting.lean:358–374`,
`Phase95SubfieldBridge.lean:101,267,454`, `Phase219SectorSplit.lean:110–120`
(the PIT∀KMN instantiation pattern to copy for `M4`).

---

## Idea 3 — Dyadic assembly: CS reduction to a χ² second moment, and the tractable quadratic piece

**(1) Title.** Prove in Lean, once, that the signed remainder follows from
(i) a small-ℓ explicit bound (`ℓ ≤ Y₀`), (ii) a second-moment bound
`Σ_{ℓ>Y₀} χ²_ℓ ≪ X^{3/2}/(log X)^6` for the class-count χ² statistic, and
(iii) the `j=ℓ` quadratic piece for `Mk` separately by BV. This converts the
analytic problem into two precisely-scaled targets and bankable plumbing.

**(2) Description.** For a fixed admissible `z` and `a`, per ℓ define class
counts `N_v = #{p∈AP : z_p = v}`, `v ∈ μ_{2ℓ}`. Parseval over `j` is pure
finite Fourier on `Z/2ℓ` (choice-independent algebra):
`Σ_{j=0}^{2ℓ−1} ‖S_j‖² = 2ℓ·#{p,p' : z_p = z_{p'}}`, hence with
`χ²_ℓ(a) := (2ℓ)⁻¹Σ_{j≠0}‖S_j‖² = #{equal pairs} − N_ℓ²/(2ℓ)
= Σ_v (N_v − N_ℓ/(2ℓ))² ≥ 0`.
Cauchy–Schwarz over `j` (and, for the signed sum, `‖Σ_{rest} S_j‖ ≤ Σ_{rest}‖S_j‖`
is **not** needed — directly `‖(2ℓ)⁻¹Σ_{rest}S_j‖ ≤ ((2ℓ)⁻¹Σ_{j≠0}‖S_j‖²)^{1/2}`
by CS over the index set) gives, for both `a=4` and `a=k`,
`kummerSignedDev_ℓ ≤ √(χ²_ℓ(4)) + √(χ²_ℓ(k))`.
CS over `ℓ ∈ levelRange169 X` (`#levelRange ≤ 2√X log X`,
`card_levelRange169_le`, `Phase169AvgCheb.lean:760`) gives
`Σ_{ℓ>Y₀} kummerSignedDev_ℓ ≤ √(2√X log X · Σ_{ℓ>Y₀} (χ²_ℓ(4)+χ²_ℓ(k)))`.
So `Σ_{ℓ>Y₀} χ² ≪ X^{3/2}/(log X)^6` suffices for `Σ ≪ X/(log X)²`.
Random model: `χ²_ℓ ≈ N_ℓ ≈ X/(ℓ log X)`, sum `≈ X·loglog X/log X` — slack
`√X/(log X)^5`. The diagonal `p=p'` in `#{equal pairs}` contributes exactly
`Σ_ℓ N_ℓ`; subtracting the mean `N_ℓ²/(2ℓ)` is essential (including `j=0`
reintroduces the `X²/log²` main term that killed IDEA_A's second moment —
here it is removed algebraically before any pair counting).

Quadratic piece: in the `Mk` sum, `j=ℓ` is the order-2 term
`S_ℓ^{(k)} = Σ_p (k/p)_2`. Quadratic reciprocity (in Mathlib:
`legendreSym.quadratic_reciprocity`) makes `(k/·)` a fixed Dirichlet character
`ψ_k` mod `4|k|` on odd primes prime to `k`. So
`S_ℓ^{(k)} = Σ_{p≤X, p≡1(2ℓ)} ψ_k(p)`, a Dirichlet-character sum of modulus
`lcm(2ℓ,4|k|) ≍ ℓ|k|`. Split at `ℓ ≤ √X/(|k|(log X)³)`: there `BVChi166`
(Phase 166, via `primAbsSum166`, Phase 219's `BVLevelSum183_of_BVChi166`)
bounds the `ψ`-form; convert `π↔ψ` by integrating the BV bound in the argument
`t` (BV is quantified over all `t`, so no endpoint domination is needed — the
integral `∫₂^X (Σ_ℓ (2ℓ)⁻¹|ψ(t,χ_ℓ)|)/(t log²t) dt` with the `t`-dependent BV
range `ℓ ≤ √t/(log t)³`, plus a trivial piece for small `t` whose total is
borderline `X/(log X)²` and must be checked with constants). For
`ℓ > √X/(log X)³` the trivial bound `(2ℓ)⁻¹·#AP ≤ (2ℓ)⁻¹(X/(2ℓ)+1)`
(`apFinset169_card_le172`, `Phase172RemainderSplit.lean:339`) sums to
`≪ X/√X·(log X)³`-scale, negligible. This removes exactly one of the `2ℓ`
terms but is the only piece closable with in-tree BV machinery today.

**(3) Why new.** The χ²/Parseval identity with `j=0` removed *before* pair
counting, the CS-in-`ℓ` reduction with explicit target exponent
`X^{3/2}/(log X)^6`, and the isolation of the `Mk` quadratic term as a
fixed-modulus BV sum are not in-tree (IDEA_A Idea 9 records the unweighted
second moment failing on its off-diagonal main term; Phase 219's
`EndpointDomination219` blocker is sidestepped here by integrating BV in `t`
rather than dominating `primT219`).

**(4) Expected impact.** Assembly-ready decomposition
`KummerSignedRemainder172 ⟸ SmallEllExplicit(Y₀) + ChiSqSecondMoment(Y₀) + QuadPieceBV`,
each piece independently attackable (Ideas 4, 8, 3c). The quadratic piece also
proves the `gcd(j,2ℓ)=ℓ` stratum in the divergent `Mk` sum.

**(5) Effort.** **S/M** for Parseval/CS assembly (finite Fourier + `Finset`
Cauchy–Schwarz); **M** for the quadratic piece (BV integral in `t` is the
Phase 219 graded integral, here for one explicit character family).

**(6) Exact next Lean step.** New file
`ProofGen/Erdos479/Phase220ChiSq.lean`, importing `Phase169AvgCheb`,
`Phase172RemainderSplit`, `Phase166BV`, `Phase219APDevSmall`:

```lean
noncomputable def chiSq220 (z : ℕ → ℕ → ℤ → ℂ) (X ℓ : ℕ) (a : ℤ)
    (E : Finset ℕ) : ℝ :=
  ((apFinset169 X ℓ E).card : ℝ)⁻¹ ... -- or:
  (2*ℓ : ℝ)⁻¹ * ∑ j ∈ (Finset.range (2*ℓ)).erase 0,
    ‖∑ p ∈ apFinset169 X ℓ E, (z p ℓ a)^j‖^2

theorem parseval_chiSq220 ... :
    chiSq220 z X ℓ a E =
      (#{p ∈ AP × AP | z p = z p'} : ℝ) - (AP.card)^2/(2*ℓ)  -- via Σ_j (z_p/z_p')^j

theorem kummerSignedDev_le_sqrt_chiSq220 ... :
    kummerSignedDev172 X ℓ k ≤ Real.sqrt (chiSq220 _ X ℓ 4 (E4' ℓ k))
      + Real.sqrt (chiSq220 _ X ℓ k (Ek' ℓ k))

theorem quadPieceMk_le_BV220 ... :
    ∃ C, ∀ X, ∑ ℓ ∈ levelRange169 (X), (2*ℓ:ℝ)⁻¹ *
      ‖kummerCharSum169 X ℓ k (Ek' ℓ k) ℓ‖ ≤ C * X/(Real.log X)^2
    -- assuming BVChi166 2 C_BV; reciprocity to ψ_k mod 4|k|; integrate in t
```

Files to read first: `Phase169AvgCheb.lean:377–404` (indicator/expansion),
`Phase172RemainderSplit.lean:336–372` (trivial AP count),
`Phase219APDevSmall.lean:279–320` (BV level sum), `Phase176PiPsiConv.lean:503`
(`π↔ψ` conversion shape), Mathlib `legendreSym.quadratic_reciprocity`.

---

## Idea 4 — Small-ℓ quantitative rate: Newman–Zagier for Dedekind ζ_{K_ℓ}, uniform for ℓ ≤ (log X)^A

**(1) Title.** Upgrade Idea 2 from qualitative to
`ψ_K(x) = x + O(x·exp(−c_K·(log x)^{1/2}))` for `K = M4 ℓ k`, `Mk ℓ k` by a
quantitative Newman–Zagier argument using only in-tree inputs (continuation to
`Re > 1−1/d` from Phase 79, 3-4-1 nonvanishing/lower bound from Phase 78,
Gaussian Phragmén–Lindelöf from Phase 154), with constants tracked in `ℓ` so
the bound is uniform for `ℓ ≤ (log X)^A`, `A < 1/4`. Via Phase 45's
`psiK_decomp_bound` this gives signed deviation `≪ X/(log X)²` per small `ℓ`
with room to sum over `ℓ ≤ (log X)^A`.

**(2) Description.** For fixed `K`, `f_K(s) = ζ_K(s) − κ_K/(s−1)` is holomorphic
for `Re s > θ_K = 1−1/d_K` (Phase 79 extension, `zetaExtension`), with
`d_K = [K:ℚ] ~ ℓ²` for `M4/Mk`. Newman–Zagier needs: (i) `f_K` bounded on
`Re s = 1`, `|Im s| ≤ T`, by `M_K(T)`; (ii) a maximum-modulus interpolation.
Upper bound on `Re=1` from the integral representation
`ζ_K(s) = sκ/(s−1) + s∫₁^∞ E_K(x)x^{−s−1}dx` with `E_K(x) = O_K(x^{θ})`
(Phase 90 counting): `|ζ_K(1+it)| ≪_K (1+|t|)` (the integral converges at
`σ=1` since `θ<1`; the prefactor `|s|` gives the polynomial loss).
Lower bound `|ζ_K(1+it)| ≫_K (log(|t|+2))^{−B}` from Phase 78's product
inequality `ζ_K(σ)³|ζ_K(σ+it)|⁴|ζ_K(σ+2it)| ≥ 1` (`σ>1`, from
`three_four_one_term_nonneg`, `Phase78Nonvanishing.lean:114`, summed) with
`ζ_K(σ) ≤ C_K/(σ−1)` (integral representation + `A_K(x) ≤ C_K x`) and
`|ζ_K(σ+2it)| ≤ C_K|t|/(σ−1)` optimized at `σ−1 ≍ 1/log(|t|+2)` — polynomial
lower bound suffices for Newman with `T = exp(c√log x / loglog x)`-scale
choice, giving `ψ_K(x) − x = O_K(x·exp(−c_K(log x)^{1/2}/(loglog x)^{1/2}))`,
in particular `O_K(x/(log x)²)`. No Hadamard product and no functional equation
for `ζ_K` are needed (Mathlib has neither for Dedekind zeta — verified:
no `completedDedekindZeta`, no FE), which is exactly why Newman–Zagier beats
the Phase 219 transplant here (that transplant is ζ-only; its
`exists_sharpWidth173_unconditional219` is the template for the lower-bound
half, not an input).

Uniformity in `ℓ ≤ (log X)^A`: track
`log κ_K, log C_K ≪ d_K log ℓ ≪ ℓ² log ℓ` (residue class-number formula
`NumberField.dedekindZeta_residue`; `log|discr_{M4_ℓ}| ≪ ℓ²log ℓ` from
Phase 97's explicit conductors with prime factors `⊆ {2,ℓ}`), strip width
`1−θ_K = 1/d_K ≥ (log X)^{−2A}`, and `M_K(T)` polynomial losses
`exp(O(ℓ²log ℓ))`. Newman optimization at height `T` gives error
`X·exp(O(ℓ²log ℓ) − c·(log X)^{1/2}/(loglog X)^{1/2}·(log X)^{−2A}·...)`;
for `A < 1/4` the saving exponent `(log X)^{1/2−2A}` dominates both
`ℓ²log ℓ ≤ (log X)^{2A}loglog X` and the `≤ (log X)^A` number of levels, so
`Σ_{ℓ≤(log X)^A} signedDev_ℓ ≪ X/(log X)²`. Extraction:
`thetaSplit` from `psiK` by `psiK_decomp_bound` (refined ramified count:
primes dividing `discr_{M4}` are `⊆{2,ℓ}` by Phase 96, so the `n|D|` term there
is `O(n)`, not `O(|discr|)`), then `π_split` from `θ_split` by the Phase 175
Abel identity generalized from `thetaAP` to `thetaSplitK`.

**(3) Why new.** IDEA_A Idea 4 proposes Newman–Zagier for `ζ` (there superseded
by Phase 219); nobody has run it for `ζ_K`, `K=K_ℓ`, where it is the *only*
route avoiding a Dedekind-zeta Hadamard/FE theory that Mathlib lacks. The
uniformity bookkeeping (`A<1/4` from `d_K~ℓ²`, `θ_K=1−1/d_K`, `κ_K`) is new.

**(4) Expected impact.** The small-ℓ half of the signed remainder,
unconditionally, for `ℓ ≤ (log X)^A` (any fixed `A<1/4`; `A` can be taken
`=1/8` for margin). Also a quantitative PIT for all `K_{m,n}` at fixed levels,
strengthening Phase 219's qualitative PIT.

**(5) Effort.** **L** (Newman theorem for a general extension `f_K` + growth
bounds from the Phase 79 integral representation + uniformity in `K_ℓ`;
each ingredient exists for `ζ` — Phase 154 PL lemma, Phase 160 strip lower
bound pattern, Phase 163 Perron — but the `ζ_K` versions must be built).

**(6) Exact next Lean step.** New file
`ProofGen/Erdos479/Phase220NewmanK.lean`, importing `Phase79Continuation`,
`Phase78Nonvanishing`, `Phase90IdealCounting`, `Phase154SharpZFR`,
`Phase45Isolation`:

```lean
theorem psiK_dev_le_of_newman220 (K : Type*) [Field K] [NumberField K] :
    ∃ C X₀ : ℝ, 0 ≤ C ∧ ∀ x ≥ X₀,
      |psiK K ⌊x⌋₊ - x| ≤ C * x * Real.exp (-(Real.log x) ^ (1/2 : ℝ) / 2)
  -- via: upper bound |ζ_K(1+it)| ≪ (1+|t|) from zetaExtension integral rep;
  --      3-4-1 lower bound; norm_le_of_boundary_poly_gauss; Perron template

theorem psiK_dev_uniform_M4_220 {A : ℝ} (hA : A < 1/4) (k : ℤ) (hk : k ≠ 0) :
    ∃ C X₀, ∀ X ≥ X₀, ∀ ℓ : ℕ, ℓ.Prime → 3 ≤ ℓ →
      (ℓ : ℝ) ≤ (Real.log (X : ℝ)) ^ A →
      |psiK (M4 ℓ k) X - (X : ℝ)| ≤ C * X / (Real.log (X : ℝ))^2
  -- constants tracked via finrank = ℓ(ℓ-1), θ = 1 - 1/ℓ(ℓ-1),
  -- log|discr| ≪ ℓ² log ℓ (Phase97 explicit conductors)

theorem thetaSplit_dev_of_psiK220 ... :
    |thetaSplitK (M4 ℓ k) X - X/(ℓ*(ℓ-1))| ≤ ...
  -- psiK_decomp_bound with ramifiedPrimes.card ≤ 2 (Phase96)
```

Files to read first: `Phase79Continuation.lean:43–48,115–450` (extension +
growth), `Phase78Nonvanishing.lean:109–460` (3-4-1 summed form),
`Phase154SharpZFR.lean` (`norm_le_of_boundary_poly_gauss`),
`Phase160StripLower.lean` (ζ lower-bound pattern), `Phase97ExplicitConductor.lean`
(discr/conductor bounds), `Phase96Exceptions.lean` (discr prime-factor subsets).

---

## Idea 5 — Canonical Hecke formulation over F_ℓ = ℚ(ζ_{2ℓ}): one character per (ℓ,a), smaller conductor

**(1) Title.** Reformulate the signed deviation at level `ℓ` as a single Hecke
character sum `ψ_F(X, χ_{ℓ,a})` over `F_ℓ = ℚ(ζ_{2ℓ})`, where `χ_{ℓ,a}` is the
Kummer character (`χ(𝔭) = (a/𝔭)_ℓ` power-residue symbol) — canonical over
prime ideals, of analytic conductor `log cond ~ ℓ·log ℓ` (degree `ℓ−1`), beating
the Dedekind route's `ℓ²log ℓ`. This is the right object for medium `ℓ` and for
the density route (Idea 6).

**(2) Description.** For `𝔭` a prime ideal of `F_ℓ` of degree 1 over `p≡1(2ℓ)`,
`(a/𝔭)_ℓ ∈ μ_ℓ(F_ℓ)` is canonical (value `a^{(p−1)/ℓ} mod 𝔭`, a root of unity
in the abstract field `F_ℓ`, embedded in `ℂ` once via `ζ_ℓ ↦ e^{2πi/ℓ}`).
Summing over **all** `𝔭` (not one per rational `p`) removes the Idea 1 ambiguity:
`ψ_F(X,χ) := Σ_{N𝔞≤X} Λ_F(𝔞)χ(𝔞)`. Degree-1 orbit sum over `Gal(F_ℓ/ℚ)`:
for `α = χ(𝔭)`, `Σ_σ σ(α) = ℓ−1` if `α=1`, `-1` if `α≠1` (sum over primitive
roots), so the degree-1 part of `ψ_F(X,χ^j)` is `j`-independent:
`ψ_F^{deg1}(X,χ^j) = ℓ·(ψ_{split}^{Λ} − ψ_{AP}^{Λ}/ℓ)` (Λ-weighted signed
deviation). Inert (`f≥2`) and prime-power parts are supported on norms
`p^f ≤ X`, `p ≤ √X`; their orbit sums are Gauss periods
`Σ_{u∈U}α^u`, `|·| ≤ (1+√ℓ)/2·‖·‖` unless `α=1`, and `α=1` inert ideals are
counted by an AP condition `p ≡ −1 (mod ℓ)`-type at height `√X` (Chebyshev/
Brun–Titchmarsh at `√X`, not `X`). Hence
`|signedDev_ℓ^{ψ}| ≤ (|ψ_F(X,χ)| + O(ℓ√X·log X))/(ℓ)`-type extraction with the
inert error acceptable after `π↔ψ` division by `log X` **only if** the inert
orbit bound is proved with the Gauss-period saving (trivial `ℓ√X` loses a
`log X` after summing over `ℓ`, exactly the Phase 172 tail phenomenon).

Analytic input needed: continuation + zero-free region for `L_F(s,χ^j)`.
Route avoiding general Hecke theory: `∏_{j=0}^{ℓ−1} L_F(s,χ^j) = ζ_{K_ℓ}/ζ_{F_ℓ}`
with both Dedekind zetas continued to `Re > θ_{K_ℓ}` by Phase 79 counting, and
Galois conjugacy `σ_u(ψ_F(X,χ)) = ψ_F(X,χ^u)` + the `j`-independence above to
extract a single `χ` from the product (inert corrections are Dirichlet series
absolutely convergent for `Re > 1/2` over `F_ℓ`, since supported on `p^f`,
`f≥2`). ZFR: Phase 219's two-slot pattern (`K·log` principal part at `σ≥1` +
third slot) transplanted to `L_F(s,χ)` via `ζ_{K}/ζ_F` partial fractions —
width `c/log(cond_χ(|Im|+2))`, `log cond_χ ~ ℓ log ℓ`. Mathlib status (checked):
`NumberField.HeckeCharacter.LFunction` exists
(`Mathlib/NumberTheory/NumberField/HeckeLFunction.lean:125`) as an Euler-product
arithmetic function over idele-class characters, but with **no** continuation,
FE, or nonvanishing; constructing `χ_{ℓ,a}` as an idele-class character vs.
directly on ideals via `(a/𝔭)_ℓ` + reciprocity multiplicativity is a real
choice point (direct-on-ideals is probably cheaper in Lean).

**(3) Why new.** IDEA_A Idea 9 gestures at "Hecke L-functions over ℚ(ζ_{2ℓ})
with density in ℓ" but does not give the `j`-independence/orbit-sum extraction,
the inert Gauss-period issue, or the `ζ_K/ζ_F` continuation shortcut avoiding
individual Hecke continuation. The prompt's "fixed modulus `ℓ²`" over `ℚ` is
**false** in this generality (for `ℓ=3`, `a=2`: `p=7,43 ≡7 (mod 9)` with different
cubic residuacity, `Phase170NotAvgCheb.lean:493–504`; the Kummer extension is
nonabelian over `ℚ`), but over `F_ℓ` reciprocity does give a fixed ray modulus
`𝔪 = (a)·λ^{O(1)}` — the correct statement of that intuition.

**(4) Expected impact.** Medium-ℓ explicit formula with conductor
`exp(O(ℓ log ℓ))` (vs `exp(O(ℓ²log ℓ))` Dedekind): ZFR width
`1/(ℓ log ℓ)` permits `ℓ ≤ (log X)^A` for larger `A` (up to `<1/2` by the same
Newman bookkeeping, `<1` by explicit formula with `T=(log X)^B`), shrinking the
BDH range (Idea 8) from below. Also the natural home for `L(1,χ)` lower bounds
(Hoffstein–Ramakrishnan-type, `L(1,χ) ≫ (log cond)^{−A}`) needed to repel a
Siegel zero in the family.

**(5) Effort.** **L** (define `χ_{ℓ,a}` on ideals, prove multiplicativity via
power reciprocity in `ℚ(ζ_ℓ)` — absent from Mathlib beyond quadratic — or via
`HeckeCharacter` API; continuation via `ζ_K/ζ_F`; ZFR transplant).

**(6) Exact next Lean step.** New file
`ProofGen/Erdos479/Phase220HeckeChar.lean`, importing `Phase95SubfieldBridge`
(`Fcyc`, `M4`, `Mk`), `Phase79Continuation`, `Mathlib.NumberTheory.NumberField.HeckeLFunction`:

```lean
noncomputable def kummerHeckeChar220 (ℓ : ℕ) (a : ℤ) :
    (Ideal (𝓞 (Fcyc ℓ 1 a))) →+* ℂ  -- χ(𝔞) = (a/𝔞)_ℓ on ideals coprime to conductor
  -- or: NumberField.HeckeCharacter (𝓞 F) F with finite order ℓ, conductor ∣ (a)·λ^3

theorem psiF_chi_eq_signed220 (ℓ : ℕ) (hℓ : ℓ.Prime) (h3 : 3 ≤ ℓ) (a : ℤ) (X : ℕ) :
    |psiF220 X (kummerHeckeChar220 ℓ a) - 0| ≤
      ℓ * |thetaSplitK (M4 ℓ k) X - thetaAP X (2*ℓ) 1 / ℓ| + C * ℓ * Real.sqrt X * Real.log X
  -- degree-1 orbit sum = ℓ·1_split − 1; inert Gauss periods; prime powers O(√X log X)

theorem LFunction_chi_continuation220 ... :
  -- via ζ_{M4}/ζ_{Fcyc} (Phase79) + Galois conjugacy over j∈(Z/ℓ)ˣ
```

Files to read first: `Phase95SubfieldBridge.lean` (`Fcyc ℓ 1 k`, `Falpha`),
`Phase60Assembly.lean` (tower/splitting), Mathlib
`NumberTheory/NumberField/HeckeLFunction.lean:39–130` (what exists),
`Phase77WienerIkehara.lean` (`Λ_K`, `zetaKLogDerivHyp_proved` — template for
`Λ_F·χ`), `Phase195ZetaLogDeriv.lean` (partial-fraction pattern to transplant).

---

## Idea 6 — Averaged explicit formula over ℓ ≤ (log X)^A via log-free density (Gallagher/Turán)

**(1) Title.** For the family `{L_F(s,χ_{ℓ,a}) : ℓ prime ≤ Y=(log X)^A}`,
prove a log-free zero-density estimate
`Σ_{ℓ≤Y} Σ_j N_{ℓ,j}(σ,T) ≪ (CTY)^{c(1−σ)}·log(CTY)`-shape and sum the smoothed
explicit formula over `ℓ`, avoiding a per-character zero-free region (a Siegel
zero for one `ℓ` is absorbed by density + `L(1,χ)` lower bounds).

**(2) Description.** Smoothed ψ for `χ` over `F_ℓ`:
`Ψ(X,χ) = Σ_𝔭 Λ(𝔭)χ(𝔭)·X·e^{−(N𝔭/X)²}` has zero-sum `Σ_ρ X^ρ·Γ(ρ/2)/2`-type,
absolutely convergent (`Σ1/|ρ|² ≪ d·log cond`, Phase 189 pattern for `ζ_K`).
Split zeros at `β = 1−δ`: low part `≤ X^{1−δ}·Σ_{ℓ,j}Σ_ρ|ρ|^{−2}`;
high part `≤ X·Σ_{ℓ,j} N_{ℓ,j}(1−δ,T)·(log T)²/T²`-type after truncation at
`T`, tail `≪ X·(log cond)/T` per character. With `δ ≍ (loglog X)/(log X)`,
`T = (log X)^B`, `Y=(log X)^A`: low part needs `X^{−δ}·Y³·log ≪ 1/(log X)²`
(true since `δ·log X ≫ loglog X`); high part needs density
`Σ N(1−δ,T) ≪ Y²·(log X)^{B}`-scale, i.e. log-free density with conductor
exponent `c·δ·log(cond·T) ≤ c·δ·(Y log Y) ≪ 1` — satisfied for `A<1` **if** a
Gallagher-type proof goes through: mollifier mean value
`Σ_{ℓ≤Y}Σ_j ∫|Σ_{N𝔞≤N₀} Λ(𝔞)χ_{ℓ,j}(𝔞)N𝔞^{−it}|²dt` bounded by the large sieve
over `ℚ` applied to `Ind`-coefficients `B_ℓ(n)` (Idea 8's diagonal computation:
`Σ_{ℓ≤Y}|B_ℓ(n)|² ≪ Y²loglog X` for fixed `n`, using Gauss-period bounds
`|B_ℓ(p)| ≤ √ℓ·logℓ` for inert `p`, `≤ℓ` for split `p`), then Turán/Gallagher
power-sum extraction of zeros (Davenport Ch. 28 pattern; IDEA_A Idea 6 is the
Dirichlet analogue). Siegel zero: at most one primitive real `χ` in the family
can have `β₁ > 1−δ` (Deuring–Heilbronn repulsion for Hecke `L` over `F_ℓ` via
the `ζ_K/ζ_F` product), and `L(1,χ) ≫ (log cond)^{−A}` (Hoffstein–Ramakrishnan
for Hecke characters over cyclotomic fields; for `F_ℓ` this follows from
`ζ_{K_ℓ}` class-number lower bounds via `κ_{K_ℓ}` in `NumberField.dedekindZeta_residue`
+ `L(1,χ^j)` product formula) gives `β₁ ≤ 1 − c/log cond`, absorbed since
`log cond ≪ Y log Y ≪ (log X)^A`.

**(3) Why new.** IDEA_A Idea 6 is Gallagher density for **Dirichlet** `L` over
`ℚ` (for `BVChi166`); the Hecke family over varying `F_ℓ` with `Ind`-coefficients
`B_ℓ(n)` over `ℚ`, the `j`-independence collapsing `ℓ−1` twists to one signed
quantity (Idea 5), and the `L(1,χ)` bound via `κ_{K_ℓ}` are new. Honest limit:
if Idea 5's per-character ZFR transplant succeeds, density is unnecessary —
this is the insurance route when the Siegel zero / uniformity in `cond_χ`
blocks the transplant.

**(4) Expected impact.** Small-ℓ range up to `A<1` (vs Newman `A<1/4`), shrinking
the BDH window; also yields Siegel–Walfisz for `F_ℓ`-characters as a by-product.

**(5) Effort.** **L** (density machinery is a Phase-189-scale build, transplanted;
depends on Idea 5's `χ_{ℓ,a}` and `B_ℓ(n)` formalism).

**(6) Exact next Lean step.** New file
`ProofGen/Erdos479/Phase220HeckeDensity.lean`, importing `Phase220HeckeChar`
(Idea 5), `Phase133Hilbert` (`largeSieve_prim_sharp`), `Phase189ZeroSum`
(shell bookkeeping):

```lean
theorem logFreeDensity_hecke220 :
    ∃ c C : ℝ, 0 < c ∧ ∀ (σ T Y : ℝ), 1/2 ≤ σ → σ ≤ 1 → 3 ≤ T → 3 ≤ Y →
      (∑ ℓ ∈ (Finset.Icc 3 ⌊Y⌋₊).filter Nat.Prime,
        ∑ j ∈ Finset.Icc 1 (ℓ-1),
          (zeros220 ℓ j σ T).card)
        ≤ C * (Y * T) ^ (c * (1-σ)) * Real.log (Y*T+2) * Real.exp (C * Y * Real.log (Y+2) * (1-σ))
  -- pilot first for ζ (Phase189/195 transplant, cf. IDEA_A Idea 7), then Hecke

theorem psiF_chi_avg_le220 ... :
  -- smoothed explicit formula summed over ℓ ≤ (log X)^A, δ ≍ loglog/log, T=(log X)^B
```

Files to read first: `Phase189ZeroSum.lean`, `Phase195ZetaLogDeriv.lean`,
`Phase133Hilbert.lean:3006`, IDEA_A Ideas 6–7 (Dirichlet pilot to mirror).

---

## Idea 7 — Eisenstein pilot: cubic reciprocity in ℤ[ω] as the ℓ=3 template for reciprocity

**(1) Title.** Build cubic reciprocity for `ℤ[ω]` (`ω=e^{2πi/3}`) from scratch —
`ℤ[ω]` is Euclidean, primary elements, supplementary laws for `(2/π)_3`,
`(1−ω/π)_3` — and convert `S_j` at `ℓ=3` into a Hecke sum over `ℚ(ω)` of
conductor dividing `(6)`, as the concrete model for Idea 5's general `ℓ`.

**(2) Description.** For odd prime `ℓ=3`, `F=ℚ(ω)`, ring of integers
`≅ ℤ[ω]` = `𝓞 (CyclotomicField 3 ℚ)` in Mathlib (power basis `1,ζ₃`).
Primary `π` (`π ≡ 1 mod 3` in `ℤ[ω]`, i.e. mod `(1−ω)²`-ideal) above
`p ≡ 1 (mod 6)` is unique up to unit, and cubic reciprocity
`(α/π)_3 = (π/α)_3 · (supplementary factors in α,π mod 3)` for `α=2,4`
(since `4=2²`, `(4/π)_3=(2/π)_3²`) expresses `(4/π)_3` through `π mod 2` in
`ℤ[ω]/(2)` — a **fixed finite ray class** over `F`. Then
`ψ_F(X,χ)` for this fixed finite-order Hecke character over the fixed field
`ℚ(ω)` is a fixed-field character sum: continuation/nonvanishing via
`ζ_{ℚ(ω,∛2)}/ζ_{ℚ(ω)}` (both Dedekind, Phase 79), quantitative rate via
Idea 4's Newman machinery at the single field `K=ℚ(ω,∛2)` (degree 6,
`θ=5/6`) — no uniformity issue. This gives a quantitative
`|Re S_1| ≪ X/(log X)²`-scale (stronger than Phase 170's `1/25·X/log X` needed
for `CubicCharSumSmall170` in norm form — note: reciprocity route gives the
**canonical** `S_1` over ideals; relating it to `powResidueVal169`'s `S_1` is
exactly Idea 1's issue, but for the **signed** quantity both agree).

**(3) Why new.** Phase 170 proves no mod-9 decomposition exists and stops;
IDEA_A Idea 9 mentions `ℓ=3` GRH template but not Eisenstein reciprocity as a
formalizable finite build. The observation that Idea 2 already gives `ℓ=3`
qualitatively via PIT+isolation is new post-219 — reciprocity's remaining value
is as the **template** for general `ℓ` (Idea 5), where no fixed-field shortcut
exists. Ranked below Idea 2 for `ℓ=3` itself.

**(4) Expected impact.** Quantitative `ℓ=3` template + the first concrete
power-reciprocity formalization in-tree (general `ℓ` needs
`ℤ[ζ_ℓ]` Euclidean/UFD failure for `ℓ≥23` — reciprocity there is ideal-theoretic,
not elementwise; `ℓ=3,5,7,11,13,17,19` are norm-Euclidean/UFD cases).

**(5) Effort.** **M/L** (Eisenstein integers absent from Mathlib — grep verified
in Phase 170; build `ℤ[ω]` as `𝓞 (CyclotomicField 3 ℚ)` with norm, primary
normalization, cubic reciprocity for `α=2` only suffices for `a=4`).

**(6) Exact next Lean step.** New file
`ProofGen/Erdos479/Phase220Eisenstein.lean`:

```lean
theorem cubic_reciprocity_two220 {π : 𝓞 (CyclotomicField 3 ℚ)}
    (hπ : Ideal.IsPrime (Ideal.span {π}) ...) :
    (2 : 𝓞 _) ^ ((Ideal.absNorm (Ideal.span {π}) - 1)/3) ≡
      -- supplementary law: value determined by π mod 2
      ...
theorem S1_three_eq_psiF220 (X : ℕ) :
    (Σ p ∈ apFinset169 X 3 (E4' 3 k), (powResidueVal169 p 3 4) : ℂ) ...
  -- only in signed/Re form via Idea 1; canonical χ over ℚ(ω) conductor (6)
```

Files to read first: `Phase170NotAvgCheb.lean:491–506` (finite-modulus
impossibility to respect), Mathlib `CyclotomicField` ring-of-integers API,
`Phase95SubfieldBridge.lean` (`Fcyc 3 1 k` identification with `ℚ(ω)`).

---

## Idea 8 — Medium ℓ: BDH-type averaged second moment via Vaughan over ℚ for B_ℓ(n)

**(1) Title.** For `(log X)^A < ℓ ≤ √X/(log X)³`, target the averaged bound
`Σ_ℓ |ψ_F(X,χ_ℓ)|² ≪ X²/(log X)²` (random model `~ X^{3/2}log X`, slack
`√X/(log X)³`) via Vaughan's identity over `ℚ` for the `Ind`-coefficients
`B_ℓ(n)` of `-L'/L(s,Ind χ_ℓ)`, with Type-I/II sums averaged over `ℓ` by a
family large sieve. State it first as a named intermediate hypothesis and prove
the assembly (Idea 3), so the analytic content is isolated.

**(2) Description.** `B_ℓ(n)` is the Dirichlet series over `ℚ` of the induced
representation: multiplicative, `B_ℓ(p) = (log p)·Σ_{𝔭|p}χ(𝔭)` — `∈ {ℓ−1,−1}·log p`
for `p` split in `F_ℓ` (by `α=1` or not), Gauss-period-bounded
`≪ √ℓ·logℓ·log p` for inert `p` with `α≠1`, `≤ℓ·log p` if `α=1`.
`ψ_F(X,χ_ℓ) = Σ_{n≤X} B_ℓ(n) + O(√X log X)` (prime powers). Vaughan over `ℚ`
(Phase 135/148 machinery for `Λ`, transplanted to a general multiplicative
`B_ℓ` with `B_ℓ = Λ * μ`-type identity from `-L'/L` Euler factors) writes it as
Type-I (`d ≤ D`) + Type-II (`M,N ≥ X^{1/3}`-ish) bilinear forms in `B_ℓ(mn)`.
Averaging `|·|²` over `ℓ ≤ Y`:

- *Diagonal* `n=n'`: `Σ_{n≤X}Λ(n)²·Σ_{ℓ≤Y}|B_ℓ(n)|²/‖n‖²`-scale
  `≪ X log X · Y²loglog X` (using `Σ_{ℓ≤Y}|B_ℓ(p)|² ≪ Σ_{ℓ|p−1}ℓ² + Σ_{ℓ∤p−1}ℓ·(logℓ)²
  ≪ Y²loglog X + Y²`), which for `Y ≤ √X/(log X)³` is `≪ X²/(log X)²`. ✓
- *Off-diagonal* `n≠n'`: `Σ_ℓ B_ℓ(n)\overline{B_ℓ(n')}` — **the wall**. For fixed
  `n≠n'`, `B_ℓ(n)` as a function of `ℓ` is a product over prime factors of
  Gauss periods / split values in `ℚ(ζ_ℓ)`; there is no orthogonality in `ℓ`
  (characters live over different fields), and Murty's family large sieve
  requires conductor `≤ X^{2−ε}`, i.e. `exp(O(ℓ logℓ)) ≤ X²`, i.e.
  `ℓ ≤ (log X)^A` only. Trivial off-diagonal bound loses `√X` (this is exactly
  IDEA_A Idea 9's recorded failure, now with the `j=0`-removed normalization of
  Idea 3 which at least removes the `X²/log²` main term).

Honest assessment: medium `ℓ` is the genuine BDH wall (Bombieri–Davenport–Hooley
strength: averaged Chebotarev over Kummer fields of conductor `≫ X²`). The
deliverable of this idea is (a) the named intermediate hypothesis with exact
scaling, (b) Type-I range `d ≤ X^{1/3}` proved by the diagonal computation +
AP counting in `F_ℓ` (ray-class AP at height `X/d`, fixed modulus `(a)λ^m`
over `F_ℓ` — for each fixed `ℓ` this is Dirichlet/Hecke AP, uniform in
`ℓ ≤ √X/(log X)³` via BV over `F_ℓ`?? no — via `Ind` over `ℚ`: ray classes over
`F_ℓ` correspond to `B_ℓ` values already counted), (c) Type-II as the named gap.

**(3) Why new.** Phase 166's verdict "BV does not imply AveragedChebotarev"
concerns the AP half; IDEA_A Idea 9 names averaged explicit formula over `ℓ`
but not the Vaughan-over-`ℚ` for `B_ℓ(n)` diagonal computation showing the
diagonal fits with slack `√X/(log X)³`, nor the precise BDH hypothesis scaling
`Σ|ψ_F(X,χ_ℓ)|² ≪ X²/(log X)²`.

**(4) Expected impact.** Closes the middle range; combined with Ideas 4/6
(small) and 9 (large) this completes the signed remainder. Even partial
(Type-I proved, Type-II named) de-risks the assembly.

**(5) Effort.** **L** (research-level; Type-II / family orthogonality in `ℓ` is
open territory — Hooley-type results are the classical analogue and do not
exist in this exact form).

**(6) Exact next Lean step.** New file
`ProofGen/Erdos479/Phase220BDH.lean`, importing `Phase220HeckeChar` (Idea 5),
`Phase220ChiSq` (Idea 3), `Phase135BrunTitchmarsh`, `Phase148CentralTypeII`:

```lean
def KummerBDHHyp220 (k : ℤ) : Prop :=
  ∃ C X₀, 0 < C ∧ ∀ X ≥ X₀,
    (∑ ℓ ∈ (levelRange169 X).filter (fun ℓ =>
        (Real.log (X:ℝ))^(1/4:ℝ) < ℓ ∧ ℓ ≤ Real.sqrt (X:ℝ)/(Real.log (X:ℝ))^3),
      ‖psiF220 X (kummerHeckeChar220 ℓ 4)‖^2
      + ‖psiF220 X (kummerHeckeChar220 ℓ k)‖^2)
      ≤ C * (X:ℝ)^2 / (Real.log (X:ℝ))^2

theorem kummerSignedRemainder_of_BDH220 {k : ℤ} (hk : k ≠ 0)
    (hsmall : SmallEllExplicitHyp220 k)   -- Idea 4/6 output
    (hlarge : LargeEllHyp220 k)           -- Idea 9 output
    (hbdh : KummerBDHHyp220 k) :
    KummerSignedRemainder172 k
  -- Idea 3 CS assembly; dyadic split at (log X)^{1/4} and √X/(log X)^3

theorem typeI_BD220 ... :
  -- diagonal bound Σ_{ℓ≤Y} |Σ_{m≤M} B_ℓ(m) α_m|² ≪ (M log M)·Y²·loglog X
  -- for M ≤ X^{1/3}, via Σ_ℓ|B_ℓ(p)|² Gauss-period bound (new lemma)
```

Files to read first: `Phase135BrunTitchmarsh.lean` (Vaughan in-tree),
`Phase148CentralTypeII.lean:932` (`typeII_central_bound_of_mertens_input` shape),
`Phase166BV.lean` (verdict to respect), `Phase133Hilbert.lean:3006`.

---

## Idea 9 — Large ℓ > √X/(log X)³: Φ_d(4) counting gives X/log X — one log short, gap made precise

**(1) Title.** For `ℓ` in `(√X/(log X)³, √X·log X]`, bound split primes
elementarily: `p` split in `M4 ℓ` ⇒ `ord_p(4) ∣ 2m`, `m=(p−1)/(2ℓ) ≤ X/(2ℓ)`,
⇒ `p ∣ Φ_d(4)` for some `d ∣ 2m`. Summing `ω(Φ_d(4)) ≤ log₂Φ_d(4) ≪ φ(d)/log(d+1)`
over `d ≤ X/ℓ` and swapping sums gives `Σ_{ℓ>cut} splitπ_ℓ ≪ X/log X` —
exactly one `log X` short of the target. Formalize this bound and isolate the
missing log as a uniform Brun–Titchmarsh-type hypothesis for split primes.

**(2) Description.** Phase 129 already has: `ord_p(a)=d ⇒ p ∣ Φ_d(a)`, count
`≤ 3φ(d)` for `a=4` (`Phase129TailCount`, STATUS Phase 129). Refine
`ω(Φ_d(4))`: prime divisors `p ∣ Φ_d(4)`, `p ∤ d`, satisfy `ord_p(4)=d`, hence
`d ∣ p−1`, `p ≥ 2d+1`; and `Φ_d(4) = ∏_{(j,d)=1}|4−ζ_d^j| ≤ 5^{φ(d)}`
(Mathlib cyclotomic evaluation bound to prove: `|Φ_d(4)| ≤ (4+1)^{φ(d)}` via
`Polynomial.cyclotomic` roots). Hence
`#{p ≤ X : ord_p(4)=d} ≤ ω(Φ_d(4)) ≤ φ(d)·log5/log(2d+1) ≪ φ(d)/log(d+1)`
(and `p∣d` cases contribute `O(ω(d))`).
Dyadic in `ℓ`: for `ℓ ∈ (Y,2Y]`, split `p` has `ord_p(4) ≤ X/Y`, and at most
two (resp. one) primes `ℓ ∈ (Y,2Y]` divide `(p−1)/2` when `Y<√X` (resp. `Y≥√X`).
So `Σ_{ℓ∈(Y,2Y]} splitπ_ℓ ≤ 2·#{p≤X : ord_p(4) ≤ X/Y} ≤ 2Σ_{d≤X/Y} Cφ(d)/log(d+1)
≪ (X/Y)²/log(X/Y)`. Summing dyadically from `Y₀=√X/(log X)³` to `√X log X`:
dominated by smallest `Y`, giving `≪ X(log X)^6/log X`, capped by the trivial
`Σ_{ℓ>Y₀} splitπ_ℓ ≤ #{p≤X}·2 ≪ X/log X` (each `p` has `≤2` prime divisors
`ℓ>Y₀` of `(p−1)/2`). Both routes land at `X/log X`: **one log short**.
The missing `log X` is exactly a uniform upper bound
`splitπ_ℓ ≪ X/(ℓ²log X)·(log X)^{o(1)}` (Brun–Titchmarsh for the Kummer
condition, density `1/ℓ(ℓ−1)`), which summed over `ℓ>Y₀` converges.
Note the signed deviation needs `splitπ_ℓ + main_ℓ ≪ X/(ℓ²log X)`-summable;
`Σ_{ℓ>Y₀} main_ℓ = Σ X/(ℓ²log X)` is already negligible, so the gap is only
in the split-count upper bound.

**(3) Why new.** Phase 129's tail bound handles `ℓ > √X·log X` (outside
`levelRange169`) by `p ∣ Φ_d(4)` counting with `≤3φ(d)`; nobody has run the
refined `ω(Φ_d) ≪ φ(d)/log d` dyadic bound inside the range, nor identified
that it lands exactly one log short (the same `loglog`/`log` gap shape as the
AP tail in Phase 172, whose resolution was the `(log X)³` cut).

**(4) Expected impact.** Large-ℓ range reduced to one clean named hypothesis
(uniform BT for split primes in `M4/Mk`, equivalently
`LargeEllHyp220: Σ_{ℓ>√X/(logX)³} splitπ_ℓ(a) ≪ X/(log X)²`), plus an
unconditional `X/log X` partial bound that already improves the trivial
`X·loglog X/log X` by `loglog X`.

**(5) Effort.** **M** for the Φ_d dyadic bound formalization (cyclotomic
evaluation bound + Phase 129 counting + dyadic summation over `levelRange169`);
**L** for the BT gap itself (sieve upper bound for Frobenius conditions —
Murty-type Chebotarev BT requires conductor control `exp(O(ℓ²logℓ)) ≫ X²` here,
so this is genuinely hard; large sieve over `ℚ` for the condition
`ord_p(4) ∣ 2m_p` is the natural attempt).

**(6) Exact next Lean step.** New file
`ProofGen/Erdos479/Phase220LargeEll.lean`, importing `Phase129TailCount`,
`Phase172RemainderSplit`:

```lean
theorem omega_cyclotomic_four_le220 (d X : ℕ) :
    ((Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ∣ cyclotomic d ℤ |>.eval 4)).card
      ≤ C * (Nat.totient d : ℝ) / Real.log (d + 1)  -- + O(ω(d)) for p ∣ d
  -- ∏|4−e^{2πij/d}| ≤ 5^{φ(d)}; prime divisors ≥ 2d+1 or ∣ d

theorem sum_split_largeEll_le220 (k : ℤ) :
    ∑ ℓ ∈ (levelRange169 X).filter (fun ℓ => Real.sqrt X/(Real.log X)^3 < ℓ),
      (splitPrimesLe (M4 ℓ k) X).card ≤ C * X / Real.log X
  -- dyadic Φ_d bound; target strengthened to /(log X)^2 is LargeEllHyp220 (named)

def LargeEllHyp220 (k : ℤ) : Prop :=
  ∃ C X₀, ∀ X ≥ X₀, (∑ ℓ ∈ (levelRange169 X).filter
      (fun ℓ => ¬ ℓ ≤ levelCut172 X), kummerSignedDev172 X ℓ k) ≤ C * X/(Real.log X)^2
```

Files to read first: `Phase129TailCount.lean` (`ord_p(a)=d ⇒ p∣Φ_d(a)`),
`Phase172RemainderSplit.lean:451–638` (tailAPDev172 pattern to mirror),
Mathlib `Polynomial.cyclotomic` evaluation/norm bounds.

---

## Idea 10 — Census gate with canonical vs adversarial normalisation (evidence only)

**(1) Title.** Numerically compute `R(X) = (log X)²/X · Σ_ℓ kummerDev^{choice}_ℓ`
for three choices of `z_p` — least-primitive-root, adversarial (Idea 1), and
canonical-over-ideals via the `ℓ=3` Eisenstein symbol (Idea 7) — for
`k=6,10`, `X ≤ 10⁶–10⁷`, dyadic in `ℓ`, to (a) demonstrate normalisation
dependence at scale, (b) test the random-model prediction
`Σ ≈ X^{3/4}/log X` (i.e. `R(X) → 0` like `(log X)/X^{1/4}`) for the canonical
choice, (c) identify which dyadic `ℓ`-range dominates.

**(2) Description.** Python (evidence only, per project labelling): sieve primes
to `10⁷`; for each prime `ℓ ≤ √X·log X` and `p ≡ 1 (mod 2ℓ)`, compute
`z_p` three ways. Least-root: smallest primitive root `g_p` mod `p`
(deterministic but analytically meaningless — included to show what the
`Classical.choose` placeholder *cannot* be identified with). Adversarial:
Idea 1's `z'`. Canonical (`ℓ=3` only): factor `p` in `ℤ[ω]`
(`p = a²−ab+b²`, primary `π` with `Im>0` normalisation), compute
`(4/π)_3 ∈ {1,ω,ω²}` by cubic reciprocity (supplementary law mod 2).
Report per-dyadic-`ℓ` contributions to `Σ‖S_j‖` and to the signed deviation.
Expected: adversarial `R(X) ~ log X → ∞` (already at `ℓ=3`); canonical
`R(X) → 0`; least-root `R(X)` behaves randomly but with no theorem behind it.

**(3) Why new.** IDEA_A Idea 9 proposes a generic census; the three-way
normalisation comparison and the dyadic-dominance test against the
`X^{3/4}/log X` random model are new, and the adversarial column is the
numerical shadow of Idea 1's proved obstruction.

**(4) Expected impact.** Gate: if canonical `R(X)` does not decay, the signed
target itself may be false as scaled and the master must be restated (e.g.
`ℓ ≤ (log X)^A` cut + new tail) before any formalization. Cheap insurance.

**(5) Effort.** **S** (Python/sympy `ntheory`, one afternoon; `ℤ[ω]` arithmetic
by hand for `ℓ=3`).

**(6) Exact next Lean step.** (Evidence gate first; Lean follow-up is Idea 1.)
Record script + tables under `research/kummer_hunt/census/` (not Lean), then
formalize only the adversarial lower bound (Idea 1 theorem) — the census
decides whether the canonical signed target deserves Ideas 4–9.

---

## Best three

1. **Idea 1 (normalisation audit + signed restatement).** S effort, proved
   obstruction at `ℓ=3`, and it fixes the target for everything else. Without
   it, analytic work risks proving a statement that is false for admissible
   choices and unprovable from the only available spec. Do first, in parallel
   with Idea 10's census gate.
2. **Idea 2 (fixed-ℓ PIT + isolation assembly).** S/M effort, all pieces
   in-tree post-219, gives an unconditional headline now
   (`¬AveragedChebotarevHypFour k`, `k≠0`; qualitative signed deviation at every
   fixed `ℓ`) and the exact template (ψ_K extraction) that Idea 4 quantifies.
3. **Idea 4 + Idea 3 package (small-ℓ Newman–Zagier for ζ_{K_ℓ}, assembled via
   the χ²/CS dyadic decomposition).** Idea 3's assembly (S/M, exact scaling
   `Σχ² ≪ X^{3/2}/(log X)^6`, quadratic piece by BV) turns Idea 4's
   uniform-in-`ℓ≤(log X)^A` Newman rate into the small-ℓ half of the signed
   remainder; Ideas 5–6 (Hecke conductor improvement, density insurance) extend
   `A`, Idea 8 (BDH second moment) is the identified middle-range wall, and
   Idea 9 closes large `ℓ` modulo one named BT gap.

**Suggested sequencing:** Ideas 1 + 10 (gate, one small phase) → Idea 2
(`ℓ=3` + fixed-ℓ qualitative, immediate theorem) → Idea 3 assembly + quadratic
piece → Idea 4 Newman uniform small-ℓ → Ideas 5/6 (Hecke/density, extend `A`) →
Idea 9 large-ℓ Φ_d bound + named BT gap → Idea 8 BDH medium range (research
risk, gated by the `KummerBDHHyp220` statement). Idea 7 (Eisenstein) is the
concrete reciprocity template feeding Idea 5, scheduled before it.
