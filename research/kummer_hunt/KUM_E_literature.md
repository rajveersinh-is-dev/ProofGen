# KUM_E — Literature lens on the Kummer remainder `KummerCharRemainder172 k`

**Target (exact).** `KummerCharRemainder172 k`
(`ProofGen/Erdos479/Phase172RemainderSplit.lean:160-163`): with
`levelRange169 X = {ℓ prime : 3 ≤ ℓ ≤ √X·log X}`
(`Phase169AvgCheb.lean:686`, membership `:690-693`) and
`kummerDev172 X ℓ k = (2ℓ)⁻¹ Σ_{j∈((range 2ℓ)∖0∖ℓ)} ‖S_j(ℓ,4)‖ + (2ℓ)⁻¹ Σ_{j∈(range 2ℓ)∖0} ‖S_j(ℓ,k)‖`
(`Phase172RemainderSplit.lean:133-137`, where
`S_j(ℓ,a) = kummerCharSum169 X ℓ a E j = Σ_{p∈apFinset169 X ℓ E} (powResidueVal169 p ℓ a)^j`,
`Phase169AvgCheb.lean:330-331`, character value spec `:282-287`),
the claim is `Σ_{ℓ∈levelRange169 X} kummerDev172 X ℓ k ≤ C·X/(log X)²`
for some `C>0`, `X₀`, all `X ≥ X₀`. It is the Kummer half of
`KMNCharRemainder169` (`Phase169AvgCheb.lean:722-733`, split proved in
Phase 172, `kmnSummand172_eq`/`KMNCharRemainder169_of_APDev_Kummer172`),
consumed by the corrected terminal masters
(`Phase172RemainderSplit.lean:667-705`, `k=6,10` corollaries).

**Method / honesty.** Tags: **[F]** fetched this session (URL/arXiv id
given), **[T]** read in this tree, **[R]** recalled from memory —
**[R] items must be re-verified (exact hypotheses/exponents) before any
Lean use**. The `websearch` tool failed HTTP 402 on all queries (as in
`IDEA_E`). `tools.arxiv.search_papers` returned HTTP 429 (rate-limited)
on every query; direct `webfetch` of `export.arxiv.org/api/query` worked
for the first queries then also 429'd. What worked reliably: direct
`fetch` of `https://arxiv.org/abs/<id>` and of the arXiv API (compact
extracts; status 200). Negative results below are search results
(query + total hits recorded), not absence-of-knowledge claims.
Tree record read: `ProofGen/Erdos479/AGENTS.md`,
`research/phase169/*`, `research/phase170/*`,
`research/breakthrough/IDEA_E_literature.md` (prior literature lens on
Erdős 479 as a whole), `IDEA_A_analytic.md` Idea 9 (census/explicit-formula
gate for this remainder), `research/wall1_leads/LEADS_OBSTRUCTIONS.md`
L2/L3 (signed collapses at `ℓ=3` / `a=4`).

## 0. Quantitative framing (own computation, labelled as such)

Three benchmarks for `Σ_ℓ kummerDev172` (primes `ℓ ≤ Y:=√X·log X`,
`#AP_ℓ ≈ X/((ℓ−1)log X)` primes in the sum):

- **Trivial bound** (`|S_j| ≤ #AP_ℓ`): per level `≤ #AP_ℓ ≈ X/(ℓ log X)`,
  total `≈ X·(log log Y)/log X ≫ X/(log X)²`. Trivial counting is off by
  a factor `≈ (log X)(log log X)` — cancellation is genuinely needed at
  essentially every level.
- **Per-level GRH Chebotarev** (`|S_j| ≪ √X·log(analytic conductor)`):
  optimistic conductor log `~ ℓ·log ℓ` already gives
  `Σ_ℓ √X·ℓ·log ℓ ≫ X` (and with the degree-`ℓ` term `ℓ·log X` in the
  analytic conductor it is worse; cf. `IDEA_A` Idea 9). **Per-level GRH
  does not sum to the target.** Averaging over `ℓ` (BV-type mean value)
  is essential — this matches the tree's own verdict that Dirichlet BV
  does not imply the averaged Chebotarev statement
  (`Phase166BV.lean:130-159`).
- **Random model** (`|S_j| ~ √(#AP_ℓ)`): total
  `Σ_ℓ √(X/(ℓ log X)) ~ 2X^{3/4}/(log X)^{1/2} ≪ X/(log X)²`.
  So the statement is heuristically true with a large margin, but **no
  published theorem proves the norm-averaged bound at this range**
  (§1, §9). The gap between random-model truth and provable technology
  is the whole problem.

## (i) Literature findings

### 1. No published averaged-over-`ℓ` power-residue prime sum [F]
- Searches (arXiv API, this session): exact phrase `"averaged Chebotarev"`
  → **total 0**; `"zero density" + Kummer` → 1 hit, irrelevant
  (Erdős 684); `"least prime" + Chebotarev + Kummer` → **0**;
  `"Hecke character" + "sum over primes"` → **0**. The norm-averaged
  statement `Σ_{ℓ≤√X log X} Σ_j ‖S_j(ℓ)‖` has, as far as these searches
  reach, **no published counterpart**.
- Closest classical neighbour: **Hooley's GRH proof of Artin's conjecture**
  (1967) [R for year/details], in current form: Fan–Pollack,
  "Counting primes with a given primitive root, uniformly"
  (arXiv:2505.05601) [F abstract fetched]: Hooley 1967 shows Artin
  follows from GRH for Dedekind zetas of cyclotomic-Kummer fields;
  Fan–Pollack get uniformity for `x` larger than any power of `log|g|`.
  Järviniemi–Perucca, "Unified treatment of Artin-type problems"
  (arXiv:2202.11329) [F]: unified GRH framework for Artin-type problems.
  Pollack, "Bounded gaps between primes with a given primitive root"
  (arXiv:1404.4007) [F]: "inject Hooley's analysis into Maynard–Tao".
  **Crucial shape difference:** Hooley proves a *signed* Möbius-weighted
  count (`Σ_d μ(d)·π_{ℚ(ζ_d,g^{1/d})}(x)`, levels `d`, not just prime
  `ℓ`) under GRH per level **plus truncation of large levels** — he does
  *not* prove a norm-averaged bound over all levels. The tree's
  `KummerCharRemainder172` is norm-averaged; the literature-shaped
  statement is the signed one (Idea K2 below).
- Lenstra–Moree–Stevenhagen, "Character sums for primitive root densities"
  (arXiv:1112.4816, Math. Proc. Camb. Phil. Soc. 157 (2014) 489–511) [F
  abstract + journal ref fetched]: Artin density `∏δ_p` times an
  "entanglement" correction expressed as **character sums** over the
  splitting fields, with non-vanishing criteria. This is the published
  form of the tree's `DeltaBasePosFour`/`HrAll` finite side [T, per
  `IDEA_E` §5] and the template for converting Kummer conditions into
  character sums (Idea K3).

### 2. Power reciprocity dualizes `S_j`: from `p`-dependent to fixed-modulus [F]/[R]
Phase 169 pinpoints the blocker exactly: the `S_j` have "`p`-dependent
characters and coefficients depending on `(p,ℓ,a)` jointly … Without
general power reciprocity (absent) there is no dual fixed-modulus form"
(`Phase169AvgCheb.lean:123-133`) [T].
- Benli–Pollack, "Small prime `k`th power residues for `k=2,3,4`: A
  reciprocity laws approach" (arXiv:1711.01706) [F]: Nagell's theorem
  (prime cubic residue `q < 2p^{1/2}` for `p≡1 (3)`) via **cubic
  reciprocity**, extended to counts `> p^{ε/30}` of prime cubic residues
  `q < p^{1/2+ε}`; "character sum estimates play no role". The mechanism
  — reciprocity swaps the roles of the prime `p` (summation variable in
  `S_j`) and the fixed base `a` — is exactly the dualization the tree lacks.
- Relyea, "The Quadratic and Cubic Characters of 2" (arXiv:2410.21646)
  [F]: evaluates the cubic character of 2 via **Eisenstein integers +
  cubic reciprocity**. Directly relevant to the `a=4` sums at `ℓ=3`
  (`(4/p)_3 = (2/p)_3^2`): reciprocity expresses `(2/p)_3` through the
  prime `π ∈ ℤ[ω]` above `p` modulo a fixed ideal, turning `S_j(3,4)`
  into a Hecke-character sum over prime ideals in the **fixed** field
  `ℚ(ω)` (Idea K1).
- Hirakawa–Kashio–Sekigawa–Takada–Yamamoto, "A note on the second
  supplementary law of rational power residue symbols" (arXiv:2504.11666)
  [F]: general `q`-th power residue symbol `(a/p)_q` for `p≡1 (q)`,
  supplementary law for `(q/p)_q=1` in special form — evidence the
  general-`ℓ` reciprocity laws exist in usable form but with
  supplementary-factor technicalities.
- [R] General power reciprocity in `ℚ(ζ_ℓ)` (Ireland–Rosen, *A Classical
  Introduction to Modern Number Theory*, cubic/quintic chapters;
  Lemmermeyer, *Reciprocity Laws*): for `p≡1 (2ℓ)` splitting in
  `F_ℓ=ℚ(ζ_{2ℓ})`, `(a/p)_{2ℓ} = (𝔭/𝔞)_{2ℓ}·(supplementary)` where
  `𝔞=(a)` in `F_ℓ` and `𝔭|p`. **Exact statements must be verified
  before use.** If formalized, `S_j(ℓ,a)` becomes a Hecke character sum
  `Σ_{N𝔭≤X} χ_{ℓ,a}(𝔭)^j` over degree-1 prime ideals of the fixed
  (per-`ℓ`) field `F_ℓ`, conductor dividing a power of `(2ℓa)` — the
  shape that BV/large-sieve literature (§4–5) consumes. The catch: the
  base field `F_ℓ` has degree `ℓ−1 → ∞` with the level.

### 3. Fixed-field effective Chebotarev: powerful per level, uniformity is the issue [F]
- Grenié–Molteni, "An effective Chebotarev density theorem under GRH"
  (arXiv:1709.07609) [F]: effective Chebotarev for prime ideals with
  fixed Artin symbol under GRH for Dedekind zetas; error of
  `√x·log(disc·x)` type (exact form in `IDEA_E` §6 [T]; re-verify before use).
- Thorner–Zaman, "A unified and improved Chebotarev density theorem"
  (arXiv:1803.02823) [F]: **unconditional**, improves Lagarias–Odlyzko
  uniformly, log-power savings even with a Siegel zero, Chebotarev
  Brun–Titchmarsh analogue. For **fixed** `ℓ` this gives
  `|S_j(ℓ)| = o(X/log X)` in principle — the shape of
  `CubicCharSumSmall170` (`Phase170NotAvgCheb.lean:457-461`) at `ℓ=3`.
- Pierce–Turnage-Butterbaugh–Wood (arXiv:1709.09637) [F]: effective
  Chebotarev for Galois closures of "almost all" fields in a family,
  small primes `≪ disc^{o(1)}`, avoiding the exceptional zero, **without
  GRH** — via family zero-density. KMN fields `K_{m,n}` as `ℓ` varies
  are not a PTBW-admissible family as far as was found (no hit).
- **Uniformity arithmetic [own computation]:** unconditional Chebotarev
  error `x·exp(−c√log x·(log disc)^{-1}…)`-type savings beat any
  `(log X)^{-A}` once `√log X ≫ log disc(K_ℓ)`. Tree disc control:
  `primeFactors_discr_M4/Mk_subset` (Phase 96) and explicit conductors
  (Phase 97) [T, per `AGENTS.md`]. With `[K_ℓ:ℚ] ~ ℓ²`,
  `log disc ~ O(ℓ² log ℓ)` heuristically, so for
  `ℓ ≤ (log X)^A` (fixed `A`) the saving should dominate — this is the
  Siegel–Walfisz-range tranche of Idea K4. The paper computation
  (exact disc bound vs exact error term) has **not** been done; it is
  the gate.

### 4. Bombieri–Vinogradov over number fields / Chebotarev-twisted BV: fixed extension only [F]
- Thorner, "A variant of the Bombieri-Vinogradov theorem in short
  intervals with applications" (arXiv:1405.5486, Math. Proc. Cambridge
  Philos. Soc. 161 (2016) 53–63) [F]: BV generalized to a "non-abelian
  setting" — primes in APs **twisted by a splitting condition in a fixed
  Galois extension `L/K`**, short intervals, explicit level of
  distribution. Fixed `L`; our `L` varies with `ℓ`.
- Khale–O'Kuhn–Panidapu–Sun–Zhang, "A Bombieri-Vinogradov Theorem for
  primes in short intervals and small sectors" (arXiv:2008.09677) [F]:
  fixed finite Galois `K/ℚ`, prime ideals of norm in short intervals
  with Hecke-character sector conditions, well-distributed in APs
  (BV sense), extending Duke–Coleman. Hecke sector conditions are the
  closest published relative of "Kummer condition as a Hecke character"
  — but over a fixed field.
- Jiang–Lü–Thorner–Wang, "A Bombieri-Vinogradov theorem for higher rank
  groups" (arXiv:2104.02711) [F]: BV for Dirichlet coefficients at prime
  ideals of `L(s,π)` over a **fixed** number field `F`, quadratic Hecke
  twists `χ` in the `χ`-aspect; unconditional Siegel-type lower bounds
  for `|L(1,π⊗χ)|`. Fixed `F`, order-2 twists only.
- Musat, "Small Prime Gaps in Abelian Number Fields" (arXiv:1111.6692)
  [F]: primes splitting completely in an abelian field; conditional on
  Elliott–Halberstam (for ℚ) and unconditional results; quadratic-field
  case via BV for quadratic number fields. No "EH for algebraic number
  fields" theorem was found (search: 2 hits, this + a cyclotomic
  Euler–Kronecker note assuming EH) — **negative finding [F]**.
- Tree status: BV exists only over ℚ, Dirichlet, conditional:
  `BVChi166` from named `UniformVaughanPieceMeanHyp166`
  (`Phase166BV.lean:581,593`) [T], with the proved verdict that BV does
  not imply the averaged Chebotarev statement (`:130-159`) [T]. The
  literature BV theorems above do not close this gap either: they fix
  the extension/field, whereas the remainder averages over extensions.

### 5. Large sieves: Dirichlet (tree) vs Hecke/cubic (literature) [F]
- Goldmakher–Louvel, "A quadratic large sieve inequality over number
  fields" (arXiv:1112.1642) [F]: large sieve for quadratic characters
  over a number field; introduces "n-th order Hecke families" and
  Poisson summation for them — the framework in which a `χ_{ℓ,a}`-family
  would have to be placed (Idea K6).
- de Faveri, "Optimal large sieve for fixed order characters"
  (arXiv:2610.04045) [F]: for `n ≥ 3`, improved large sieve for `n`-th
  order Hecke characters over **any number field containing the `n`-th
  roots of unity**, expected optimal in all ranges; applications to
  cubic second moments and zero-density for fixed order. Note the
  quantifier structure: field fixed (containing `ζ_n`), order `n`
  fixed. Our family has `n=ℓ` and field `ℚ(ζ_{2ℓ})` both growing —
  outside the statement.
- Corrigan–Zhao, "Zero-Density Theorems for Families of Dirichlet
  `L`-functions" (arXiv:2211.00260) [F] and Corrigan (arXiv:2310.16511)
  [F]: zero-density/second-moment estimates for **fixed-order** Dirichlet
  families. Same caveat.
- Heath-Brown's **cubic large sieve** [F via Dunn–Radziwiłł and
  David–de Faveri–Dunn–Stucky below]: bounds cubic character sums
  `Σ_{χ³=1} |Σ_n a_nχ(n)|²` over `ℚ(ω)`-characters by conductor; proved
  sharp up to `X^{o(1)}` under GRH for Hecke `L`-functions over `ℚ(ω)`
  (Dunn–Radziwiłł). This is the `ℓ=3` analogue of the tree's Dirichlet
  large sieve — and it is sharp, so no free improvement exists there.
- Tree status: sharp **Dirichlet** large sieve over ℚ is proved:
  `largeSieve_prim_sharp` (`Phase133Hilbert.lean:3006`) [T], consumed by
  Phases 135/136/138. Phase 169 records why it does not feed `S_j`
  directly (`Phase169AvgCheb.lean:123-133`) [T]. No Hecke or cubic
  large sieve in tree (grep: 0 hits for `HeckeCharacter` outside a
  Mathlib import comment; 0 for Patterson/Heath-Brown) [F].

### 6. Patterson / cubic Gauss sums / metaplectic sums over primes [F]
- Dunn–Radziwiłł, "Bias in cubic Gauss sums: Patterson's conjecture"
  (arXiv:2109.07463) [F]: assuming GRH for Hecke `L`-functions over
  `ℚ(ω)`, `Σ_{p≡1(3)} (2√p)⁻¹(Σ_x e^{2πix³/p})W(p/X) ~ const·X^{5/6}/log X`
  — Patterson's 1978 conjecture; byproducts: level-aspect Voronoi for
  cubic Gauss sums and sharpness of Heath-Brown's cubic large sieve.
- Dunn, "Metaplectic cusp forms and the large sieve" (arXiv:2403.13151)
  [F]: power-saving bound for Σ of Fourier coefficients of a **fixed**
  cubic metaplectic cusp form over primes; "cubic analogue of a
  celebrated 1990 Theorem of Duke and Iwaniec"; bottleneck at level of
  distribution `2/3` overcome for the linear form.
- David–de Faveri–Dunn–Stucky, "Non-vanishing for cubic Hecke
  `L`-functions" (arXiv:2410.03048) [F]: positive proportion
  non-vanishing for primitive cubic Hecke `L`-functions over `ℚ(ω)`,
  via Patterson's metaplectic Fourier coefficients + Heath-Brown cubic
  large sieve. Family = conductor aspect over fixed `ℚ(ω)`.
- Schlage-Puchta, "Primes in short arithmetic progressions"
  (arXiv:1105.1623) [F]: large sieve for functions **supported on
  primes**, short character sums over primes `Σ_{p≤x}χ(p)` for fixed
  Dirichlet `χ` — the dual sum direction to `S_j` (fixed character,
  prime-supported coefficients), not a result about `S_j`.
- Relevance: `ℓ=3` Kummer sums are *simpler* than cubic Gauss sums
  (residue symbols vs metaplectic twists), and via §2 they are
  Hecke sums over fixed `ℚ(ω)`. Patterson/Dunn technology is a
  fallback template if the elementary Hecke-PNT route (K1) stalls; it
  is not needed if reciprocity + fixed-field Hecke theory suffices.
  A function-field analogue (Patterson over `𝔽_q[t]`, arXiv:2606.26440)
  [F] was found; evidence about shape only, not transferable proof.

### 7. Uniform explicit Hecke zero estimates [F]
Zaman, "Explicit estimates for the zeros of Hecke `L`-functions"
(arXiv:1502.05679) [F]: zero-free regions, Deuring–Heilbronn, and zero
density for Hecke `L(s,χ)` over a number field `K` with **effective
dependence on `K, 𝔮, χ`**. This is the right literature shape for the
uniformity audit in Idea K4 (Siegel–Walfisz range over `F_ℓ`).
Tree analogue exists only for `ζ` (Phases 150–185 zero-free campaign)
[T, per `AGENTS.md`]; no Hecke zero estimates in tree.

### 8. Mathlib inventory (vendored tree) [F]
- Quadratic reciprocity: **yes** (`Mathlib/NumberTheory/LegendreSymbol/QuadraticReciprocity.lean`,
  `legendreSym.quadratic_reciprocity`). Cubic reciprocity / Eisenstein
  integers `ℤ[ω]`: **no** (search hits are Eisenstein series/polynomials).
  Chebotarev/Frobenius density: **no** (0 hits). Bombieri–Vinogradov /
  large sieve over number fields: **no**.
- `HeckeCharacter` is *defined* (2026 Mathlib):
  `Mathlib/NumberTheory/NumberField/HeckeLFunction.lean:39`
  (`(IdeleClassGroup R K) →ₜ* ℂ`, with `LFunction` and unramified-local
  API from `:43` on) — but no Hecke PNT, explicit formula, or
  character-sum-over-prime-ideals theorem was found in the vendored tree
  (search `primeIdealTheorem|Chebotarev|HeckeCharacter` → only this file).
  Tree's own fixed-field PIT is custom: `PrimeIdealTheoremHyp`
  (`Phase44SplitDensity.lean:80`, `ψ_K(x)~x`, no rate), discharged via
  counting+continuation (`Phase79Continuation.lean:474`,
  `Phase90IdealCounting.lean:363 idealCountingHyp_proved`) [T].

### 9. Negative findings / misdirections [F][T]
- No arXiv hit for an averaged-over-`ℓ` Kummer bound, a zero-density
  theorem in the `ℓ`/degree aspect for Kummer `L`-functions, or a
  least-prime-in-Kummer-Chebotarev bound (queries in §1: totals 0).
- "Character sum over primes" literature (Schlage-Puchta [F], DFI/Dunn
  [F]) concerns fixed characters/forms summed over primes — the dual
  direction. Do not cite as bounds on `S_j`.
- Carella's claimed unconditional Artin proof remains **excluded**
  (consensus-invalid; see `IDEA_E` §5) [T]. No unconditional *averaged*
  power-residue result was found; unconditional Artin results are
  partial/almost-all type [R: Gupta–Murty, Heath-Brown — verify before use].

## (ii) Mapping: known result → formalized in tree?

| # | Known result | In tree? | Exact location / status |
|---|---|---|---|
| 1 | Hooley GRH-Artin asymptotic (cyclotomic-Kummer) | **PARTIAL** | Split characterization `Phase128SplitChar.lean:152,174`; KMN fields/degree (Phases 53–86). No GRH Chebotarev asymptotic; named remainder `Phase172RemainderSplit.lean:160` instead |
| 2 | LMS entanglement character sums + non-vanishing | **PARTIAL** | `DeltaBasePosFour` (Phase 75) + `HrAll` (Phase 137) at 138 `k` + families; general LMS local-factor formula not formalized [T, `IDEA_E` §5] |
| 3 | Grenié–Molteni effective Chebotarev under GRH (arXiv:1709.07609) | **NO** | Tree has custom PIT bridges (Phases 95–99), no GM error term |
| 4 | Thorner–Zaman unconditional effective Chebotarev (arXiv:1803.02823) | **PARTIAL** | Fixed-field PIT, no rate: `Phase44SplitDensity.lean:80`, `Phase79Continuation.lean:474`, counting `Phase90IdealCounting.lean:363`. No effective error, no uniformity in field |
| 5 | PTBW almost-all-fields Chebotarev (arXiv:1709.09637) | **NO** | No family zero-density for KMN fields in tree |
| 6 | Thorner non-abelian BV, Chebotarev-twisted APs (arXiv:1405.5486) | **NO** | Tree BV is Dirichlet-over-ℚ, conditional: `Phase166BV.lean:581` (hyp), `:593` (`BVChi166`); proved non-implication `:130-159` |
| 7 | Khale et al. BV in short intervals/small Hecke sectors (arXiv:2008.09677) | **NO** | Sector conditions via Hecke characters over fixed `K` absent |
| 8 | Jiang–Lü–Thorner–Wang BV higher rank (arXiv:2104.02711) | **NO** | No prime-ideal BV over number fields in tree |
| 9 | Musat BV for quadratic fields / EH conditional (arXiv:1111.6692) | **NO** | Only conditional Dirichlet BV over ℚ (#6) |
| 10 | Goldmakher–Louvel quadratic large sieve over number fields (arXiv:1112.1642) | **NO** | No Hecke-family large sieve; Dirichlet-only: `Phase133Hilbert.lean:3006 largeSieve_prim_sharp` |
| 11 | de Faveri optimal fixed-order Hecke large sieve (arXiv:2610.04045) | **NO** | As #10; fixed-order density consequences also absent |
| 12 | Heath-Brown cubic large sieve over `ℚ(ω)` | **NO** | No cubic characters/sieve in tree (grep 0 hits) |
| 13 | Patterson cubic Gauss sums / Voronoi (Dunn–Radziwiłł, arXiv:2109.07463) | **NO** | No metaplectic/Gauss-sum machinery in tree |
| 14 | Dunn cubic metaplectic forms over primes, DFI analogue (arXiv:2403.13151) | **NO** | As #13 |
| 15 | Benli–Pollack reciprocity approach to small prime power residues, `k=2,3,4` (arXiv:1711.01706) | **NO** | Mathlib has quadratic reciprocity only; tree documents cubic absence at `Phase170NotAvgCheb.lean:59` (search note) |
| 16 | Cubic reciprocity in `ℤ[ω]`; cubic character of 2 (arXiv:2410.21646) | **NO** | Only finite pinpoint checks: `Phase170NotAvgCheb.lean:493-504` (`2` cubic residue mod 43, not mod 7) |
| 17 | Zaman explicit Hecke zero estimates, effective in `K,𝔮,χ` (arXiv:1502.05679) | **NO** | Tree zero estimates are for `ζ` only (Phases 150–185) [T] |
| 18 | Schlage-Puchta large sieve on prime-supported functions (arXiv:1105.1623) | **PARTIAL** | Component: arbitrary coefficients in `largeSieve_prim_sharp` (`Phase133Hilbert.lean:3006`). Theorem (short character sums over primes): **NO** |
| 19 | Dirichlet large sieve, sharp form over ℚ | **YES** | `Phase133Hilbert.lean:3006 largeSieve_prim_sharp`; weak/log forms `Phase131bLargeSieve.lean:154,206`, `Phase132SharpSieve.lean:1418` |
| 20 | Fixed-field PIT for `ζ_K` (no rate) | **YES** | Def `Phase44SplitDensity.lean:80`; `Phase79Continuation.lean:474`; counting `Phase90IdealCounting.lean:363` |
| 21 | Hooley-type large-level tail `ℓ > √X log X` | **YES** | `Phase129TailCount.lean` (`tailSum_splitPrimesLe_M4_le_eps:794` etc., via `Phase169AvgCheb.lean:138-142` cite); Phase 42 small-order counting |
| 22 | AP-deviation tail `ℓ > √X/(log X)³` | **YES** | `Phase172RemainderSplit.lean:458 tailAPDev172_le`. Kummer analogue: **NO** (no Kummer tail/tranche split exists) |
| 23 | Signed collapse of `a=4` norm sum (`ΣS_j = ℓN₁−N`) | **NO** | Recorded as wall lead L3 (`LEADS_OBSTRUCTIONS.md:115-142`) [T]; grep: no `conj`/`S_{j+ℓ}` lemma for `kummerCharSum169` in tree. `ℓ=3` Re-only form is lead L2 (`:101-111`) |
| 24 | Named cubic bound at fixed `ℓ=3` | **OPEN (named)** | `CubicCharSumSmall170` (`Phase170NotAvgCheb.lean:457`), bridge `:467-490`. This is the literature's fixed-field Chebotarev shape (§3) but unproved in tree |

Rows #22–24 are the tree's own partial progress toward the literature
shapes; rows #3–17 are literature results with **no** tree counterpart.

## (iii) Ranked ideas

Effort: S ≤ days, M ≤ a phase, L multi-phase, XL research programme.
"NEW" is judged against the tree record read above (Phases 169/170/172,
`IDEA_E`, `IDEA_A` Idea 9, wall leads L2/L3).

### K1 (Rank 1). `ℓ=3` Eisenstein template: reciprocity → fixed-field Hecke sum → discharge `CubicCharSumSmall170`
- **Description.** For `ℓ=3`, `a=4` (and pilot `a=k`): build `ℤ[ω]=ℤ[ζ₃]`
  arithmetic (prime factorization, cubic residue symbol `(α/π)₃`),
  prove cubic reciprocity for the symbol `(2/π)₃`, and rewrite
  `S_j(3,4)` as a Hecke character sum over prime ideals
  `π ∈ ℤ[ω]`, `Nπ ≤ X`, of a fixed ray-class character mod a fixed
  ideal. Then fixed-field Hecke PNT/Chebotarev (unconditional,
  Thorner–Zaman shape; or GRH shape) gives `Σ_{j∈{1,2,4,5}}‖S_j‖ = o(X/log X)`,
  discharging `CubicCharSumSmall170` (`Phase170NotAvgCheb.lean:457`).
- **Why NEW.** Tree has only the two finite pinpoint checks
  (`Phase170NotAvgCheb.lean:493-504`) and the statement that no modulus
  decides cubic residuacity (`:498-502`). Literature supplies the exact
  reciprocity evaluation for the character of 2 (arXiv:2410.21646 [F];
  Benli–Pollack arXiv:1711.01706 [F] for the method). No `ℤ[ω]` in tree.
- **Impact.** High for effort: kills the `ℓ=3` obstruction
  unconditionally-in-principle (fixed field!), validates the L2 Re-only
  reduction, and builds the template K3 generalizes.
- **Effort.** L (Mathlib has `ℤ[i]`; `ℤ[ω]` must be built: UFD, primes
  `p≡1(3)` split, cubic reciprocity).
- **Next Lean step.** New file `Phase220Eisenstein.lean`: define
  `EisensteinInt` (e.g. `AdjoinRoot (cyclotomic 3 ℤ)` or explicit
  `ℤ×ℤ` ring), prove `IsDomain` + norm multiplicativity, then the pilot
  evaluation theorem: for prime `p≡1(3)`, `(2/p)₃`-value
  (`powResidueVal169 p 3 2`) equals the cubic symbol `(2/π)₃` for
  `π | p` in `ℤ[ω]`, checked against `p=43` (residue) / `p=7` (non-residue)
  from `Phase170NotAvgCheb.lean:493-504`.

### K2 (Rank 2). Signed (Hooley-shaped) restatement: replace norm remainder by the signed sum actually consumed
- **Description.** For `a=4`, `z^ℓ=1` (`powResidueVal169_spec`,
  `Phase169AvgCheb.lean:284-287`), so `S_{j+ℓ}=S_j` and
  `Σ_{j=0}^{ℓ-1} S_j = ℓ·N₁` where `N₁=#{p∈AP: 2 ℓ-th-power residue}`
  (wall lead L3 [T]). Define `SignedKummerDev172` from the *signed*
  double sum and prove a master variant of
  `A_infinite_of_APDevSmall_Kummer_SignedEquid_abc172`
  (`Phase172RemainderSplit.lean:677-683`) consuming the signed remainder
  directly — no norms. Hooley's proof [F, §1] is the literature witness
  that the signed form is the GRH-provable shape; the norm form is
  strictly stronger and may exceed all published technology.
- **Why NEW.** Distinct from `IDEA_E` E2 (global Möbius-over-`d`
  reformulation of the whole construction): this is the minimal
  restatement at the Phase 169/172 level, plus the `a=4` collapse
  identities (L2/L3 are recorded as leads, not formalized — mapping #23).
- **Impact.** High: if the signed remainder is what's consumed, the
  target drops from "BV-strength norm bound over all `ℓ`" to
  "signed Chebotarev deviation", which K1/K4/K5 can attack tranche by
  tranche. Also de-risks the possibility that
  `KummerCharRemainder172` as stated is unprovable technology-wise.
- **Effort.** M (identities S; master rewiring M).
- **Next Lean step.** In a Phase172-style file: prove
  `kummerCharSum169_four_periodic` (`S_{j+ℓ}=S_j` for `a=4`, from
  `powResidueVal169_spec.2.2`), `sum_kummerCharSum169_four_eq`
  (`Σ_{j<ℓ} S_j = ℓ·N₁` by orthogonality over `μ_ℓ`), then define
  `SignedKummerCharRemainder172` and the signed master variant.

### K3 (Rank 3). General-`ℓ` reciprocity dualization (paper-first, then statement)
- **Description.** Prove/ state the dual identity: for odd prime `ℓ`,
  `p≡1(2ℓ)`, `p∉E`, `(powResidueVal169 p ℓ a)^j = χ_{ℓ,a}(𝔭)^j ·
  (supplementary factor)` where `𝔭|p` in `F_ℓ=ℚ(ζ_{2ℓ})` and
  `χ_{ℓ,a}` is the power-residue Hecke character of conductor dividing
  a power of `(2ℓa)`. Consequently `S_j(ℓ,a)` is (up to the
  `Gal(F_ℓ/ℚ)`-orbit bookkeeping) a Hecke prime-ideal sum over the
  fixed-per-`ℓ` field `F_ℓ` — the input shape of §4–5 literature.
- **Why NEW.** Phase 169's blocker is literally "without general power
  reciprocity there is no dual fixed-modulus form"
  (`Phase169AvgCheb.lean:132-133`) [T]. Literature templates: [F]
  arXiv:2504.11666 (general `q` supplementary laws), arXiv:1711.01706
  (`ℓ=2,3` + quartic); [R] Ireland–Rosen/Lemmermeyer for general `ℓ` in
  `ℚ(ζ_ℓ)` — exact form to pin down on paper first.
- **Impact.** High (unlocks K4/K6/K7): converts the `(p,ℓ,a)`-joint
  problem into per-field Hecke sums to which uniformity audits apply.
- **Effort.** L for the `ℓ=3` case (rides on K1); XL for general `ℓ`
  (reciprocity in `ℚ(ζ_{2ℓ})` for all `ℓ` is a library-scale build).
- **Next Lean step.** Paper computation first (no Lean): write the
  `ℓ=3` dual identity with explicit conductor/supplementary factors for
  `a=4` and general `a=k`, verifying against `powResidueVal169_spec`
  numerics; only then formalize as pilot theorem in the K1 file.

### K4 (Rank 4). Small-`ℓ` tranche `ℓ ≤ (log X)^A` via uniformity audit (mirror of `APDevSmallHyp172`)
- **Description.** Split the Kummer remainder by level size, mirroring
  the proved AP split (`APDevSmallHyp172`, `Phase172RemainderSplit.lean:185`;
  tail `:458`). For `ℓ ≤ (log X)^A`: fixed-field effective Chebotarev
  (Thorner–Zaman unconditional [F]; Grenié–Molteni GRH [F]) with Zaman's
  effective dependence on `K,𝔮,χ` [F] should give per-level
  `o(X/log X)` uniformly, since `log disc(KMN_ℓ)` is polynomial in `ℓ`
  (tree disc-prime control, Phase 96/97 [T]) while the saving is
  `exp(−c√log X)`-type. Define `KummerSmallHyp172 A` for this tranche.
- **Why NEW.** Tree splits only the AP half by level; the Kummer half
  (`kummerDev172`, `:133`) is taken whole-range as one named hypothesis
  (`:160`). No uniformity audit (disc growth vs Chebotarev saving) for
  KMN fields exists in tree.
- **Impact.** Medium-high: carves off the tranche where literature
  technology genuinely applies, shrinking the open remainder to
  `(log X)^A < ℓ ≤ √X log X` (attacked by K5/K7).
- **Effort.** M for the paper uniformity computation (gate); L to
  formalize the conditional tranche + assembly.
- **Next Lean step.** (Paper gate, then Lean.) Define
  `kummerDevSmall172 X ℓ k := kummerDev172 X ℓ k` restricted to
  `ℓ ≤ ⌊(Real.log X)^A⌋₊` and prove the pure assembly lemma
  `KummerCharRemainder172_of_small_tail` (mirror of
  `APDeviationHyp172_of_small172`, Phase 172) — assembly is unconditional
  Finset manipulation; the analytic content stays in the named tranche hyp.

### K5 (Rank 5). Large-`ℓ` tail via Hooley/`Φ_d` truncation beyond the proved range
- **Description.** Phase 129 handles `ℓ > √X·log X` unconditionally
  (`Phase129TailCount.lean`, mapping #21) and Phase 172 handles the AP
  tail for `ℓ > √X/(log X)³` (#22), but the Kummer deviation in
  `(log X)^A < ℓ ≤ √X·log X` has no tail treatment. Hooley's proof
  truncates large levels by counting (split at level `ℓ` forces
  `ord_p(a) | (p−1)/ℓ`, i.e. small order, i.e. `p | Φ_d(a)` for small
  `d`) [F shape via arXiv:1404.4007; R details]. Attempt:
  `Σ_{ℓ>Y₀} #split(ℓ) ≤ Σ_{d≤X/(2Y₀)} #{p: ord_p(a)=d}·ω((p−1)/d)`-type
  bounds with Phase 129's `card_filter_orderOf_eq_le_cyclotomic`
  (`#≤3φ(d)` for `a=4`) and Phase 42's small-order counting.
- **Why NEW.** Tree tails stop at `√X·log X` (Phase 129) and at the AP
  half (Phase 172); no Kummer tail in the intermediate range
  (`Phase169AvgCheb.lean:141-142` records the range limit explicitly).
- **Impact.** Medium-high **if the gate passes** — honest risk: trivial
  versions of this count lose a `log log X` factor (cf. §0 trivial
  bound). Paper computation must find `Y₀` (maybe `X^θ`) where the
  `Φ_d` bound beats `X/(log X)²` before formalizing.
- **Effort.** M (paper gate) + M (conditional Lean tranche).
- **Next Lean step.** Paper computation of
  `Σ_{ℓ>Y₀} Σ_{d|(p−1)/ℓ} 3φ(d)` optimised over `Y₀`; then define
  `KummerTailHyp172 Y₀` and prove the assembly
  `KummerCharRemainder172_of_small_mid_tail` from K4+K5 tranches
  (pure Finset splitting of `levelRange169`).

### K6 (Rank 6). Hecke large sieve tranche after dualization (fixed `ℓ`, order `ℓ`)
- **Description.** After K3, bound `Σ_j |S_j(ℓ)|²` for fixed `ℓ` by a
  large sieve for `ℓ`-th order Hecke characters over `F_ℓ`
  (Goldmakher–Louvel framework [F, arXiv:1112.1642]; de Faveri optimal
  fixed-order sieve [F, arXiv:2610.04045] — both fixed-field).
  Mathlib now *defines* `HeckeCharacter`
  (`NumberField/HeckeLFunction.lean:39`) [F], so the statement can be
  typed; the sieve inequality itself is the named hypothesis.
- **Why NEW.** Tree large sieve is Dirichlet-over-ℚ only
  (`largeSieve_prim_sharp`, `Phase133Hilbert.lean:3006`); Phase 169
  records it cannot feed `S_j` (`Phase169AvgCheb.lean:123-133`).
  A Hecke-family analogue is absent from tree and (for varying field)
  from literature — hence tranche-local (fixed `ℓ` or `ℓ≤(log X)^A`)
  application only.
- **Impact.** Medium: gives the BV-style mean value inside K4's tranche
  and a second-moment route to `|S_j|` for fixed `ℓ` (complementing K1).
- **Effort.** L (statement + conditional assembly), XL (proof from scratch).
- **Next Lean step.** Define, for fixed `ℓ` and `F=ℚ(ζ_{2ℓ})`
  (`CyclotomicField (2ℓ) ℚ`), the Hecke character sum
  `heckeCharSum (χ) X := Σ_{𝔭} χ(𝔭)` over `primeIdealsLe F X`
  (`Phase44SplitDensity.lean:70` infrastructure) and state
  `HeckeLargeSieveHyp ℓ` as the named `Σ_χ |Σ a_𝔭χ(𝔭)|² ≤ (X+Q^{·})Σ|a|²`
  bound; prove `S_j`-bound conditional on it via K3's identity lemma.

### K7 (Rank 7). Zero-density in the `ℓ`-aspect: conductor computation + explicit-formula threshold
- **Description.** The `IDEA_A` route (averaged explicit formula over
  `ℓ`, needs density `Σ_{ℓ≤L}Σ_j N_{ℓ,j}(σ,T) ≪ (LT)^{A(1−σ)}`) has no
  literature counterpart (searches §1: 0 hits for Kummer zero-density).
  Fixed-order density results exist [F: Corrigan–Zhao arXiv:2211.00260;
  de Faveri arXiv:2610.04045] but for fixed order/field. Paper task:
  compute the analytic conductor of `L(s,χ_{ℓ,a}^j)` over `F_ℓ`
  (degree `ℓ−1`, conductor norm `≤ (2ℓa)^{O(ℓ)}`) and determine whether
  *any* `θ>0` makes the summed explicit formula close for
  `ℓ ≤ X^θ` — i.e. find the threshold where K7 beats K5's tail.
- **Why NEW.** No `ℓ`-aspect density statement exists in tree or
  (found) literature; `IDEA_A` Idea 9 poses it as open route without
  the conductor/threshold computation.
- **Impact.** Medium (decides feasibility of the only known
  full-range proof shape); negative answer is also valuable (redirects
  to K2 signed restatement).
- **Effort.** M (paper computation), L (formalize conductor bounds for
  KMN/`F_ℓ` in Phase 96/97 style).
- **Next Lean step.** Paper computation first; if positive, formalize
  `logAnalyticConductor` bound for `χ_{ℓ,a}` and the summed
  explicit-formula *statement* as named hyp `KummerExplicitFormulaHyp`
  (no proof attempted) with the threshold `θ` recorded.

### K8 (Rank 8). `ℓ=3` Heath-Brown cubic large sieve as alternative to K1's Hecke PNT
- **Description.** Dunn–Radziwiłł [F] prove Heath-Brown's cubic large
  sieve is sharp up to `X^{o(1)}` under GRH for Hecke `L`-functions over
  `ℚ(ω)`, and David et al. [F] use it for cubic Hecke families over
  `ℚ(ω)`. Via K3 dualization at `ℓ=3`, `S_j(3,a)` bounds could come
  from the cubic large sieve in the conductor aspect instead of
  fixed-field PNT. Extract Heath-Brown's exact inequality (from
  Dunn–Radziwiłł's statement/proof citations — paper step) and state it
  as `CubicLargeSieveHyp`.
- **Why NEW.** No cubic sieve in tree; Phase 133 is order-`q` Dirichlet
  only. Distinct from K1 (PNT route) — this is the mean-value route at
  the same fixed field, potentially unconditional where PNT-with-rate
  is not available in Mathlib.
- **Impact.** Medium: alternative discharge path for
  `CubicCharSumSmall170`; also the `ℓ=3` prototype for K6.
- **Effort.** M (paper extraction) + L (Lean statement + conditional bridge).
- **Next Lean step.** Bibliographic: transcribe Heath-Brown cubic large
  sieve exact form (family, conductor bound, `N`-range) from
  arXiv:2109.07463 / arXiv:2410.03048 into a named def
  `CubicLargeSieveHyp` over `ℚ(ω)`-characters; prove (conditional)
  `CubicCharSumSmall170_of_cubicLargeSieve` given K3's `ℓ=3` identity.

### K9 (Rank 9). Census gate for the Kummer remainder, literature-calibrated (evidence only)
- **Description.** Compute `R(X,k) = (Σ_ℓ kummerDev172 X ℓ k)/(X/(log X)²)`
  for `k=6,10`, `X ≤ 10⁶`, **and** per-tranche growth vs the three §0
  benchmarks (trivial `X/(ℓlog X)`, GRH `√X·ℓlogℓ`, random
  `√(X/(ℓlog X))`) to see which `ℓ`-range would falsify
  `KummerCharRemainder172` or force the K2 signed restatement.
  (Extends the `IDEA_A` Idea 9 gate with tranche diagnostics.)
- **Why NEW.** Phase 125/130 numerics measured `SignedEquidHypFour`
  ratios at `k=6,10` (inconclusive) [T per `IDEA_E`], not the Kummer
  remainder itself; no per-`ℓ` benchmark comparison exists.
- **Impact.** Low-medium (evidence), but cheap and can kill a false
  statement before phases are spent (cf. Phase 167/169 precedents).
- **Effort.** S.
- **Next step.** Python census under `research/kummer_hunt/` (separate
  deliverable; not created here), following the Phase 187 census pattern
  cited in `IDEA_A` Idea 9. No Lean changes.

### K10 (Rank 10). Standing negative-results register for this target
- **Description.** Record: (a) searches returning 0 (averaged
  Chebotarev; Kummer zero-density; least prime Kummer Chebotarev;
  EH over number fields as a theorem) with queries/dates; (b)
  Schlage-Puchta/DFI "character sums over primes" are the dual direction
  (§6) — not bounds on `S_j`; (c) Carella exclusion (already `IDEA_E`).
  Prevents re-spending phases on literature that does not exist.
- **Why NEW.** `IDEA_E` registers negatives for Erdős 479 globally;
  the Kummer-remainder-specific register above is new.
- **Impact.** Low (hygiene), Effort S.
- **Next step.** Append §1/§9 queries to the next phase report/`STATUS.md`
  (proposed here; not edited — this hunt writes only this file).

## (iv) Best three

1. **K2 — Signed/Hooley-shaped restatement.** Cheapest structural
   correction with the largest de-risking value: the norm-averaged
   `KummerCharRemainder172` is stronger than anything in the literature
   (Hooley proves signed counts under GRH, §1), while the signed
   `a=4` collapse (`Σ_j S_j = ℓN₁−N`, L3 [T]) is pure Finset algebra
   (S–M effort) and immediately gives a target that K1/K4/K5 can attack
   tranche-wise. Do the `a=4` periodic/conjugate identities first —
   they are unconditional and useful under *every* route.
2. **K1 — `ℓ=3` Eisenstein template.** The only tranche where a
   complete literature path exists today: cubic reciprocity for 2
   [F: arXiv:2410.21646, arXiv:1711.01706] over the fixed field `ℚ(ω)`
   + fixed-field Chebotarev [F: Thorner–Zaman] ⇒ discharge of the named
   `CubicCharSumSmall170` (`Phase170NotAvgCheb.lean:457`) in principle.
   Builds `ℤ[ω]` infrastructure that K3/K6/K8 all need. Effort L but
   concrete, with finite-check gates already in tree (`p=43` vs `p=7`).
3. **K4 — Small-`ℓ` tranche + uniformity audit.** Mirrors the one
   genuinely successful split in this area (`APDevSmallHyp172` +
   unconditional tail, Phase 172): carve `ℓ ≤ (log X)^A` off by a
   paper uniformity computation (Zaman-effective Hecke zeros [F]
   × tree disc control Phases 96/97), define the tranche hypothesis,
   and prove the (unconditional) assembly lemma. Converts an
   all-or-nothing named hypothesis into tranches each matching a
   literature theorem's actual range.

Runner-up: **K5** (large-`ℓ` `Φ_d` tail) — the Hooley truncation shape
is right and Phase 129 infrastructure exists, but the paper gate
(must beat the `log log X` loss in §0) decides feasibility; K9's census
is the cheap companion evidence for K2/K5.

*Nothing here is proved. `KummerCharRemainder172 k` remains open/named;
Erdős 479 remains open. All [R] statements need primary-source
verification before Lean use.*
