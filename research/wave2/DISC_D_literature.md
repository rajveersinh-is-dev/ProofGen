# DISC_D_literature.md — Wave 2 discovery: LITERATURE / NOVELTY lens

**Repo:** ProofGen (`C:\Users\davea\OneDrive\Desktop\ProofGen`), branch `erdos-479-phase9`, HEAD `072ab21`.
**Lens:** literature novelty of the recent unconditional spine + technique supply for the remaining walls.
**Status of the problem:** Erdős 479 is **OPEN** (`ProofGen/Erdos479/Statement.lean`: for every `k ≠ 1`, `{n : ℕ | (2:ℤ)^n ≡ k [ZMOD n]}` is infinite). This memo contains no new proof of it.

**Classification.** Discovery class 1–5 (1 = honestly worthy of its own paper … 5 = minor consequence/glue) and problem difficulty 1–5, per the repo convention (`research/classification/PHASE_LEDGER.md`). The project's own ledger value is quoted next to the independent literature-lens value; they are allowed to disagree and the reasons are stated.

---

## Method and honesty note

- `websearch` failed in this session with **HTTP 402** (same failure as Wave 1). No general web search was possible.
- What *did* work: direct `webfetch` of arXiv abstract pages and Wikipedia, and the **arXiv API** (`export.arxiv.org/api/query`) as a metadata search engine. Mathlib was searched locally.
- No MathSciNet, no zbMATH, no Google Scholar, no full-text search of arXiv. A "no hit" below therefore means **no arXiv metadata hit**, not proof of absence from the literature; books and pre-2000 journal papers are poorly covered by this method.
- Tags used throughout:
  - **[T]** read in this tree (declaration/file given);
  - **[V]** verified this session through the arXiv API or a fetched page (arXiv id given);
  - **[R]** recalled from standard textbooks/papers, **not re-verified this session**; hypotheses/constants must be pinned from a primary source before any Lean use;
  - **[S]** search-negative: an arXiv metadata query returned no relevant hit (query described).
- Claim labels: **PROVED** (a theorem in the literature or in the tree, cited), **EVIDENCE** (search data, numerics, or indirect support), **CONJECTURE** (my judgement about what should transfer or what is open).
- No Lean file was edited. This memo is the only deliverable.

---

# Part I — Novelty check of the five spine items

Summary table first; details follow.

| # | Spine item | Literature verdict | Class (lit lens) | Difficulty | Project ledger |
|---|---|---|---|---|---|
| 1 | Complete degree formula for `K_{m,n}` (Phases 55–86) | **NEW** closed form for this family; all ingredients classical | 2–3 | 3 (math) / 4 (formalization) | class 1, diff 4 |
| 2 | Hadamard factorization / partial fractions of `Ξχ = 3^{s/2}Λ(s,χ₃)` (Phases 231–234) | **KNOWN / CLASSICAL** (formalization-only contribution) | 3 | 3 | class 3 (231), 2 (234) |
| 3 | `1/log` zero-free regions for `L(s,χ₃)` and `ζ_{ℚ(ω)}` (Phase 235) | **KNOWN / CLASSICAL** (formalization-only) | 3 | 3 | class 2 (234) |
| 4 | Twist/orbit invariance of the Kummer sums (Phase 235) | **ELEMENTARY FOLKLORE** (formalization-only) | 5 | 1 | not separately classified |
| 5 | Good-height selection from `N(T) ≪ T log T` (Phase 235) | **KNOWN / CLASSICAL** (formalization-only) | 5 | 2 | not separately classified |

---

## Item 1. The complete degree formula for `K_{m,n}`

**Statement in tree.** For `m,n ≠ 0`, `k ≠ 0`, `l = lcm(m,n)`, and `K_{m,n} = ℚ(ζ_{2l}, 4^{1/2m}, k^{1/2n})`,

```
[K_{m,n} : ℚ] = φ(2l) · oddPart(m) · oddPart(n) · d₂
```

is `finrank_KMN_eq_arithComplete_final` (`ProofGen/Erdos479/Phase86LevelResiduals.lean:1522`) [T], with `d₂ = d2arithAll86` the arithmetic 2-part and no residual cases. Earlier stages: `finrank_KMN_eq_twoPart_closed` (Phase 70), `finrank_KMN_eq_general` (Phase 81), `finrank_KMN_eq_arithComplete_all` (Phase 85). The Phase 43 audit states the same formula as `φ(2l)·l_odd·gcd(m,n)_odd·d₂` (`research/phase43/PHASE43_SPLIT_THEORY.md:40,435`) [T]; the two odd parts agree because for every odd prime `q`, `max(v_q(m),v_q(n)) + min(v_q(m),v_q(n)) = v_q(m) + v_q(n)` (elementary identity, PROVED).

**Verdict: NEW as a closed form for this specific two-radical family; the method is classical.** Nothing in the literature states the complete formula for this `K_{m,n}` family, as far as the searches below can see; but every ingredient is textbook Kummer theory.

**Literature (the classical supply).**
- Kummer theory and the degree of a Kummer extension: `[K(a^{1/d}):K] = d / #⟨...⟩` via the pairing `K^×/(K^×)^d × Gal → μ_d` [R: Lang, *Algebra*, Ch. VI §8–9; Birch, "Cyclotomic fields and Kummer extensions", in Cassels–Fröhlich, *Algebraic Number Theory* (1967), Ch. III; Washington, *Introduction to Cyclotomic Fields*, Ch. 14].
- Dedekind–Kummer factorization of primes in monogenic orders [R: Dedekind 1878; Kummer 1847; Cohen, *A Course in Computational Algebraic Number Theory*, §6.2].
- The quadratic-subfield criterion `ℚ(√d) ⊆ ℚ(ζ_N) ⟺ |disc ℚ(√d)| | N` [R: Gauss; Kronecker–Weber; standard].
- Modern Kummer-extension papers found [V]: Smith, *The Monogeneity of Kummer Extensions and Radical Extensions*, arXiv:1909.07184 (2020) [V]; Sgobba, *Divisibility conditions on the order of the reductions of algebraic numbers*, arXiv:2110.08911 (2023) [V] (proves an unconditional Chebotarev theorem for Kummer extensions and uses their degrees); Li–Ouyang–Xu–Zhang, *ℓ-Class groups of fields in Kummer towers*, arXiv:1905.04966 (Publ. Mat. 2022) [V] (studies `K_{n,m} = ℚ(p^{1/ℓ^n}, ζ_{2ℓ^m})`, a closely related tower, but for class groups, not degree).

**Search evidence [S].** arXiv queries `all:"Kummer extension" AND all:"degree" AND all:"cyclotomic"` (6 hits), `all:"Kummer tower"` (8 hits), `all:"radical tower" AND all:"degree"` (1 hit) returned no paper stating a complete closed form for `[ℚ(ζ_{2l}, a^{1/2m}, b^{1/2n}):ℚ]` with an explicit 2-adic term. **EVIDENCE**, not proof of absence.

**Assessment.** The mathematical content is a careful case analysis inside a classical theory: the odd primes give `q^{1+1[q|l and q|gcd]}` (Phase 68); the 2-part is a Kummer pairing computation in `F^×/(F^×)^4` with the quadratic/4th-power criteria (Table 3.2 of the Phase 43 audit, with its `h₃`/`h₅` drops). The formula is genuinely useful and the `d₂` table is not in the literature. But an expert with Birch's chapter and the subfield criterion could reproduce it; it is not a new method. **CONJECTURE (class judgement):** class 2–3 under the project scale (a clean new theorem about a special family, paper-worthy only with applications), difficulty 3 for the mathematics and 4 for the full Lean formalization. The project ledger's class 1 is defensible only under "completion of a novel exact formula"; the literature lens cannot support class 1 for a special-family Kummer computation.

---

## Item 2. Hadamard factorization and partial fractions for `Ξχ(s) = 3^{s/2} Λ(s,χ₃)`

**Statement in tree.** `Ξχ` is entire, satisfies `Ξχ(1-s) = Ξχ(s)`, is nonzero at `2`, and on `0 < Re s < 1` its zeros are exactly those of `L(s,χ₃)` (`Phase231LChi3Hadamard.lean`) [T]. Then:
- weighted Hadamard product `Phase232XiChiHadamard.lean` [T];
- entire-log factorization `Ξχ = exp(g) · ∏'_ρ ((1 - z/ρ) exp(z/ρ))^{weight ρ}`: `Phase233XiChiEntireLog.lean` [T];
- affine factorization `Ξχ z = exp(a + bz) · ∏'...`: `Phase234XiChiAffine.lean`, capstone `xiChiAffineFactorization232_proved234` unconditional after Phase 232's strip bound [T];
- rest bound `HadamardRest231`: `Phase235HadamardRest.lean` [T].

**Verdict: KNOWN / CLASSICAL. The contribution is formalization-only.**

**Literature.**
- The Hadamard factorization of an entire function of finite order is classical [R: Hadamard 1893; Titchmarsh, *The Theory of the Riemann Zeta-Function* (2nd ed.), §2.12 for `ξ(s)`; Davenport, *Multiplicative Number Theory*, Ch. 9 for `L(s,χ)`].
- The completed Dirichlet L-function and its functional equation are textbook [R: Davenport Ch. 9; Iwaniec–Kowalski, *Analytic Number Theory*, §5].
- The normalization `3^{s/2}` is chosen only to symmetrize the Mathlib functional equation `Λ₃(1-s) = 3^{s-1/2} Λ₃(s)`; this is an elementary renormalization, PROVED in tree [T].
- Mathlib has `completedLFunction`, `differentiable_completedLFunction` and the functional equation (`Mathlib/NumberTheory/LSeries/DirichletContinuation.lean`, per the Phase 231 header) [T], but **no Hadamard factorization** for any L-function (`Mathlib/Analysis/Complex/Hadamard.lean` is three-lines/Jensen only) [T].

**Assessment.** Class 3 (a reformulation/formalization of a classical theorem for a new function), difficulty 3. The weighted-product machinery is nontrivial in Lean but mathematically routine. No novelty claim in the mathematical sense.

---

## Item 3. `1/log` zero-free regions for `L(s,χ₃)` and `ζ_{ℚ(ω)}`

**Statement in tree.** `exists_Lchi3_zfr_log_width235`, `exists_zetaOmega_ne_zero_log_width235` (`Phase235HadamardRest.lean`) [T]. `ζ_{ℚ(ω)}(s) = ζ(s)·L(s,χ₃)` for `Re s > 1` is Phase 226 [T].

**Verdict: KNOWN / CLASSICAL (de la Vallée Poussin type), formalization-only.**

**Literature.**
- `ζ(s) ≠ 0` in `Re s > 1 - c/log(|t|+2)`: de la Vallée Poussin (1896) [R: Titchmarsh Ch. 3; Davenport Ch. 13].
- Dirichlet L, conductor 3: same textbook argument [R: Davenport Ch. 14].
- Dedekind zeta: Landau's proof, and explicit modern versions [V]:
  - Kadiri, *Explicit zero-free regions for Dedekind Zeta functions*, arXiv:1106.1868, IJNT 8 (2012) 1–23 [V] — `Re s > 1 - 1/(12.55 log d_K + 9.69 n_K log|Im s| + 3.03 n_K + 58.63)`, `|Im s| > 1`, plus at most one zero for `|Im s| < 1`;
  - Lee, *On an explicit zero-free region for the Dedekind zeta-function*, arXiv:2002.05456, JNT (2021) [V];
  - Das–Gaba–Lee–Savalia–Wong, *New zero-free regions for Dedekind zeta-functions at small and large ordinates*, arXiv:2506.19319 (2025) [V].
- Explicit Dirichlet versions: Kadiri, *An explicit zero-free region for the Dirichlet L-functions*, arXiv:math/0510570 (Mathematika 2018) [V] (`R = 5.60` for `q ≤ 400000`); Zaman, *Explicit estimates for the zeros of Hecke L-functions*, arXiv:1502.05679, JNT 162 (2016) [V].

**Assessment.** The result is classical strength; the project itself says so (`PHASE235_FINAL_REPORT.md` §4: "classical-strength results … not new mathematics; the formalization is the contribution") [T]. Class 3, difficulty 3.

---

## Item 4. Twist/orbit invariance of the Kummer sums

**Statement in tree.** For a global unit `u` (`Nat.Coprime u (2ℓ)`), the twist `z^u` acts on the exponent index by `j ↦ (u·j) mod 2ℓ`, so `S_j(z^u) = S_{(u·j) mod 2ℓ}(z)`; hence `χ²` is twist-invariant (`chiSq221_twist_invariant235`), the Parseval decomposition `∑_j ‖S_j‖² = 2ℓ·χ² + N²` holds (`sum_norm_sq_eq_two_mul_chiSq_add_card_sq235`), and the orbit Pearson statistic is twist-invariant (`orbitPearson235_twist_eq235`) (`Phase235OrbitKummer.lean`) [T]. Here `S_j = ∑_{p ≤ X, p ≡ 1 mod 2ℓ} (powResidueVal169 p ℓ a)^j` (`Phase169AvgCheb.lean:330`, `Phase220Canonical.lean:115`) [T].

**Verdict: ELEMENTARY FOLKLORE; formalization-only.**

**Literature.** This is a one-line group action of `(ℤ/2ℓ)^×` on `μ_{2ℓ}` combined with Parseval. Closely related invariant objects are Gauss periods (the sums `η_i = ∑_{j ∈ C_i} ζ^{g^j}`); the standard references are [V] Moree, *Artin's primitive root conjecture – a survey*, arXiv:math/0412262 (87 pages, 512 references) [V], and Sitaraman, *Note on Artin's Conjecture on Primitive Roots*, arXiv:2105.14012 [V] (relates cyclotomic periods to Artin's conjecture). Also relevant: Bag, *Moment of Kummer sums weighted by L-functions*, arXiv:2401.13580 [V] — the classical "Kummer sums" studied there should be checked against the project's prime sums `S_j`; the name may collide without the objects being the same, so any citation must pin the definition.

**Assessment.** No published paper states the invariance because it is immediate. The formalization is useful bookkeeping (it shows the labelled `χ²` growth is a labelling artifact, per the Phase 235 header [T]). Class 5, difficulty 1.

---

## Item 5. Good-height selection from `N(T) ≪ T log T`

**Statement in tree.** `exists_good_height235`: for every `T ≥ 3` there is `T' ∈ [T, 2T]` at distance `≥ c₁/log(T+2)` from every zero height, `c₁ = 1/(32C+1)`; `exists_good_height_ball235`: the disc of radius `r < c₁/log(T+2)` around `σ + iT'`, `σ ∈ [1/2,2]`, is zero-free for `ζ` (`Phase235HorizontalEdge.lean`) [T]. The zero count `N(T) ≪ T log T` is Phase 181/182 [T].

**Verdict: KNOWN / CLASSICAL, formalization-only.**

**Literature.** `N(T) ≪ T log T` from Jensen's formula, and the "avoid the ordinates" height selection, are standard in every proof of the prime number theorem and of the zero-free region [R: Titchmarsh, *Theory of the Riemann Zeta-Function*, Ch. 3 and §9.2; Ingham, *The Distribution of Prime Numbers* (1932), Ch. II; Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Ch. II.4; Montgomery–Vaughan, *Multiplicative Number Theory I*, §6.2]. The measure argument (forbidden heights have measure `≤ 2ε·N(2T+1)`) is elementary, PROVED in tree [T].

**Assessment.** Class 5, difficulty 2. The Phase 191 circle-selection analogue is already in tree; this is its imaginary-coordinate companion.

---

# Part II — Technique supply for the remaining walls

The four walls named in the brief, with the current tree state and the honest gap.

## Wall (a). Borel–Carathéodory propagation of lower bounds for `log|ζ|` to horizontal edges

**What the wall is.** `HorizontalEdgeBound200` and `LogDerivBound177` need `‖ζ'/ζ‖ ≪ log²T` on horizontal edges of the Perron rectangle. The literal predicates have no separation hypothesis and are false near zeros; the corrected forms add a zero-distance condition (`LogDerivBoundDist235`, `HorizontalEdgeBoundGoodHeight235`) [T].

**In tree.** Mathlib's Borel–Carathéodory theorem (`Complex.borelCaratheodory`, `Mathlib/Analysis/Complex/BorelCaratheodory.lean`) [T]; good-height selection and zero-free discs [T]; polynomial upper bound `‖ζ z‖ ≤ C(‖z‖+2)^6` and the 3-4-1 lower bound `Cδ³/(10+log(|T|+2)) ≤ ‖ζ(1+δ+iT)‖⁴` (`Phase235LogDeriv177.lean`) [T]; the sharp-width ZFR and its apparatus [T].

**The honest gap.** The propagation chain `|ζ(1+it)| ≥ c/log^B t → log|ζ| ≥ -O(log²T)` across `[1/2,1]` by `O(log T)` overlapping discs is not in the tree. The project's own audit (`Phase235LogDeriv177.lean` header; `Phase177SharpWidth.lean` "the BC obstruction") says the naive disc argument fails without it [T]. This is exactly the classical Titchmarsh-style argument; the transfer is well understood in the literature but fiddly in Lean.

## Wall (b). Dedekind zeta zero-free regions for number fields

**What the wall is.** Uniform-in-ℓ nonvanishing for `ζ_{F_ℓ}` (`F_ℓ = ℚ(ζ_{2ℓ})`), `ζ_{ℚ(ω)}`, and `ζ_{K_{m,n}}`, with explicit dependence on degree `n_K` and discriminant `d_K`.

**In tree.** `1/log` ZFR for `ζ` and `L(χ₃)` (Phase 235) [T]; `ζ_{ℚ(ω)} = ζ·L(χ₃)` (Phase 226) [T]; PIT for fixed fields (Phases 44/79/90) [T]; the explicit conductor/discriminant control of Phases 96–97 and 227 [T].

**The honest gap.** No ZFR for a general number field in tree, and the uniformity in `ℓ` is the real issue: for `F_ℓ`, `n_K = ℓ` and `log d_K ≍ ℓ log ℓ`, so a Kadiri/Lee-type region has width `≈ c/(ℓ log ℓ)`, which is far weaker than the `1/log X` needed when `X` is a power of `ℓ`. The literature is rich but the constants degrade with the degree; only an averaged or family statement can rescue uniformity. This is the central mathematical obstruction behind the `ℓ`-aspect.

## Wall (c). Equidistribution of Kummer sums / Gauss periods

**What the wall is.** The `S_j` are prime sums of Kummer character values; equidistribution of `S_j` over `j` is the Kummer remainder `KummerSignedRemainder220` / `MixedWeak229` / `WeakSignedEquidFour168`.

**In tree.** The exact `χ²` decompositions (Phases 220–230), the orbit invariance (Phase 235) [T], the degree formula and discriminant/conductor control [T], the sharp Dirichlet large sieve (Phase 133) [T], Vaughan/Type-II machinery (Phases 135–136, 148–149, 165–166) [T].

**The honest gap.** A Kummer-character large sieve uniform in `ℓ`, and an effective Chebotarev theorem for the Kummer family with error term `o(π(X))` uniform in `ℓ`. The literature has the shape of both (see ranked entries 2, 6, 7) but not the uniformity.

## Wall (d). Unconditional prime ideal theorem error terms

**What the wall is.** The Perron/ψ-rate assembly: `ψ_K(X) = X + error`, with the error small enough for `APDevSmallHyp172`-type inputs.

**In tree.** Main-term ideal counting for all number fields (Phase 90) [T]; the Perron correction and unconditional Mertens-type rate for `ζ` (Phase 163) [T]; vertical/horizontal bound ingredients (Phase 235) [T].

**The honest gap.** A quantitative PIT error for `K_{m,n}` and `F_ℓ` uniform in `ℓ`; equivalently the ZFR + Perron assembly with good constants. The literature's error terms are of the form `x·exp(-c√(log x/(n_K log d_K)))`, which is only `o(x)` for `x` enormous relative to the field's discriminant — again the `ℓ`-aspect obstruction.

---

# Part III — The 8 most promising transferable techniques, ranked

Ranking is by (value for the named walls × availability of literature machinery × formalization feasibility) at HEAD `072ab21`. Class/difficulty are the project's scale, assigned by this lens.

| Rank | Technique | Wall(s) | Class | Difficulty | Key supply |
|---|---|---|---|---|---|
| 1 | Borel–Carathéodory propagation on `log|ζ|` | (a) | 3 | 3 | `[T]` Mathlib BC; `[V]` 2306.13289, 2405.04869, 2206.00819; `[R]` Titchmarsh §3.9, Ingham Ch. II |
| 2 | Effective Chebotarev for Kummer extensions | (c) | 2 | 5 | `[V]` 2110.08911, 1803.02823, 2508.09480; `[R]` Lagarias–Odlyzko 1977 |
| 3 | Explicit Dedekind zeta zero-free regions | (b) | 3 | 4 | `[V]` 1106.1868, 2002.05456, 2506.19319, 1201.3932, 1502.05679 |
| 4 | Log-free zero-density estimates for Dedekind/Hecke | (b),(d) | 3 | 4 | `[V]` 1909.01338, 1201.3932, 1502.05679, 2405.20552 |
| 5 | Deuring–Heilbronn zero repulsion | (b),(c) | 2 | 4 | `[V]` 1201.3932, 1502.05679, 1803.02823, 2509.06390 |
| 6 | Hooley / Murty–Srinivasan Gauss-period method | (c) | 2 | 4 | `[V]` math/0412262, 2105.14012, 2502.19601; `[R]` Hooley 1967, Heath-Brown 1986 |
| 7 | Bilinear forms + large sieve for Kummer characters | (c),(d) | 3 | 5 | `[V]` 2005.11835, 2109.07463; `[R]` Iwaniec–Kowalski Ch. 13–14 |
| 8 | Perron + Hadamard partial fractions with explicit ZFR | (a),(d) | 3 | 3 | `[T]` Phases 189–196, 231–235; `[R]` Titchmarsh Ch. 3, Davenport Ch. 17 |

## Ranked entries

### 1. Borel–Carathéodory propagation on `log|ζ|` — wall (a) [class 3 · difficulty 3]

**What it supplies.** A pointwise `‖ζ'/ζ(σ+iT')‖ ≤ C log²(T+2)` at a good height, by chaining zero-free discs from `Re = 1` (where `|ζ(1+it)| ≥ c/log^B t`) down to `Re = 1/2`. Each step uses `Complex.borelCaratheodory` on `log ζ` with `Re log ζ ≤ log M = O(log T)` and a zero-free disc of radius `≍ 1/log T`; the cost per step is `O(log T)` growth of `M_z`, so `O(log T)` steps give `log|ζ| ≥ -O(log²T)` and Cauchy gives the derivative bound.

**References.** PROVED classical: Titchmarsh §3.9 [R]; Ingham Ch. II [R]. Modern explicit uses of the same tool [V]: Hiary–Leong–Yang, *Explicit bounds for the Riemann zeta-function on the 1-line*, arXiv:2306.13289 [V] ("a theorem of Borel and Carathéodory"); Leong, *Explicit estimates for the logarithmic derivative and the reciprocal of the Riemann zeta function*, arXiv:2405.04869 [V]; Chirre–Simonič–Valås Hagen, *Conditional estimates for the logarithmic derivative of Dirichlet L-functions*, arXiv:2206.00819 [V].

**Feasibility.** Highest: Mathlib already has BC [T], the project has both analytic ingredients (upper and 3-4-1 lower) and the good height [T]; the missing piece is the propagation bookkeeping and the separation discharge. This is the immediate next move.

### 2. Effective Chebotarev for Kummer extensions — wall (c) [class 2 · difficulty 5]

**What it supplies.** An error term `o(π(X))` for primes in a Frobenius class of `Gal(K_{m,n}/ℚ)`, uniformly in the Kummer character index `j`; this is exactly equidistribution of the `S_j`, and hence the Kummer remainder.

**References.**
- Sgobba, arXiv:2110.08911 [V]: proves an **unconditional Chebotarev density theorem for Kummer extensions of number fields** (its stated tool; the paper then counts primes with prescribed order of reductions).
- Thorner–Zaman, *A unified and improved Chebotarev density theorem*, arXiv:1803.02823, ANT 13 (2019) 1039–1068 [V].
- Das–Kadiri–Ng, *An effective version of Chebotarev's density theorem*, arXiv:2508.09480 (2025) [V] (explicit refinement of Lagarias–Odlyzko for all non-rational fields).
- Lagarias–Odlyzko, *Effective versions of the Chebotarev density theorem* (1977) [R].

**In tree.** The degree formula gives `[K_{m,n}:ℚ]` exactly [T]; discriminants/conductors are controlled (Phases 96–97, 227) [T]; PIT for fixed fields [T]; ZFR for `ζ`, `L(χ₃)` [T].

**Honest limit.** The error term of Chebotarev is governed by `exp(-c√(log X/(n log d)))`; with `n ≍ ℓ²` and `log d ≍ ℓ log ℓ`, the saving is negligible until `X` is enormous (`log X ≫ ℓ³ log²ℓ`). The Kummer sums are needed at `X` polynomial in `ℓ`? — if so, plain Chebotarev is useless and the averaged/zero-density route is mandatory. **CONJECTURE:** class 2, difficulty 5: a real new uniform-in-ℓ theorem is needed, not a citation.

### 3. Explicit Dedekind zeta zero-free regions — wall (b) [class 3 · difficulty 4]

**What it supplies.** A zero-free region for `ζ_{F_ℓ}`/`ζ_{K_{m,n}}`/`ζ_{ℚ(ω)}` with explicit constants, the analytic core of any ψ-rate.

**References.** [V] Kadiri arXiv:1106.1868; Lee arXiv:2002.05456 (DOI 10.1016/j.jnt.2020.12.015); Das–Gaba–Lee–Savalia–Wong arXiv:2506.19319; Kadiri–Ng arXiv:1201.3932; Zaman arXiv:1502.05679 (Hecke L, ZFR + Deuring–Heilbronn + density). Also [R] Stark's earlier `1/(2 log d_K)` region for `|Im s| < 1/(2 log d_K)` (improved by Kadiri).

**Honest limit.** All these regions have width `∝ 1/(n_K log d_K + log|Im s|)`; for the cyclotomic family this is `≈ 1/(ℓ log ℓ)`. Unless the project's targets need only `log X ≫ ℓ² log²ℓ`, this is too weak. The transferable part is the *machinery* (explicit formula with a trigonometric polynomial, Deuring–Heilbronn, density), not the final constant.

### 4. Log-free zero-density estimates for Dedekind/Hecke zetas — walls (b),(d) [class 3 · difficulty 4]

**What it supplies.** `N_K(σ,T) ≪ (d_K T)^{A(1-σ)}`-type bounds, which convert a weak pointwise ZFR into strong averaged prime-ideal error terms and feed effective Chebotarev without an exceptional-zero loss.

**References.** [V] Thorner–Zaman, *A zero density estimate for Dedekind zeta functions*, arXiv:1909.01338 (IMRN 2023); Kadiri–Ng arXiv:1201.3932; Zaman arXiv:1502.05679; Thorner–Zaman, *Explicit results on the distribution of zeros of Hecke L-functions* arXiv:1510.08086 [V]; Guth–Maynard, *New large value estimates for Dirichlet polynomials*, arXiv:2405.20552 [V] (`N(σ,T) ≤ T^{30(1-σ)/13+o(1)}` for `ζ`).

**In tree.** Only `N(T) ≪ T log T` (Phase 181/182) [T]. The `σ`-aspect is absent.

### 5. Deuring–Heilbronn zero repulsion — walls (b),(c) [class 2 · difficulty 4]

**What it supplies.** If a real exceptional zero `β` exists, all other zeros are repelled, so effective Chebotarev and ψ-rates become *uniform* again in the `ℓ`-aspect (possibly with a worse constant). This is the standard way to remove the Landau–Page nuisance.

**References.** [V] Kadiri–Ng arXiv:1201.3932 (explicit Deuring–Heilbronn for `ζ_K`); Zaman arXiv:1502.05679; Thorner–Zaman arXiv:1803.02823. For the cyclotomic exceptional-zero question: Ghosh, *Moments of Higher Logarithmic Derivatives and Exceptional Zeros in Cyclotomic Fields*, arXiv:2509.06390 [V] (a zero-free criterion via the second Li coefficient, applied to prime cyclotomic fields).

**Why it matters here.** For `L(s,χ₃)` the only real character is quadratic; for the Kummer characters of prime order `ℓ` over `ℚ(ζ_ℓ)`, only the principal power is real (this was the Wave-1 D4 observation [T: research/wave1/DISC_4_literature.md]). So the exceptional-zero problem is structurally confined to the quadratic factor `L(χ₃)`/`ζ_{ℚ(ω)}` and to `ζ` itself. **CONJECTURE:** the repulsion route will be cleaner for this family than for a generic number field.

### 6. Hooley / Murty–Srinivasan Gauss-period method — wall (c) [class 2 · difficulty 4]

**What it supplies.** Unconditional positive-proportion results for the distribution of the order of `g mod p` (Artin's conjecture) by reducing to counts of primes in Kummer extensions and using a sieve over `p ≡ 1 mod d`. The same object is the distribution of Gauss periods, which are precisely the invariant sums the Phase 235 orbit file studies.

**References.**
- Hooley, *On Artin's conjecture*, J. Reine Angew. Math. 225 (1967) 209–220 [R].
- Heath-Brown, *Artin's conjecture for primitive roots*, Quart. J. Math. Oxford 37 (1986) 27–38 [R].
- Moree, *Artin's primitive root conjecture – a survey*, arXiv:math/0412262 [V].
- Sitaraman, arXiv:2105.14012 [V] (cyclotomic periods ↔ Murty–Srinivasan criterion).
- Goldmakher–Martin–Péringuey, *Refinements of Artin's primitive root conjecture*, arXiv:2502.19601 [V].
- Murty–Naik, *A non-abelian large sieve and Artin's primitive root conjecture*, arXiv:2608.21573 [V].

**Honest limit.** These methods prove density statements, not power-saving equidistribution; they give the right *shape* of unconditional theorem but not a `ψ`-rate.

### 7. Bilinear forms + large sieve for Kummer characters — walls (c),(d) [class 3 · difficulty 5]

**What it supplies.** Direct bounds on `∑_p (powResidueVal p ℓ a)^j` by Vaughan's identity and bilinear forms with Kummer characters, bypassing the L-function uniformity problem.

**References.**
- Iwaniec–Kowalski, *Analytic Number Theory*, AMS Colloq. Publ. 53 (2004), Ch. 13–14 [R].
- Duke–Friedlander–Iwaniec, *Bilinear forms with quadratic characters*, Math. Ann. (1994) [R].
- Balestrieri–Rome, *Average Bateman–Horn for Kummer polynomials*, arXiv:2005.11835 [V] (a new large sieve inequality for Dirichlet characters of exact order `r`).
- Dunn–Radziwiłł, *Bias in cubic Gauss sums: Patterson's conjecture*, arXiv:2109.07463, Annals of Math [V] (cubic large sieve sharp up to `X^{o(1)}` under GRH over `ℚ(ω)`; Kummer's 1846 bias).
- In tree: sharp Dirichlet large sieve (Phase 133) [T], Vaughan/Type-II machinery [T].

**Honest limit.** The large sieve for characters of order `2ℓ` in the `ℓ`-aspect is not in the literature in the uniform form needed; the cubic case already needs GRH for sharpness (Dunn–Radziwiłł). Difficulty 5 is honest.

### 8. Perron + Hadamard partial fractions with explicit ZFR — walls (a),(d) [class 3 · difficulty 3]

**What it supplies.** The vertical `L¹` bound and the explicit formula: `ψ` as a sum over zeros plus the contour integral, with the Hadamard partial fractions of `Ξχ` controlling the zero terms.

**References.** [T] Phases 189–196 (ζ machinery), 231–235 (χ₃ machinery); [R] Titchmarsh Ch. 3; Davenport Ch. 17; Ingham Ch. IV–V.

**Honest limit.** The final summation and Perron assembly are explicitly listed as remaining gaps in `Phase235VerticalL1.lean` [T]. This is the most mechanical of the eight, hence high feasibility but lower strategic value.

---

# Part IV — Bottom line

1. **Novelty.** Of the five spine items, only the complete degree formula is **new mathematics** (a closed form for a special Kummer family; all methods classical). Items 2–5 are **classical theorems** whose value is formalization: Hadamard factorization for `Ξχ`, `1/log` zero-free regions, unit-orbit invariance, and good-height selection are all textbook. This matches the project's own honesty note in `PHASE235_FINAL_REPORT.md` §4 [T].
2. **Where the project's ledger over-rates.** `research/classification/PHASE_LEDGER.md` gives class 1 to the degree formula and to the Hadamard factorization [T]. The literature lens would give the degree formula class 2–3 (new special-family theorem, classical method) and the Hadamard factorization class 3 (formalization of a classical theorem). Class 1 should be reserved for something an expert would cite as a new method or a new general theorem.
3. **Best-supported wall.** (a) Borel–Carathéodory: Mathlib has the theorem, the project has both analytic ingredients and the good height, and the literature is unambiguous. **Evidence** (not proof): this is the highest expected value per Lean effort.
4. **Hardest wall.** (c) equidistribution of Kummer sums in the `ℓ`-aspect: the literature supplies the *shape* (Sgobba's Kummer Chebotarev, Thorner–Zaman, Artin/Gauss-period methods, Dunn–Radziwiłł) but every unconditional error term degrades with `ℓ` because `log d_{F_ℓ} ≍ ℓ log ℓ`. **CONJECTURE:** no citation alone can remove this input; an averaged or density statement is required.
5. **Erdős 479 remains OPEN.** Nothing in this memo proves or refutes it.

---

## Appendix A. References verified this session ([V])

| arXiv | Short title |
|---|---|
| 1106.1868 | Kadiri, Explicit zero-free regions for Dedekind Zeta functions |
| 2002.05456 | Lee, On an explicit zero-free region for the Dedekind zeta-function |
| 2506.19319 | Das–Gaba–Lee–Savalia–Wong, New ZFRs for Dedekind zeta at small and large ordinates |
| 2508.09480 | Das–Kadiri–Ng, An effective version of Chebotarev's density theorem |
| 1201.3932 | Kadiri–Ng, Explicit zero density theorems for Dedekind zeta functions |
| 1502.05679 | Zaman, Explicit estimates for the zeros of Hecke L-functions |
| 1510.08086 | Thorner–Zaman, Explicit results on the distribution of zeros of Hecke L-functions |
| 1803.02823 | Thorner–Zaman, A unified and improved Chebotarev density theorem |
| 1909.01338 | Thorner–Zaman, A zero density estimate for Dedekind zeta functions |
| 1709.09637 | Pierce–Turnage-Butterbaugh–Wood, Effective Chebotarev for families |
| 1312.4463 / 1602.03515 | Grenié–Molteni, Explicit PIT under GRH I, II |
| 2406.08565 | Burgin, A new elementary proof of Landau's PIT |
| 1709.09914 | Grzeskowiak, Explicit bound for the PIT in residue classes |
| 2110.08911 | Sgobba, Divisibility conditions on orders of reductions (Kummer Chebotarev) |
| 1909.07184 | Smith, The monogeneity of Kummer extensions and radical extensions |
| 1905.04966 | Li–Ouyang–Xu–Zhang, ℓ-class groups of fields in Kummer towers |
| math/0412262 | Moree, Artin's primitive root conjecture – a survey |
| 2105.14012 | Sitaraman, Note on Artin's conjecture on primitive roots |
| 2502.19601 | Goldmakher–Martin–Péringuey, Refinements of Artin's primitive root conjecture |
| 2608.21573 | Murty–Naik, A non-abelian large sieve and Artin's primitive root conjecture |
| 2109.07463 | Dunn–Radziwiłł, Bias in cubic Gauss sums: Patterson's conjecture |
| 2005.11835 | Balestrieri–Rome, Average Bateman–Horn for Kummer polynomials |
| 2401.13580 | Bag, Moment of Kummer sums weighted by L-functions |
| 2405.20552 | Guth–Maynard, New large value estimates for Dirichlet polynomials |
| 2306.13289 | Hiary–Leong–Yang, Explicit bounds for ζ on the 1-line |
| 2405.04869 | Leong, Explicit estimates for ζ′/ζ and 1/ζ |
| 2206.00819 | Chirre–Simonič–Valås Hagen, Conditional estimates for (L′/L) |
| 2210.06457 | Khale, An explicit Vinogradov–Korobov zero-free region for Dirichlet L |
| math/0510570 | Kadiri, An explicit zero-free region for Dirichlet L-functions |
| 2509.06390 | Ghosh, Moments of higher log derivatives and exceptional zeros in cyclotomic fields |

## Appendix B. References recalled only ([R])

Standard textbooks, not re-verified this session: Titchmarsh, *The Theory of the Riemann Zeta-Function* (2nd ed., OUP 1986); Davenport, *Multiplicative Number Theory* (3rd ed., GTM 74); Ingham, *The Distribution of Prime Numbers* (1932); Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory* (3rd ed., GSM 163); Montgomery–Vaughan, *Multiplicative Number Theory I* (2007); Lang, *Algebra* (3rd ed.); Washington, *Introduction to Cyclotomic Fields*; Birch, "Cyclotomic fields and Kummer extensions", in Cassels–Fröhlich, *Algebraic Number Theory* (1967); Iwaniec–Kowalski, *Analytic Number Theory* (AMS 2004); Cohen, *A Course in Computational Algebraic Number Theory* (GTM 138); Hooley, *On Artin's conjecture*, J. Reine Angew. Math. 225 (1967); Heath-Brown, *Artin's conjecture for primitive roots*, QJM 37 (1986); Lagarias–Odlyzko, *Effective versions of the Chebotarev density theorem* (1977); de la Vallée Poussin (1896); Hadamard (1893); Dedekind (1878); Kummer (1847).
