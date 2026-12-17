# IDEA_E — Literature / Known Results Lens

**Problem.** Erdős 479: for every `k ≠ 1`, `A(k) = {n ≥ 1 : n ∣ 2^n − k}` is infinite.
**Lens.** What is known in the literature, what of it is already formalized in this
tree, and what new leverage does the literature offer?
**Method / honesty note.** The `websearch` tool failed with HTTP 402 on all three
queries tried ("Erdos 479 n divides 2^n minus k infinite", "2^n n divides Erdős
Graham Oldehoeft", "Kurlberg Pomerance 2^n"). DuckDuckGo returned a bot challenge
and Bing returned encoding-garbled results. What *did* work: direct `webfetch`
of known URLs (erdosproblems.com/479, OEIS A036236) and the arXiv API
(`export.arxiv.org/api/query?...`), whose abstracts are quoted below. The Tang
note PDF (github raw) failed with "unsupported content type: application/octet-stream";
the tree already cites it, so nothing was lost. Statements below are tagged
**[F]** fetched this session (URL/arXiv id given), **[T]** read in this tree,
**[R]** recalled from memory — **[R] items must be re-verified before any Lean
use** (exact hypotheses/exponents are easy to misremember).

**Tree state read.** `erdos-479-research/STATUS.md` (Phases 11–185),
`ProofGen/Erdos479/AGENTS.md`, `research/ROADMAP_Erdos479.md`,
`research/wall1_leads/LEADS_STRUCTURAL.md` + `LEADS_OBSTRUCTIONS.md`.
Headline state **[T]**: Erdős 479 is **OPEN** on
`K_remaining = ℤ ∖ ({0,−1,1} ∪ {±2^i : i ≥ 1})`. Live terminal package
(Phase 171/172, ported to families in Phase 183):
`KMNCharRemainder169 k` (or its split `APDevSmallHyp172` + `KummerCharRemainder172`)
`+ SignedEquidHypFour k` (any `c>0` form suffices downstream) `+ AbcPow10`,
plus finite side `HrAll k`, `DeltaBasePosFour k`, `Even k`, `k ≠ 0,±1`.
138 values of `k` plus parametric families `2·3^e`, `2^s·3`, `2^s·3^(2^j)`
have finite side discharged. Dead packages (proved vacuous/incompatible in
good regime): Phase 141 via `SecondMomentHypFour` (Phases 167–168),
original `AveragedChebotarevHypFour` (Phases 169–170).

---

## (i) Literature findings

### 1. Origin and status of the problem [F][T]
- Erdős–Graham, *Old and New Problems and Results in Combinatorial Number
  Theory* (1980), p. 96: Graham's conjecture that `2^n ≡ k (mod n)` has
  infinitely many solutions `n` for every `k ≠ 1`. Repeated in Guy,
  *Unsolved Problems in Number Theory*, §F10. Source: OEIS A036236
  REFERENCES section [F] (https://oeis.org/A036236).
- The Erdős Problems page (https://www.erdosproblems.com/479) [F] states:
  "Erdős and Graham report that Graham, Lehmer, and Lehmer have proved this
  for `k = 2^i` (`i ≥ 1`), or if `k = −1`, but I cannot find such a paper.
  Tang has written a short note giving a proof for this case" — linking
  Quanyu Tang's note on the `k = 2^i` case. The tree's
  `erdos_479_two_pow` (`ProofGen/Erdos479/SpecialCases.lean:86`) is
  explicitly attributed "Quanyu Tang 2025 / Graham–Lehmer–Lehmer" [T].
- **No paper proving any case beyond `±2^i`, `0`, `−1` was found.** arXiv API
  queries `all:"Problem 479" AND all:Erdos AND all:"divides"` and
  `all:"2^n mod n"` returned 0 results [F]. The problem is open in the
  literature, exactly as in the tree. Any "known easy broader class" hope
  (e.g. "all `k` under GRH") is addressed in §6 below: under GRH the
  *Artin-type* inputs in the tree's route become theorems, but no published
  GRH-conditional proof of Erdős 479 itself was found — the tree's KMN
  route appears to be the only worked-out conditional strategy.

### 2. The `k = 1` exclusion and prime elements [F][T]
- `A(1) = {1}`: smallest-prime-divisor/order argument (OEIS A036236 comment
  by Max Alekseyev) [F]. In tree: `mem_A_one_iff`,
  `ProofGen/Erdos479/Statement.lean:76` [T].
- **Prime elements are finite and explicit:** for prime `p`, `p ∈ A(k) ⟺ p ∣ k − 2`
  (Fermat: `2^p ≡ 2`). In tree: `prime_mem_A_iff`,
  `ProofGen/Erdos479/LocalObstructions.lean:69` [T]. Consequence: infinitude
  *must* come from composite `n` — there is no prime-based shortcut for
  `k ≠ 2`. This is the elementary reason the problem is hard and why every
  route (tree's included) is about composite `n` built from prime pairs/pools.

### 3. OEIS A036236 data [F][T] — evidence, not proof
A036236 is the least `n` with `2^n mod n = k` (note OEIS swaps the roles of
`n` and `k` vs. the tree) [F]. Key data points [F]:
- `a(3) = 4700063497` — the smallest witness for `k = 3` is nearly five
  billion. The tree already formalizes this witness with its factorisation
  `4700063497 = 19 · 47 · 5263229` (`LocalObstructions.lean:93–132`) [T].
  I additionally computed (this session, Python): `ord_19(2)=18, ind_19(2,3)=13`;
  `ord_47(2)=23, ind_47(2,3)=19`; `ord_5263229(2)=5263228=p−1` (2 is a primitive
  root mod the large prime), `ind=893 = 19·47`. So the minimal solution has
  **three** prime factors, the large one being a "primitive-root prime with
  small index 893" — exactly the pair/pool architecture the tree formalizes,
  but with a 3-prime pool, not a pair.
- `a(2)=3, a(4)=6, a(7)=25, a(8)=9` are tiny ([F]); `a(5)=19147, a(9)=2228071`
  are large. Tables to `n = 10000` (Havermann/Hobson) have all terms `> 0`
  except `a(1)=0` [F] — consistent with "every `k≠1` has at least one solution",
  which the tree in fact **proves unconditionally**
  (`exists_gt_one_mem_A`, `LocalObstructions.lean:127`) [T]. No published
  asymptotic for `|A(k) ∩ [1,X]|` was found; heuristically `A(k)` has density
  zero with a Chebotarev-type main term (the tree's `δ`-Euler product is the
  analogue of the Artin density, §5). The extreme variance of minimal
  witnesses (tiny vs. `a(3)`) is evidence that local obstructions at small
  levels dominate: a proof must work for `k` whose first solution is huge.

### 4. Classical elementary families [F][T][R]
- `k = 0`: `n = 2^(m+1)` [T `SpecialCases.lean:25`].
- `k = 2`: every prime, `2^p ≡ 2 (mod p)` [T `:37`]. (Stronger than the
  classical "infinitely many base-2 Fermat pseudoprimes", whose elementary
  proof iterates `n ↦ 2^n − 1` [R]; primality makes iteration unnecessary.)
- `k = −1`: `n = 3^m`, since `3^(m+1) ∣ 2^(3^m) + 1` by LTE-style induction
  [T `:46–81`; these are the "Novák numbers" in the tree's docstring].
- `k = 2^i`, `i ≥ 1` (Graham–Lehmer–Lehmer, reported 1980; no paper found;
  Tang's note reproves it) [F][T]: `n = i·p` with `p ≡ 1 (mod ord_m(2))` via
  Dirichlet (`Nat.exists_prime_gt_modEq_one`) [T `SpecialCases.lean:86`].
- `k = −2^i`, `i ≥ 1` [T]: `NegTwoPow.lean:340`, adapted from `mnn31/erdos-lean`;
  uses base-2 Bang (primitive prime divisor of `Φ_n(2)`) + LTE + iteration
  `n ↦ n·p` with `ord_p(2) = 2(n−i)` from seed `2^i`. This case is *not* in the
  classical Erdős–Graham report as fetched; it is a tree/external contribution
  via Bang's theorem.
- Consolidated in tree: `erdos_479_known_infinite` (`Main.lean:1651`),
  `erdos_479_reduced_to_remaining` (`ClosingReductions.lean:138`) [T].
- **Bang–Zsigmondy** (primitive prime divisor of `a^n − 1`): classical (Bang
  1892, Zsigmondy 1892) [R]; tree proves base 2 (`Phase144Base2Bang.lean`),
  `b ≥ 3` (`Phase143GeneralBang.lean`), base 4 (`Phase139AbcBypass.lean`),
  sole exception `(2,6)` [T]. The deep generalization — **Bilu–Hanrot–Voutier
  (2001) primitive divisors of Lucas/Lehmer sequences** (complete for `n > 30`)
  [R] — is *not* in the tree (see mapping table). BHV is used pervasively in
  exponential Diophantine literature (multiple arXiv abstracts fetched cite
  "the Primitive Divisor Theorem due to Bilu, Hanrot and Voutier" [F]).

### 5. Artin/Hooley theory — the closest published analogue [F]
- Hooley (1967) proved Artin's primitive-root conjecture **under GRH** for
  Dedekind zeta functions of cyclotomic-Kummer extensions, with density
  `δ(u) > 0` an Euler product with an "entanglement" correction factor
  [F: arXiv:2505.05601 abstract, arXiv:2306.04297 abstract].
- Lenstra–Moree–Stevenhagen (arXiv:1112.4816) [F]: the correction factors are
  character sums over the Galois group of the splitting fields of `X^p − r`;
  this gives "non-vanishing criteria for the correction factors" and a
  transparent local-factor computation. **This is the literature counterpart
  of the tree's `DeltaBasePosFour` + `HrAll` finite side**: `HrAll k`
  (Phase 137: no odd prime `q ∣ valGcd k`) is the tree's non-vanishing
  criterion, and the failure of `d2InvAtPrime` invariance at `r ∣ k`
  (wall lead L05) is precisely the entanglement phenomenon LMS compute
  via character sums.
- Fan–Pollack (arXiv:2505.05601) [F]: uniform GRH Artin asymptotic
  `Π(x;g) ~ A(g) x/log x` for `x` larger than any power of `log|g|`, and
  least prime with given primitive root `O(log^19 |g|)` under GRH.
- Järviniemi–Perucca (arXiv:2202.11329) [F]: unified GRH treatment of
  Artin-type problems — a template for stating the tree's conditional
  result as "GRH for the KMN family" rather than custom remainder hypotheses.
- **Cautionary tale [F]:** arXiv:1707.06517 (Carella, "Simple Proof of the
  Primitive Root Conjecture") claims an *unconditional* Artin asymptotic
  identical to Hooley's GRH result. This contradicts the expert consensus
  (unconditional Artin is open; best unconditional results are Gupta–Murty /
  Heath-Brown type partial results [R]). **Do not use.** Flagged here so no
  future phase is spent on it.
- Kurlberg–Pomerance (arXiv:1108.5209) [F]: under GRH, the average of
  `ord_p(g)` over `p ≤ x` is essentially as large as the average Carmichael
  value, with an Euler-product density. Pehlivan (arXiv:1504.01550) [F]
  generalizes to finitely generated subgroups of `ℚ*` under GRH with explicit
  Euler-product density. Relevance: the tree's main-term divergence
  (`mainFour → ∞`, `SectorSplitHypFour`) is an average-order/ sector-density
  statement of exactly this type, for the pair `(4,k)` simultaneously.

### 6. Effective Chebotarev — what GRH would buy, and unconditional substitutes [F]
- Grenié–Molteni (arXiv:1709.07609, v3 corrected) [F]: effective Chebotarev
  under GRH for Dedekind zeta functions, with explicit constants (error
  `≪ √x log(disc·x)`-type, absorbed in their (3.4) misprint note).
- Lagarias–Odlyzko (1977) unconditional effective Chebotarev; improved by
  Thorner–Zaman (arXiv:1803.02823) [F]: unconditional, improves Lagarias–Odlyzko
  uniformly, counts "much smaller primes with arbitrary log-power savings
  even with a Siegel zero", and includes a Chebotarev Brun–Titchmarsh analogue.
- Pierce–Turnage-Butterbaugh–Wood (arXiv:1709.09637) [F]: effective Chebotarev
  for Galois closures of "almost all" fields in a family, *without GRH*,
  by proving a zero-free region for almost all fields in the family
  (Kowalski–Michel-type zero-density for families).
- **Mapping to tree:** the tree proves, unconditionally, ideal counting
  (`idealCountingHyp_proved`, Phase 90) and hence PIT for each *fixed* KMN
  field via continuation+nonvanishing (Phases 77–79) [T] — but with **no
  effective rate** and consumed in `SectorSplitHypFour` as PIT for *all*
  `m,n` simultaneously (`Phase74`/`Phase75`). The literature offers three
  upgrades the tree has not used: (a) explicit GRH errors (GM), (b) fixed-field
  unconditional effective errors with log-power savings (LO/TZ), (c)
  almost-all-fields zero-free regions (PTBW). See Ideas E4, E6, E9.

### 7. Greatest prime factor of `a^n − b` — the abc alternative [F][R]
- Shorey–Tijdeman's survey (arXiv:1612.05438) [F]: greatest prime factor
  results for values of polynomials/exponential sequences, including under
  abc. The classical theorems (Mahler 1933; Shorey–Tijdeman 1976; Stewart
  1977) give lower bounds of the shape `P+(a^n − b) → ∞` with quantitative
  forms `≫ n log n`, and stronger `n^(1+o(1))`-type bounds [R — **exact
  statement must be verified**; this is the single most valuable citation to
  pin down, see Idea E3].
- Xie (arXiv:2611.00075, 2026) [F]: large prime factors of cyclotomic values
  `Φ_r(a,b)` uniformly, e.g. `max_{p∣C} p^{v_p(C)} ≥ (5/16−o(1)) φ(r)^2 log max(a,b)`
  — the kind of result that, specialized, controls new prime divisors of
  cyclotomic factors. (For `4^p − k` there is no cyclotomic factorisation in
  `ℤ`, so Shorey–Tijdeman/Stewart on `a^n − b` is the relevant shape, not Xie.)
- **Why it matters here:** the tree's `AbcPow10` is used for exactly one
  thing — `omegaFour_pos_eventually_of_abcPow10` (`Phase19ABC.lean:102`):
  for large admissible primes `p`, `4^p − k` has a prime divisor `q > p`
  (non-smoothness). Note `ord_p(4) < p < q` then gives `q ∤ ord_p(4)`
  automatically, so `omegaFour k p > 0` *is* the statement
  "`P+(4^p − k) > p` eventually". A verified Shorey–Tijdeman/Stewart bound
  `P+(4^p − k) > p` (indeed `≫ p log p`) would replace an abc-strength
  hypothesis with a 1970s theorem. The tree instead proves the Bang special
  case `k = 4^a` elementarily (`Phase139/142`) — consistent with the
  literature picture that `a^n − 1` is elementary (cyclotomic) while
  `a^n − b` needs linear forms in logarithms / subspace-type arguments.

### 8. Carmichael/pseudoprime constructions — the AGP method [F][R]
- Alford–Granville–Pomerance (1994) proved infinitely many Carmichael numbers
  (Korselt criterion + primes in arithmetic progressions + combinatorial
  subset-product amplification) [R]; Larsen (arXiv:2111.06963, arXiv:2504.09056)
  [F] builds on AGP with quantitative counts and AP refinements.
- Tree counterpart: `coherent_pool_mem_A` (`Phase14CoherentPool.lean:60`) is a
  Korselt-type criterion for `A(k)` (pool `S` of primes, common exponent `E`,
  `∏S ≡ E (mod L)`), and `finite_pool_of_ne_two_pow` (`:100`) proves a
  *fixed-`E`* pool is finite unless `k = 2^E` [T]. AGP's amplification on a
  growing pool is not formalized; the tree's later KMN route subsumes the
  pool idea via split primes but pays with `SignedEquidHypFour` + `AbcPow10`.
  See Idea E1 for the honest gate (the fixed-`E` barrier is real and is
  exactly why levels must grow).

### 9. Negative / search-result findings [F]
- No arXiv paper on Erdős 479 itself, on `|A(k) ∩ [1,X]|` asymptotics, or on a
  GRH-conditional proof of Erdős 479 was found (queries in §1).
- No published density heuristic for `A(k)` beyond the OEIS minimal-witness
  data and the generic Artin-type Euler product picture.
- Carella's claimed unconditional Artin proof (arXiv:1707.06517,
  arXiv:1405.0161) should be treated as **not established** [F abstracts +
  consensus argument in §5].

---

## (ii) Mapping table: known result → formalized in tree?

| # | Known result | In tree? | Exact location / status |
|---|---|---|---|
| 1 | `A(1)={1}` (smallest prime divisor) | **YES** | `ProofGen/Erdos479/Statement.lean:76` `mem_A_one_iff` |
| 2 | `k=0` infinite | **YES** | `SpecialCases.lean:25` `erdos_479_zero` |
| 3 | `k=2` infinite | **YES** | `SpecialCases.lean:37` `erdos_479_two` |
| 4 | `k=−1` infinite (Novák) | **YES** | `SpecialCases.lean:70` `erdos_479_neg_one`; refined in `BoundedSupport.lean:311` |
| 5 | `k=2^i` infinite (Graham–Lehmer–Lehmer; Tang note) | **YES** | `SpecialCases.lean:86` `erdos_479_two_pow` |
| 6 | `k=−2^i` infinite (Bang iteration) | **YES** | `NegTwoPow.lean:340` `erdos_479_neg_two_pow` (via `mnn31/erdos-lean`, Bang base 2) |
| 7 | Every `k≠1` has a solution `n>1` | **YES** | `LocalObstructions.lean:127` `exists_gt_one_mem_A`; consumed `Main.lean:1662` |
| 8 | Prime `p∈A(k) ⟺ p∣k−2` (finiteness of prime elements) | **YES** | `LocalObstructions.lean:69` `prime_mem_A_iff` |
| 9 | OEIS witness `4700063497 ∈ A(3)`, factorisation `19·47·5263229` | **YES** | `LocalObstructions.lean:95` `witness_4700063497_mem_A_three` |
| 10 | Bang–Zsigmondy for `a^n−1`, all bases | **YES** | `Phase144Base2Bang.lean` (base 2), `Phase143GeneralBang.lean` (`b≥3`), `Phase139AbcBypass.lean` (base 4) |
| 11 | Bilu–Hanrot–Voutier primitive divisors of Lucas/Lehmer sequences | **NO** | Only elementary `a^n−1` case (#10); no Lucas-sequence primitive divisor theorem in tree (cf. wall lead L15) |
| 12 | Hooley GRH-Artin asymptotic for cyclotomic-Kummer fields | **PARTIAL** | Components: KMN construction/degree formula `Phase86` `finrank_KMN_eq_arithComplete_final`; split char. `Phase60Assembly.lean` `splitCompletely_KMN_iff_level`, `Phase128SplitChar.lean`. **No** GRH Chebotarev asymptotic for KMN family — named hyps `KMNCharRemainder169`/`APDevSmallHyp172` instead |
| 13 | LMS entanglement character-sum formula + nonvanishing criterion for `δ` | **PARTIAL** | Tree's `DeltaBasePosFour` (`Phase75Delta.lean`) + `HrAll` gcd criterion (`Phase137HrAllClass.lean`), proved at 138 `k` + parametric families (`Phase145/147/140`, ported `Phase183FamilyPort.lean`). General LMS local-factor formula at `r∣k` **not** formalized |
| 14 | Effective Chebotarev under GRH, explicit constants (Grenié–Molteni) | **NO** | Tree has custom bridges (`Phase95–99`) but no GM statement/error term |
| 15 | Unconditional effective Chebotarev (Lagarias–Odlyzko; Thorner–Zaman) | **PARTIAL** | Fixed-field PIT (no rate) via `Phase90` `idealCountingHyp_proved` + Phases 77–79 chain. No effective error term, no Siegel–Walfisz-range uniformity |
| 16 | PIT for `ζ_K`, fixed `K` | **YES** | `Phase79` `primeIdealTheoremHyp_of_idealCountingHyp`, discharged upstream by Phase 90 counting (consumed in `Phase171CorrectedMaster.lean:165`) |
| 17 | Kurlberg–Pomerance average order (GRH); Pehlivan subgroup density | **NO** | Tree's substitutes: conditional BV (`Phase166BV.lean` `BVChi166` from named hyp), sector density via KMN (`Phase74/75` under ∀-PIT). No average-order theorem |
| 18 | Shorey–Tijdeman / Stewart greatest prime factor `P+(a^n−b)` | **NO** | Tree uses `AbcPow10` (`Phase19ABC.lean:40`, `:102`) for non-smoothness of `4^p−k` instead; Bang route only for `k=4^a` (`Phase139/142`) |
| 19 | AGP Carmichael infinitude (Korselt + pool amplification) | **PARTIAL** | Korselt-type criterion `Phase14CoherentPool.lean:60` `coherent_pool_mem_A` + fixed-pool finiteness barrier `:100`. AGP combinatorial amplification **not** formalized |
| 20 | Fan–Pollack uniform GRH Artin / least primitive root bound | **NO** | No counterpart in tree |
| 21 | PTBW almost-all-fields zero-free region | **NO** | Tree's ZFR campaign is for `ζ` only (Phases 150–185), unconditional weak width `β=5/8`; no fixed-field/family ZFR |
| 22 | Carella unconditional Artin claim (arXiv:1707.06517) | **NO — correctly excluded** | Not accepted literature; see §5 caution |
| 23 | OEIS A036236 dataset (minimal witnesses to 10⁴) | **PARTIAL** | Tree numerics at `k=6,10` for `SignedEquidHypFour` (Phases 125/130, inconclusive); witness #9 above. No systematic A036236 import/mining |

---

## (iii) Ranked ideas (literature lens; NEW = not already a wall lead)

Ranking is by (hypothesis-removal value × feasibility). Cross-references to
`research/wall1_leads/` leads (L# = LEADS_OBSTRUCTIONS, L0# = LEADS_STRUCTURAL)
show where an idea is genuinely distinct vs. literature-powered upgrade of an
existing lead.

### E1 (Rank 1). Replace `AbcPow10` by Shorey–Tijdeman/Stewart greatest-prime-factor bound
- **Description.** `omegaFour k p > 0` for large admissible `p` is exactly
  "`4^p − k` has a prime factor `> p`" (§7). Verify the precise classical
  theorem (Mahler/Shorey–Tijdeman/Stewart) giving `P+(a^n − b) > n` — in
  fact `≫ n log n` or better — for fixed `a,b` and prime `n=p` large, with
  the needed exceptions listed. Then: (a) formalize the *implication*
  "`P+(4^p−k) > p` eventually ⟹ `omegaFour_pos_eventually`" (nearly free:
  `q > p > ord_p(4) ≥ 1` gives `q ∤ ord_p(4)`), and rewire the Phase 171/183
  masters to consume a named `GreatestPrimeFactorHyp k` instead of `AbcPow10`;
  (b) long-term, formalize/prove the GPF bound itself or cite it as a
  literature theorem with a precise reference.
- **Why NEW.** Wall leads treat `AbcPow10` as immovable ("no unconditional
  substitute known", ROADMAP Phase 135; LEADS_STRUCTURAL L15 only discusses
  Bang for `k=4^a`). The abc proof in `Phase19ABC.lean` goes through
  `rad(4^p−k) ≤ primorial p` — a *smoothness* statement — which is precisely
  what GPF theorems rule out unconditionally. The tree never searched the
  `a^n−b` GPF literature (Shorey–Tijdeman survey arXiv:1612.05438).
- **Impact.** High: removes the only *conjectural* (abc-strength) input from
  the terminal package, leaving GRH-strength analytic inputs, which are at
  least standard. Conditional theorem becomes "GRH-family ⟹ Erdős 479".
- **Effort.** S for step (a) rewiring + statement pinning; L/XL for (b)
  (linear forms in logarithms is a Mathlib-absent edifice).
- **Next Lean step.** Bibliographic: extract exact Shorey–Tijdeman/Stewart
  statement (bound, exceptions, `a=4,b=k` specialization) from primary
  sources; then add `GreatestPrimeFactorHyp` def + `omegaFour_pos_eventually_of_gpf`
  in a Phase183-style file, and a master variant with `AbcPow10` replaced.

### E2 (Rank 2). Hooley–LMS Möbius-signed reformulation: kill `SignedEquidHypFour` + norm remainder
- **Description.** Current route bounds `Σ_p Σ_χ ‖T_p(χ)‖` (absolute values),
  and Phases 167–168 *prove* Cauchy–Schwarz/second-moment cannot close.
  Hooley's Artin proof instead writes the count via Möbius inversion over
  `d ∣ ord_p(4)` (levels `d`, not just prime `ℓ`), so the error is a
  *signed* sum of Chebotarev counts in `ℚ(ζ_d, 4^{1/d}, k^{1/d})` with
  `μ(d)` weights — no equidistribution hypothesis, no absolute values.
  Formalize the exact μ-identity for the hit indicator `νFour` at fixed
  `(p,q)`, define `HooleyRemainder k` (signed, GRH-strength), and prove
  `HooleyRemainder ⟹ WeakSignedEquidFour168 k c` for some/all `c>0` under a
  named GRH-family hypothesis. Test the corrected main term at `ℓ=3`
  against Phase 169's correction (the `1/6` vs `1/9` discrepancy is the
  canary).
- **Why NEW.** Phase 169's expansion is over prime levels with character
  norms; wall leads L2/L3 only simplify signs at `ℓ=3`/general `ℓ` within
  that norm framework. The Möbius-over-all-`d` signed identity (Hooley;
  LMS character-sum form, arXiv:1112.4816) plus keeping signs through the
  assembly is not in the tree.
- **Impact.** High: potentially replaces *two* custom terminal hypotheses
  (`KMNCharRemainder169`, `SignedEquidHypFour`) by one standard-shaped
  "GRH for KMN Dedekind zetas + Hooley averaging" package (cf. E6).
- **Effort.** M for the μ-identity (pure Finset/Möbius over divisors of
  `ordFour p`); L for the signed assembly.
- **Next Lean step.** Prove, for fixed admissible `p` and prime `q ∣ 4^p−k`,
  `indicator(q ≡ a_p mod d_p) = (1/φ(d_p)) Σ_{d∣d_p} μ(d)·(normalised count)`
  in the LMS character-sum form; sanity-check coefficients at `d_p = 6`
  against `Phase170NotAvgCheb` numerics before any assembly.

### E3 (Rank 3). Fixed-field Chebotarev only: shrink `SectorSplitHypFour`'s ∀-PIT to the finite Delta base (Siegel–Walfisz range)
- **Description.** `sectorSplitHypFour_of_deltaBasePosFour` (Phase 75)
  consumes PIT for **all** KMN fields `K_{m,n}`. But `DeltaBasePosFour` is
  positivity of a *finite* base sum over primes `P` (currently `{2,3}` or
  primes of `k`), and `UBAveragedHypFour` already lets the cutoff `y₀`
  grow (`∀ε ∃y₀`). Literature: fixed-field effective Chebotarev
  (Lagarias–Odlyzko / Thorner–Zaman, arXiv:1803.02823) gives log-power
  savings for each fixed field, and Siegel–Walfisz-range uniformity for
  levels `ℓ ≤ (log X)^A`. Reformulate: `SectorSplitHypFour` from PIT at
  levels in the finite base `P` only (+ Phase 129 tail for `ℓ > y₀`),
  instead of ∀`m,n` PIT. The tree's Phase 90 counting already gives
  fixed-field PIT unconditionally (no rate), so the *lower-bound* side
  (positive-density sector) may need no uniformity at all.
- **Why NEW.** Wall leads pursue uniform ψ-rates (L1, L5–L8) and sharp ZFR
  (Phases 150–185) for the *upper-bound* side. Nobody has audited whether
  the *lower-bound* (divergence) side needs uniformity: the δ-Euler product
  converges, so fixed levels already contribute a positive-density sector.
  This rebalances effort away from the sharp-width campaign.
- **Impact.** Medium-high: could retire the ∀-PIT consumption and decouple
  `SectorSplitHypFour` from Phases 177–185 entirely.
- **Effort.** M (audit Phase 75 proof: which levels' PIT are actually used;
  restate with `∀ ℓ ∈ P` PIT + tail).
- **Next Lean step.** Read `sectorSplitHypFour_of_deltaBasePosFour`
  (`Phase75Delta.lean:1963`) and produce the level-usage ledger; gate:
  if only base levels are used, restatement is mechanical.

### E4 (Rank 4). LMS entanglement local factor at `r ∣ k` ⟹ `DeltaBasePosFour k` for all `k` with `HrAll k`
- **Description.** The obstruction in wall lead L05 is exactly at primes
  `r ∣ k`, where `d2InvAtPrime` invariance fails. LMS (arXiv:1112.4816)
  compute the local factor at such primes as a character sum over
  `Gal(ℚ(ζ_r, 4^{1/r}, k^{1/r})/ℚ(ζ_r))` (entanglement), with a
  non-vanishing criterion. Transport that computation: prove
  `deltaSumOver k (insert r P) = localFactorAtK_r(k) · deltaSumOver k P`
  for `r ∣ k` via the four-state `arithC` sum (`Phase75Delta.lean:494–517`
  already has `arithC_mul_left/right/both_prime`), with the LMS character
  sum identifying the local factor and `HrAll k` (Phase 137 gcd criterion)
  as the non-vanishing condition.
- **Why NEW.** Wall lead L05 proposes proving the local formula by
  redoing casework; LMS supply the *formula and its positivity criterion*
  on a plate, and identify `HrAll` as that criterion — neither the formula
  nor the identification is in the tree. (Honest overlap: this is the
  literature-powered version of L05, ranked below E1–E3 because L05 is
  already tracked.)
- **Impact.** High if positive: `DeltaBasePosFour` for all `k≠0` removes
  `DeltaBasePosFour` from every master and extends finite-side coverage
  from 138 values to all `k` with `HrAll`.
- **Effort.** L (core local computation at `r ∣ k`).
- **Next Lean step.** Computational: evaluate LMS local factor for
  `r ∣ k` in the Python mirror (`research/phase75/computational/delta_check.py`)
  for `k` up to a few hundred, confirm positivity pattern, then formalize
  the `r ∣ k` insertion formula for one prime (`r=3`, `3∣k`) as pilot.

### E5 (Rank 5). Standard-hypothesis master: GRH for KMN zetas (Grenié–Molteni form) + Hooley averaging
- **Description.** Restate the live master with literature-standard inputs:
  "GRH holds for `ζ_{M4(ℓ,k)}` and `ζ_{Mk(ℓ,k)}` for all primes `ℓ`" plus
  finite side, concluding `(A k).Infinite` for even `k`. Use Grenié–Molteni
  (arXiv:1709.07609) explicit error term `O(√X · log(disc·X))` per level as
  the named input shape, Hooley averaging over `ℓ` (E2) to sum errors, and
  the tree's existing bridges (Phases 95–99, 128–129, 169 corrected mains,
  174 grouping, 176 conversion) to assemble. Deliverable is a conditional
  theorem a number theorist would recognize as "GRH ⟹ Erdős 479 (even `k`,
  finite side)", paralleling Hooley's "GRH ⟹ Artin".
- **Why NEW.** Tree hypotheses are custom-shaped (`KMNCharRemainder169`
  with `O(X/log²X)` remainder, `APDevSmallHyp172`), shaped by what the
  internal ζ-campaign can feed. No statement in tree has GRH-for-ζ_KMN as
  hypothesis with a literature error term.
- **Impact.** Medium-high (clarity + replaces 2–3 custom hyps by 1 standard
  one; also makes E2's signed route the natural consumer of GM errors).
  Does not by itself prove infinitude.
- **Effort.** L. Gate: summability of GM errors over `ℓ ≤ √X log X` —
  `disc(KMN_ℓ)` grows superexponentially in `ℓ` (`ℓ^{O(ℓ)}`), so naive
  per-level GM errors diverge; Hooley averaging/family cancellation is
  essential and must be checked on paper first (this is the same wall as
  Phase 166's "BV does not imply AC" verdict, now in GRH dress).
- **Next Lean step.** Paper computation (no Lean): sum GM error
  `√X log|disc_{KMN(ℓ)}|` over `3 ≤ ℓ ≤ √X log X` using Phase 96/97
  discriminant-prime control; decide whether Hooley-signed summation
  (E2) rescues it. Only then formalize.

### E6 (Rank 6). AGP/Korselt pool amplification at Siegel–Walfisz levels (direct construction bypassing `ωFour`)
- **Description.** Build solutions directly as products of pool primes
  (Korselt-type `coherent_pool_mem_A`, Phase 14) instead of via prime
  divisors of `4^p − k`. Pool = primes splitting in KMN at levels
  `ℓ ≤ (log X)^A` (fixed-field Chebotarev per level, E3) with coherent
  disc-log condition; amplify by AGP subset-product combinatorics to get
  many distinct `n = ∏S ∈ A(k)` with `∏S ≡ E (mod L)`.
- **Why NEW.** Tree's Phase 14 has the criterion and the fixed-`E`
  finiteness barrier, and Phase 126 scouted "T/adjoin/self-log stall" —
  but the AGP amplification step (many subsets of a large pool hitting a
  prescribed residue class modulo `L`, with `L` growing slowly) was never
  attempted at Siegel–Walfisz levels. If it works, `SignedEquidHypFour`
  and `AbcPow10` both disappear (no `4^p − k` prime divisors involved).
- **Impact.** Potentially highest (a genuinely different construction),
  but feasibility is gated (see below).
- **Effort.** L. **Gate (must pass on paper first):** the pool needs a
  common exponent `E` with `2^E ≡ k` at every pool prime and
  `ord_p(2) ∣ L` — for a *fixed* `E` the pool is finite
  (`finite_pool_of_ne_two_pow`). So `E` and `L` must grow with the pool;
  the question is whether at levels `ℓ ≤ (log X)^A` one gets enough
  coherent primes before `E,L` blow up. The `k=3` minimal witness
  (3-prime pool, `E=893`, §3) is the test case.
- **Next Lean step.** Computational (Python, evidence only): for `k=6,10`
  (tree's capstones), search for coherent pools at levels `ℓ ≤ 50` with
  growing `E`; measure pool size vs. `E,L` growth. No Lean until the
  growth question is answered numerically.

### E7 (Rank 7). Fixed-level `ℓ=3` summation switch (cubic Chebotarev + AP duality)
- **Description.** Restrict admissible primes to the sector `3 ∣ ord_p(4)`
  (and `3 ∣ ord_p(k)`, same disc-log mod 3). Swap the double sum:
  `Σ_p Σ_{q∣4^p−k} χ(q) = Σ_q χ(q)·#{p : 4^p≡k (mod q), p adm.}` — the inner
  count is primes in arithmetic progressions (Mathlib PNT-AP), the outer
  character is a *fixed* cubic character, so the deviation is a fixed-field
  (`ℚ(ζ₃,∛4,∛k)`) Chebotarev count, not a uniform-in-`ℓ` estimate.
  Phase 170 shows no *fixed-modulus* Dirichlet character decides cubic
  residuacity (`mod 9` counterexample p=43 vs 7) — but cubic reciprocity /
  fixed-field Chebotarev does, and `ℚ(ζ₃)` is cyclotomic (in Mathlib).
- **Why NEW.** Tree attacks `ℓ=3` only as an obstruction (Phase 170
  `¬AveragedChebotarev` conditional); wall lead L2 weakens the `ℓ=3`
  character sum to `|Re S₁|`. Restricting the *whole construction* to the
  `ℓ=3` sector + summation switch + fixed-field Chebotarev is new.
- **Impact.** Medium: could give unconditional (modulo fixed-field PIT
  formalization + E1) infinitude for those even `k` with nonempty `ℓ=3`
  sector — a first unconditional family beyond `±2^i` *if* the restricted
  main term diverges.
- **Effort.** M–L. **Gate:** numerically check restricted main divergence
  `Σ_{p≤X, 3∣d_p, adm} 1/φ(d_p) → ∞` at the Phase 125/130 scale for
  `k=6,10` (inconclusive at Phase 130 for the full sum — the restricted
  sum is smaller, so this gate may well fail; record honestly).
- **Next Lean step.** Python numerics on the restricted main term +
  formalize the summation-switch identity for fixed cubic `χ`
  (pure Finset double counting).

### E8 (Rank 8). PTBW almost-all-fields route for KMN levels
- **Description.** Pierce–Turnage-Butterbaugh–Wood (arXiv:1709.09637)
  prove effective Chebotarev for almost all fields in suitable families
  without GRH, via zero-density estimates for the family. If KMN fields
  (as `ℓ` varies) fit a PTBW-admissible family, then all but exceptionally
  few levels have effective Chebotarev unconditionally; exceptional levels
  contribute negligibly to δ (Euler product) and can be absorbed by the
  `∀ε∃y₀` cutoff.
- **Why NEW.** Tree's analytic campaign is `ζ`-only (Phases 150–185) plus
  conditional BV; family zero-density (Kowalski–Michel method) for KMN
  fields is unexplored in tree.
- **Impact.** Medium (speculative): could replace GRH-strength uniform
  inputs by "almost all `ℓ`" unconditional ones in E5/E3.
- **Effort.** XL (new analytic machinery; likely multi-phase even to scope).
- **Next Lean step.** Paper check only: do KMN fields over primes `ℓ` satisfy
  PTBW family hypotheses (discriminant counting, conductor bounds from
  Phase 96/97)? Write the scoping memo before any Lean.

### E9 (Rank 9). OEIS A036236 mining: architecture census of minimal witnesses
- **Description.** Factor `a(k)` for `k ≤ 10⁴` (Havermann/Hobson tables,
  OEIS links) and census: number of prime factors of minimal solutions,
  their levels (`ord_p(2)` prime factors), disc-log coherence, largest-prime
  primitive-root frequency (as in `k=3`: `5263229`). Test three hypotheses:
  (i) minimal solutions match the tree's pair `(p,q)` architecture;
  (ii) they need 3+ prime pools (as `k=3` does); (iii) they use composite
  levels `ℓ` (tree's general `K_{m,n}` degree formula, Phase 86, already
  supports composite `m,n` — but the sector machinery is prime-`ℓ` only).
  Also fit first-solution size against tree's `δ_k` prediction where
  available.
- **Why NEW.** Tree numerics (Phases 125/130) measure `SignedEquidHypFour`
  ratios at `k=6,10` only, verdict inconclusive. A036236 mining tests the
  *construction architecture*, not just the hypothesis.
- **Impact.** Low-medium (evidence), but cheap and could redirect E6/E7.
- **Effort.** S (computation) + S (write-up).
- **Next Lean step.** Python census script under `research/` (no Lean
  changes); if composite levels dominate minimal witnesses, propose a
  composite-level sector variant as a follow-up idea.

### E10 (Rank 10). Bibliographic hygiene: kill two misdirections
- **Description.** (a) Do not cite/use Carella arXiv:1707.06517
  (unconditional Artin claim) anywhere — consensus-invalid (§5).
  (b) Record that "Kurlberg–Pomerance 2^n" searches return average-order
  papers (arXiv:1108.5209, math/0405120), *not* Erdős 479 results — the
  suggestive author match is a red herring; their GRH average-order
  *method* (Euler-product densities for `ord_p(2)`) is the usable part
  (already reflected in E3/E5), their theorems are not about `A(k)`.
  Add both as standing notes in `STATUS.md`/roadmap so future phases do
  not spend time re-deriving or mis-citing them.
- **Why NEW.** Neither warning is in the tree; the Carella paper is
  exactly the kind of hit a literature search surfaces.
- **Impact.** Low (negative), Effort S. **Next step:** two-paragraph
  note appended to the next phase report.

---

## (iv) Best three

1. **E1 — Greatest prime factor in place of `AbcPow10`.** The only
   abc-strength input in the terminal package guards a statement
   (`P+(4^p−k) > p` eventually) that is a classical theorem shape
   (Shorey–Tijdeman/Stewart) about `a^n−b`. Cheapest high-value move in
   the whole list: pin the exact citation, rewire the master to a named
   GPF hypothesis (S effort), and the conditional package becomes
   GRH-strength throughout. Gate is bibliographic precision, not new math.

2. **E2 — Hooley–LMS signed Möbius reformulation.** Phases 167–168 proved
   the current absolute-value/second-moment framework *cannot* close;
   Hooley's 1967 framework (signed μ over all levels `d`, LMS character-sum
   form) is the published alternative that avoids exactly that trap.
   The μ-identity is elementary Finset algebra (M effort) and its `ℓ=3`
   coefficients can be checked against Phase 169/170 corrections before
   committing to assembly.

3. **E3 — Fixed-field (finite-level) Chebotarev for the sector lower bound.**
   The ∀`m,n` PIT consumption in Phase 75 is very likely overkill: δ is a
   convergent Euler product, so finitely many levels already give a
   positive-density sector, and the tree already has fixed-field PIT
   (Phase 90). Auditing the level-usage of
   `sectorSplitHypFour_of_deltaBasePosFour` is M effort and could decouple
   the divergence half of the problem from the entire sharp-ZFR campaign
   (Phases 177–185), concentrating remaining effort on the upper-bound half
   where uniformity is genuinely needed.

Runner-up: **E6** (AGP pool amplification) — highest ceiling, but gated on
the growing-`E` coherence question that the `k=3` witness suggests is
tight; E9's census is the cheap way to de-risk it.
