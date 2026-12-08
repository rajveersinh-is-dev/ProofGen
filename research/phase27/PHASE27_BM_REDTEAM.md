# Phase 27 (S3) — BM (Arbitrary Bounded Coefficients) Plan: Red-Team Audit

**Scope.** Audit of the Phase-27 plan to (1) define, for base 4,

```lean
BMHypFour k : Prop :=
  ∀ β : ℕ → ℂ, (∀ q, ‖β q‖ ≤ 1) →
    IsLittleO atTop (fun X => ∑ p ∈ admLeFour k X, ∑ q ∈ bigPrimeDivsFour k p,
      β q * ((if q ≡ discLogFour k p [MOD ordFour p] then (1:ℂ) else 0)
        - (Nat.totient (ordFour p) : ℂ)⁻¹))
      (fun X => ((mainFour k X : ℝ) : ℂ)),
```

(2) derive `HTADFour` by specializing `β ≡ 1`, (3) assess strength/heuristic
truth of the uniform-`β` version, (4) assess restricted coefficient classes
(fixed Dirichlet characters; functions of `q mod M`, `M` fixed), and
(5) formalization pitfalls. Base 4 throughout; the base-2 (`Two`) analogues
are parallel but were not scratch-compiled here (Four-only, as instructed).

**Deliverable.** This file only. No repo Lean file was edited and no
`lake build` was run. Scratch Lean checks were compiled with
`lake env lean <tempfile>` against the current tree (Appendix A); they verify
formalization patterns, they are not repo theorems. A truncated numeric
experiment (§2.5, Appendix B) was run in scratch Python; it is not a delivered
artifact. The lead must still run `lake build` + `#print axioms` after
formalizing (`AGENTS.md` §3–4).

**Independence note.** At audit time `research/phase27/` contained no S2 BM
file (only the Phase-27 seed-6 artifacts); the `e_q` analysis in §2 is S3's
own, as instructed, and does not depend on S2's (unseen) version.

**Labels.** `[CONFIRMED]` = survives with evidence; `[SCRATCH]` = compiled by
S3 in a temp file; `[HEURISTIC-FALSE]` = false at the natural random-model
scale, not a proof of falsity; `[PLAUSIBLY TRUE (conditional)]` = true under
stated heuristic inputs; `[SCOPE]` = true only in a narrower scope than
stated. `[AUDIT]` = read/grep of repo or pinned Mathlib.

## 0. Executive verdict

| # | Item | Verdict |
|---|---|---|
| 1 | Specialization algebra at `β ≡ 1`: per-prime `Σ_q (1[q≡a_p] − φ⁻¹) = ((ν_p:ℝ):ℂ) − ((main_p:ℝ):ℂ)`, summed identity, and `BMHypFour ⟹ HTADFour` | **[CONFIRMED]** `[SCRATCH]` exit 0, both the ModEq-indicator and ZMod-indicator forms (App. A). The per-prime identity needs **no admissibility hypothesis at all** — do not add `hp` (§1) |
| 2a | `BMHypFour ⟹ HTADFour` as a logical implication | **[CONFIRMED]** `[SCRATCH]` (§1.3). Cheap, one specialization + `Complex.norm_real` conversion |
| 2b | Strength: BMHyp (arbitrary `β`) vs HT-AD | **Strictly stronger** `[CONFIRMED]` at schema level: abstract one-pair-per-stage countermodel (§2.1) satisfies HT-AD with `β≡1` but fails for the aligned `β`. Note the quantifier subtlety: BMHyp is `∀β` *pointwise* little-o (threshold may depend on `β`), not uniform-in-`β` rate (§2.2, §4) |
| 2c | Heuristic truth of arbitrary-`β` BMHyp | **[HEURISTIC-FALSE]** — adversarial alignment gives `Σ_q |C_q(X)| ≍ Θ(Main)`, model ratio `→~2` (truncated ratios 1.4–1.9, §2.5), **not** `o(Main)`. Mechanism: most pairs are globally private singletons; each contributes `|c| ≈ 2/φ_p` in expectation after sign alignment, summing to `≈2·Main`. A single fixed `β` supported on private `q`'s realizes this (§2.4) — so this is not merely an `X`-dependent envelope artifact. Not a proof of falsity for actual `k` (that would need a private-mass lower bound — deep) |
| 3a | Restricted class: `β = χ`, `χ` a Dirichlet character mod fixed `m` | Principal `χ₀` does **not** contain `β≡1` for `m>1`: `χ₀(q)=1` iff `(q,m)=1`, else `0`. The `χ₀`-twist differs from HT-AD by an **eventually constant** `C_{k,m}` (only pairs with `q∣m`, `p<q≤m` — finite). So `χ₀`-version `+ Main→∞ ⟹` HT-AD; without `Main→∞` only "HT-AD modulo constant" **[SCOPE]** (§3.1). `m=1` is exact. Nonprincipal-only class does **not** imply HT-AD (abstract Fourier countermodel) |
| 3b | Restricted class: `β(q)=f(q mod M)`, fixed `M≥1` | Contains `β≡1` **exactly** (`f≡1`); implies HT-AD exactly `[SCRATCH]` (§3.3, App. A); **[PLAUSIBLY TRUE (conditional)]** — finite-dimensional, fluctuation `O(√Main)`, provided `Main→∞` and the `a_p mod g` bias term `B_r = o(Main)` (§3.2). This is the recommended class. Caveats: `M=1` degenerates to HT-AD itself; `M=0` degenerates to arbitrary `β` (false) — instantiate a fixed `M≥3` |
| 4 | Formalization pitfalls | §4: quantifier order is fine for specialization; main traps are `Finset.sum_filter` direction, indicator form (ModEq vs ZMod cast), `open Classical` decidability matching, junk `φ=0` cases (handled, no `NeZero` needed), and naming ("uniform" overstates the proven quantifier shape) |

**Bottom line.** The derivation `BMHypFour ⟹ HTADFour` is correct and cheap,
but the arbitrary-`β` hypothesis is heuristically **false** — blackmailing
`β` per-`q` buys `Θ(Main)`, not cancellation. Do **not** adopt arbitrary-`β`
BMHyp as a route to HT-AD. If a BM-shaped package is wanted, adopt the
fixed-modulus periodic class `BMRespHypFour k M` (§3.3/§4.3): it contains
`β≡1` exactly, is plausibly true (conditional on the §3.2 bias vanishing),
and remains strictly stronger than HT-AD by finitely many twists. Either way
the analytic content stays open; a docstring must say so.

Notation (base 4). `d_p = ordFour p`, `φ_p = Nat.totient d_p`,
`a_p = discLogFour k p`, `ℬ_p = bigPrimeDivsFour k p`, `ω_p = #ℬ_p`,
`ν_p = nuFour k p`, `m_p = mainTermFour k p = ω_p/φ_p` (`Phase15HDBridge.lean:57-95`),
`Main(X) = mainFour k X`, and the per-pair coefficient

```
c_{p,q} := 1[q ≡ a_p (MOD d_p)] − 1/φ_p   ∈  {1 − 1/φ_p, −1/φ_p}  (real).
```

For fixed `q` write `e_q = ord_q(4)` and, when it exists, `α_q ∈ [0,e_q)` with
`4^{α_q} ≡ k (mod q)`; then for primes `p`,

```
q ∣ 4^p − k   ⟺   p ≡ α_q (MOD e_q)      (if α_q exists; else never),
```

(the Phase-26 sieve identity, `PHASE26_OFFDIAG.md:57-61`). Swapping the finite
double sum over `q`,

```
S_β(X) := Σ_{p≤X} Σ_{q∈ℬ_p} β(q)·c_{p,q}  =  Σ_q β(q)·C_q(X),
C_q(X) := Σ_{adm p≤X, q∈ℬ_p} c_{p,q}        (finite support in q for fixed X;
                                             p<q always, so C_q(X) freezes
                                             once X ≥ q−1).
```

HT-AD is `S_1(X) = ((νSum−Main:ℝ):ℂ) = o(Main)` (`HTADFour`,
`Phase23HTAD.lean:306-307`; `HTADFour_iff_AvgCharHypFour`,
`Phase24AvgChar.lean:330-342`).

## 1. Specialization algebra at `β ≡ 1` — [CONFIRMED] `[SCRATCH]`

### 1.1 Per-prime identity (both indicator forms, no admissibility)

Scratch-compiled (App. A, exit 0), for **all** `k p` with no hypothesis:

```lean
theorem perPrime_bm_one_ModEq {k : ℤ} {p : ℕ} :
    (∑ q ∈ bigPrimeDivsFour k p,
      ((if q ≡ discLogFour k p [MOD ordFour p] then (1 : ℂ) else 0)
        - (Nat.totient (ordFour p) : ℂ)⁻¹))
      = ((nuFour k p : ℝ) : ℂ) - ((mainTermFour k p : ℝ) : ℂ)
```

and the ZMod-cast-indicator variant with
`if ((discLogFour k p : ℕ) : ZMod (ordFour p)) = (q : ZMod (ordFour p)) then 1 else 0`
in place of the ModEq `if`. Components, as prompted:

- **Indicator sum `= ν_p`.** ModEq form: `hitPrimeDivsFour` *is* the filter of
  `bigPrimeDivsFour` by `q ≡ discLogFour k p [MOD ordFour p]`
  (`Phase15HDBridge.lean:63-68`), so
  `Σ_{q∈ℬ} 1[q≡a_p] = Σ_{q∈hit} 1 = (ν_p : ℂ)`. Lean route that compiled:
  `unfold nuFour hitPrimeDivsFour; rw [← Finset.sum_filter]; simp`.
  **Direction trap (hit in scratch draft 1):** `Finset.sum_filter` states
  `∑_{filter} = ∑_{if}`, so turning the `if`-sum into the filter-sum needs
  `← Finset.sum_filter`; the forward direction fails to find its pattern
  (the RHS is a cast card, not a sum, at that point). `simp` then closes via
  `Finset.sum_const`/`nsmul_eq_mul`.
- **ZMod form.** Convert first with the repo `hfilter` pattern
  (`Phase15HDBridge.lean:214-227`, copied identically in
  `Phase24AvgChar.lean:58-71`): `hitPrimeDivsFour k p` equals the filter by
  cast equality `((a_p:ℕ):ZMod d_p) = (q:ZMod d_p)`, proved by
  `Finset.filter_congr` + `ZMod.natCast_eq_natCast_iff` in both directions
  (using `.symm` of `Nat.ModEq`). Then `← Finset.sum_filter; simp` as above.
  Recommendation: state the BM summand with the **ModEq** indicator (matches
  the `hitPrimeDivsFour` definition verbatim, no conversion needed); keep the
  ZMod form only if a later orthogonality rewrite wants it.
- **Constant sum `= mainTermFour` cast.** `Σ_{q∈ℬ} (φ_p:ℂ)⁻¹ = ω_p·φ_p⁻¹` by
  `Finset.sum_const`, `nsmul_eq_mul`; and
  `((mainTermFour k p : ℝ):ℂ) = (ω_p:ℂ)/(φ_p:ℂ)` by `push_cast` after
  unfolding `mainTermFour`/`omegaFour` (`Phase15HDBridge.lean:60-77`), closed
  by `div_eq_mul_inv`. **No `NeZero d_p` / admissibility needed:** at the junk
  `φ_p = 0` both sides are `0` (`0⁻¹=0` in ℂ, `x/0=0` in ℝ), and `field_simp`
  (which would demand `φ≠0`) must be avoided — `div_eq_mul_inv` is
  unconditional in a field. The scratch proofs use `Finset.sum_sub_distrib`
  first, then the two computations, then `push_cast; ring` for the cast of
  `ν_p`. Axioms: standard three (App. A).

S3 stresses the last point because the orthogonality identity
`nuFour_sub_mainTermFour_eq` (`Phase24AvgChar.lean:35-39`) *does* need
admissibility (unit `a_p`, `NeZero d_p`); the BM specialization identity does
not — it is pure finite-sum algebra against the *definitions* of `ν, main`.
Do not attach `hp : p ∈ admissibleFourPrimes k` to the per-prime lemma.

### 1.2 Summed identity and HT-AD derivation

Also scratch-compiled (App. A, exit 0), with scratch-suffixed defs
`BMDoubleSumFourS`, `BMHypFourS` (the prompt's shapes verbatim):

```lean
theorem bm_one_eq_cast {k : ℤ} (X : ℕ) :
    BMDoubleSumFourS k (fun _ => 1) X
      = (((nuSumFour k X - mainFour k X : ℝ)) : ℂ) := by
  unfold BMDoubleSumFourS nuSumFour mainFour
  rw [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  simp only [one_mul]
  exact perPrime_bm_one_ModEq

theorem HTADFour_of_BMHypFourS {k : ℤ} (h : BMHypFourS k) : HTADFour k := by
  have h1 := h (fun _ => 1) (fun q => by simp)   -- ‖(1:ℂ)‖ ≤ 1
  unfold HTADFour
  rw [Asymptotics.isLittleO_iff] at h1 ⊢
  intro c hc
  filter_upwards [h1 hc] with X hX
  rw [bm_one_eq_cast] at hX
  rwa [Complex.norm_real, Complex.norm_real] at hX
```

Notes: the summed cast pattern is Phase 24's (`Phase24AvgChar.lean:304-314`),
except the per-prime step there needs `hp` from `mem_admLeFour_iff` while
ours does not. The complex-to-real conversion is Phase 24's
`HTADFour_iff_AvgCharHypFour` proof shape (`:330-342`):
`Asymptotics.isLittleO_iff` on both sides + `Complex.norm_real`
(`‖((x:ℝ):ℂ)‖ = ‖x‖`) on both norms; no `Main → ∞` is needed for *this*
conversion (the `isLittleO_iff` bound form absorbs `Main X = 0` junk),
contrast §3.1. Then existing chains take over unchanged:
`HTADFour ⟹ SignedEquidHypFour` (`Phase23HTAD.lean:313-323`) and the complete
conditional chains (`:404-412`).

## 2. Strength audit: arbitrary `β` is strictly stronger and heuristically false

### 2.1 Strictness at schema level — abstract countermodel

`BMHyp ⟹ HTAD` (§1.2) is strict as an implication between hypothesis
*schemas*: HT-AD controls only the single linear functional `S_1`, BMHyp
controls every coefficient weighting. Countermodel at the level of the data
`(main_p, c_{p,q})` the statements quantify over: one pair per stage `n`,
`main = 1` per stage (so `Main(N)=N`), `c_n = (−1)^n`. Then
`S_1(N) ∈ {0,−1} = o(N)` (HT-AD holds) but with `β(q_n) = (−1)^n`
(`|β|=1`), `S_β(N) = N ≠ o(N)`. So no proof of `HTAD ⟹ BMHyp` from HT-AD
alone can exist; any such proof must use arithmetic coupling between distinct
`q`'s beyond HT-AD. (This is a sequence-level countermodel, not actual
`4^p−k` data — same scope as the Phase-22/23/25/26 countermodels.)

### 2.2 Quantifier shape: "uniform" is a misnomer — [SCOPE]

`BMHypFour k := ∀ β, (∀q, ‖βq‖≤1) → S_β =o[atTop] MainCast` is
**pointwise in `β`**: for each `β` and each `ε>0` the little-o threshold
`X₀(β,ε)` may depend on `β`. It does *not* assert
`sup_{‖β‖≤1} ‖S_β(X)‖ = o(Main(X))` (uniform rate). The envelope
`A(X) := Σ_q |C_q(X)|` below is that uniform quantity
(`A(X) = sup_β |S_β(X)|` for `β` allowed to depend on `X`, §2.3).
Consequences: (i) calling BMHyp "uniform Bombieri–Vinogradov" overstates it;
(ii) `A(X) ≍ Θ(Main)` alone refutes only the uniform-rate version, not BMHyp
itself — §2.4 closes this gap with a single fixed `β`. (Formalization-wise
the specialization in §1.2 is unaffected: `β≡1` is one fixed `β`.)

### 2.3 The envelope `A(X) = Σ_q |C_q(X)|`: exact sup, model size `≈2·Main`

For fixed `X` the `q`-support is finite, complex `c_{p,q}` are real, and
choosing `β_X(q) = conj(sign(C_q(X)))` (with `β_X(q)=0` if `C_q(X)=0`) gives
`|S_{β_X}(X)| = Σ_q |C_q(X)|`; triangle gives `≤` for all `β`. Hence
`sup_{‖β‖≤1} |S_β(X)| = A(X)` exactly (sup over `X`-dependent `β`; cf. §2.2).

Random-model estimate. Treat hit indicators `I_{p,q} = 1[q≡a_p]` as
independent Bernoulli(`1/φ_p`) (the Poisson/Binomial model used throughout
Phases 21–26; `E[c_{p,q}]=0`, `Var = (1/φ_p)(1−1/φ_p)`). For a **singleton**
`t_q := #{p : q ∈ ℬ_p} = 1` with unique pair `(p,q)`:

```
E|c_{p,q}| = (1−1/φ_p)(1/φ_p) + (1/φ_p)(1−1/φ_p) = 2·(1/φ_p)(1−1/φ_p).
```

For general `q`, with `μ_q := Σ_{p∈P_q} 1/φ_p` (`P_q` = contributing `p`'s),
`E|C_q| ≤ ~2μ_q` (equality-scale for `μ_q ≪ 1`; for `μ_q ≫ 1` Gaussian
reduction `E|C_q| ≈ √(2μ_q/π)`), and `Σ_q μ_q = Σ_p ω_p/φ_p = Main(X)`
exactly. So `A(X)` is `Θ(Main)` iff a positive main-weighted fraction of
pairs are singletons (or more generally `μ_q=O(1)`), with model ratio
`A/Main → 2·(singleton main-mass fraction) − (Gaussian reduction on
multi-`p` `q`'s) − Σω_p/φ_p²/Main` (the last term from the `(1−1/φ_p)`
factors; it is `o(1)` if main-weighted `φ_p → ∞`, i.e. if `Main→∞` with
legacy small-`φ` mass negligible — the standing heuristic regime).

Split by `e = e_q = ord_q(4)` (correcting the prompt's shorthand):

- **`e ≤ E₀` fixed.** Such `q` are prime divisors of `∏_{e≤E₀}(4^e−1)` —
  finitely many `q` (per `e`, primes with `ord_q(4)=e` divide `Φ_e(4)`).
  Each contributes only for `p<q`, a finite `p`-set. Total contribution to
  `A(X)` is `O_{E₀,k}(1)`, hence `o(Main)` *conditional on* `Main→∞`
  (itself open unconditionally; conditional in the repo's chains via
  abc + reciprocal divergence). Rigorous given definitions `[PAPER]`.
- **`e > X`.** AP spacing `e>X` allows **at most one** adm `p≤X` per `q`
  (the prompt's "at most one `p` per `q`" is correct only with this scope:
  `e>X` for the `p≤X` window, resp. `e≳q` globally — note `e∣(q−1)/2`
  since `4` is a square mod `q`, so `e≤(q−1)/2`). Contribution is exactly
  `|c_{p,q}|`; miss terms are `1/φ_p` (tiny), hit terms `1−1/φ_p≈1`.
  Expected total `≈2·Main_{e>X}` by the singleton computation.
- **`E₀ < e ≤ X` (intermediate).** Not negligible in pair *count* (see
  §2.4), but a pair `(p,q)` is still typically a singleton in the `p≤X`
  window: conditioned on the pair existing, the expected number of *other*
  adm `p'≤min(X,q)` in the same residue class `α_q mod e` is
  `λ_q ≈ π_adm(min(X,q))/φ(e)` (for unit `α_q`; `0` if `gcd(α_q,e)>1`
  beyond tiny `p`). For most pairs `λ_q<1` (large `e`, or `q` just above
  `p` with `π_adm(q)` small), so `t_q=1` with high probability.

Truncated numerics (§2.5) confirm singleton dominance at reachable scales:
at `X=2·10⁴`, `Q=2·10⁵`, `573` truncated pairs sit on `530` distinct `q`
(`k=36`), `496` pairs singleton-w.r.t.-window.

### 2.4 The fixed-`β` witness: private `q`'s (closes the §2.2 gap)

Define `q` **globally private** if exactly one adm `p` (over all `p<q`)
has `q∈ℬ_p`. Let `p(q)` be that `p`, `c_q^* = c_{p(q),q} ∈ {1−1/φ, −1/φ}`.
The fixed coefficient function

```
β_priv(q) = sign(c_q^*)  if q globally private (and c_q^*≠0), else 0
```

satisfies `‖β_priv‖≤1` and, with **no cancellation** (all terms ≥0, and
private contributions never change once `X≥p(q)`):

```
S_{β_priv}(X) = Σ_{private q : p(q)≤X} |c_q^*|   (monotone ↑ in X).
```

So if private pairs carry a positive main-weighted fraction `θ>0` of
`Σ|c|`-mass, then `S_{β_priv}(X)/Main(X) → ~2θ·(1−o(1)) > 0` under the model
— BMHyp fails for this single fixed `β`. Why `θ>0` heuristically: a typical
prime divisor `q` of `4^p−k` (size-biased by `1/q` over `q≤4^p`) has
`log q` at scale `≳√p` (median of `loglog q` is half of `loglog 4^p`) and
`ord_q(4)` typically large (order of a heuristically random group element:
`(q−1)/2` divided by a small factor `s`, since `4=2²`). The AP
`α_q mod e_q` below `q` then has `≈s` candidate integers; each is adm prime
with probability `≈ c/log q → 0`, so no second adm `p'` exists with high
probability. Small-`e_q` `q`'s (the only systematic source of collisions)
are exactly the finite-per-`e` primitive divisors of §2.3. Truncated exact
check (§2.5): `447/530` distinct truncated `q` (`k=36`, `84%`) and
`120/134` (`k=18`, `90%`) are globally private (all candidate `p<q`
enumerated exactly), carrying `78%`/`80%` of truncated pairs.

Expected size, for comparison: `E|S_{β_priv}| ≈ Σ_{private pairs} (2/φ_p)(1−1/φ_p)
≈ 2·Main_priv ≈ 2θ·Main`. Note the prompt's speculation "could sum exceed
Main ~ loglog easily" is right in conclusion but the mechanism is weighted,
not counting: there are `≍X` singleton pairs, but miss terms weigh `1/φ_p`,
so the sum is `Θ(Main)` with constant `≈2θ∈(1,2]` — exceeding `o(Main)` by a
constant factor, not by an order of magnitude. (Truncated ratios 1.3–1.9
below, `θ`- and legacy-`φ`-reduced.)

### 2.5 Truncated computation [COMPUTED truncated, scratch]

Method (App. B): `q≤Q=2·10⁵`, adm `p≤X≤2·10⁴`, `k∈{36,18}`. For each prime
`q` compute `e_q=ord_q(4)`, `α_q` by BSGS; candidates `p<q`, `p≡α_q (mod e_q)`,
adm-checked exactly; `C_q(X)` accumulated over truncated pairs
(`q∈ℬ_p`, `q≤Q`); `A_Q(X)=Σ_q|C_q(X)|`; `MainQ(X)=Σ ω_Q(p)/φ_p`;
`Main_μ(X)=Σ μ_p/φ_p` with the Phase-26 model `μ_p=log(p·log4)−log(log p)`
(exact `φ_p` census). Globally-private mass enumerated exactly for `q≤Q`
(all `p<q`). Every pair powmod-verified.

`k=36` (`573` pairs, `530` distinct `q` at `X=2·10⁴`; `447` private):

| X | MainQ | A_Q | A_Q/MainQ | sing/MainQ | priv/MainQ | priv/Main_μ |
|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 3.290 | 4.699 | 1.428 | 1.414 | 1.367 | 0.798 |
| 5,000 | 3.555 | 4.964 | 1.396 | 1.367 | 1.322 | 0.599 |
| 10,000 | 3.666 | 5.075 | 1.384 | 1.332 | 1.305 | 0.536 |
| 20,000 | 3.725 | 5.134 | 1.378 | 1.309 | 1.295 | 0.480 |

`k=18` (`150` pairs, `134` distinct `q`; `120` private):

| X | MainQ | A_Q | A_Q/MainQ | sing/MainQ | priv/MainQ | priv/Main_μ |
|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 0.967 | 1.842 | 1.905 | 1.905 | 1.866 | 0.649 |
| 5,000 | 1.067 | 1.942 | 1.820 | 1.783 | 1.770 | 0.500 |
| 10,000 | 1.077 | 1.952 | 1.813 | 1.767 | 1.761 | 0.435 |
| 20,000 | 1.094 | 1.969 | 1.800 | 1.750 | 1.746 | 0.392 |

Reading (caveats are load-bearing):

- `A_Q/MainQ` and private/MainQ are **stable** `≈1.3–1.9`, nowhere near
  `→0`. Both numerator and denominator are truncated to the same pair set,
  dominated by legacy small-`φ_p` primes (at these `X`, most main-weight is
  early `p`); the stability is the point — per-pair alignment contributes
  the same `~2/φ_p`-vs-`1/φ_p` rate as `Main` itself.
- Ratios to `Main_μ` *fall* (`0.80→0.48`, `0.65→0.39`) — an artifact of
  fixed `Q`: `Main_μ` counts model pairs with `q>Q` in the denominator
  while `A_Q`/private omit exactly those pairs from the numerator. Adding
  the missing pairs (model: private at the same rate, each adding
  `≈2/φ_p` to the numerator and `1/φ_p` to `Main`) restores a
  `Θ(1)` ratio `≈2θ`. This extrapolation is a model statement, not data.
- `ν_Q` (truncated hits) is `2` (`k=36`) / `1` (`k=18`) throughout — the
  truncated adversarial mass is almost all *miss* terms `1/φ_p` aligned by
  `β=−1`. That is the cleanest illustration that alignment, not hits,
  drives `Θ(Main)`: even with essentially no hits, `Σ_q|C_q|` is `≍Main`.

**Verdict §2: [HEURISTIC-FALSE].** Arbitrary-`β` BMHyp should be treated as
false at natural scale (envelope `A(X)≍Θ(Main)`, model `A/Main→2`; fixed
private `β` realizes `≈2θ·Main`). This is not a proof for actual `k` —
proving it would require lower bounds on private main-mass comparable in
difficulty to lower bounds on `ω_p` — but no analytic route should be built
on the premise. HT-AD itself (`β≡1`) remains plausibly true under the same
model (`Σ_p D_p` mean `0`, variance `≈Main`, typical `√Main = o(Main)`) and
open.

## 3. Restricted coefficient classes

### 3.1 Fixed Dirichlet character mod `m`: principal character differs by a constant — [SCOPE]

Let `χ₀ = (1 : DirichletCharacter ℂ m)`. By `MulChar.one_apply` (the repo's
`charSumFour_one` route, `Phase15HDBridge.lean:170-176`) plus
`ZMod.isUnit_iff_coprime`, for prime `q`: `χ₀((q:ZMod m)) = 1` if
`(q,m)=1`, else `0`. So `χ₀` **is not** `β≡1` for `m>1` (it vanishes at
`q∣m`). The defect is nevertheless finite:

```
D(X) − S_{χ₀}(X) = Σ_{adm p≤X} Σ_{q∈ℬ_p, q∣m} c_{p,q}      (¬coprime ⟺ q∣m, q prime)
```

Pairs with `q∣m` have `q≤m` and `p<q≤m`: finitely many, all included once
`X≥m`. Hence the defect is **eventually constant** `C_{k,m}` (bound
`|C_{k,m}| ≤ Σ_{q∣m} q ≤ m²` crudely; typically `0` or tiny — for `p>m`
every `q>p>m` is coprime to `m`, exactly the prompt's "eventually-ish").
Consequences, precisely:

- `S_{χ₀} = o(MainCast)` + `Tendsto (mainFour k) atTop atTop` ⟹ HT-AD.
  (Constant `=o(MainCast)` iff `MainCast→∞` when constant `≠0`:
  `Asymptotics.isLittleO_const_left` — `(fun _ => c) =o[l] g ↔ c=0 ∨
  Tendsto (norm∘g) l atTop`, Mathlib `Lemmas.lean:423-427`; here
  `‖((Main:ℝ):ℂ)‖ = Main` eventually/nonneg.)
- Without `Main→∞`: only "HT-AD modulo constant", `D(X) = C_{k,m} + o(Main)`.
  Abstract countermodel to the bare implication: `Main≡1`, `S_{χ₀}≡0`,
  `C=1` gives `D≡1`, and `o(1)` from a constant target forces `→0`.
- In the repo's complete chains `Main→∞` is *already* an assumption
  (abc + `Σ_{P_k}1/p=∞` ⟹ `Tendsto mainFour`, Phases 20–21), so a lead
  integrating a character hypothesis *into those chains* may discharge it;
  a standalone `HTADFour_of_BMCharHyp` lemma must carry it explicitly.
- `m=1`: `χ₀(q)=1` for all `q` (trivial ring), defect `0` — exact, but
  formalizing `IsUnit (q:ZMod 1)` is needless friction vs. §3.3.
- **Nonprincipal-only classes do not imply HT-AD.** If the class is
  `{χ≠1 mod m}` twists only, abstract countermodel: distribute stage mass
  uniformly over the `φ(m)` unit classes mod `m` — every `χ≠1` twist sums
  `Σ_a χ(a)=0` while the principal component (HT-AD) is full-size. Finite
  Fourier on `(Z/m)^×`: the unit indicator has `χ₀`-coefficient `1` and all
  others `0`, so excluding `χ₀` loses exactly the needed component.

Each nonprincipal twist individually is heuristically `o(Main)`
(fluctuation `O(√Main)`; bias §3.2, same equidistribution caveat), so the
*all-characters-mod-`m`* hypothesis (fixed `m`) is plausibly true — but its
HT-AD derivation needs the `Main→∞` input above.

### 3.2 Periodic classes: bias formula when `gcd(d_p,M)>1` (the real caveat)

Fix `M≥1`, unit class `r mod M`, `C^{(r)}(X) = Σ_{q≡r(M)} C_q(X)`.
`∀f` bounded periodic vanishing ⟺ each `C^{(r)}=o(Main)` (finite classes;
sup over `f` is `Σ_r|C^{(r)}|` by aligning phases per class).

Mean-field bias. For adm `p`, model `q mod lcm(d_p,M)` uniform over units
(`φ(lcm)` classes; `φ(lcm(d,M)) = φ(d)φ(M)/φ(g)`, `g=gcd(d,M)`, primewise).
Exactly one residue mod `lcm` satisfies `q≡a_p (d)` and `q≡r (M)` if
`a_p≡r (mod g)`, else none (CRT). Hence, with `m_p=ω_p/φ_p`,

```
E[contribution of p to C^{(r)}]
  = ω_p·[ 1[a_p≡r (mod g)]/φ(lcm) − 1/(φ(M)φ_p) ]
  = (m_p/φ(M))·( φ(g)·1[a_p≡r (mod g)] − 1 ).
```

For `g=1` this is `0` identically. For `g>1` it is `m_p·δ_{p,r}` with
`δ=O(1)` depending on `a_p mod g`. Summed bias:

```
B_r(X) = Σ_{adm p≤X} (m_p/φ(M))·(φ(g_p)·1[a_p≡r (mod g_p)] − 1),  g_p=gcd(d_p,M).
```

Fluctuation around bias: per-pair variance `≤` (conditional hit prob)
`= φ(g_p)/φ_p` on compatible classes, `0` else; summed variance
`≤ Σ_p m_p·φ(g_p)/φ(M) ≤ Main`, typically `≈Main/φ(M)`-scale. So
`C^{(r)} = B_r + O_p(√Main)` heuristically. Periodic hypothesis (fixed `M`)
is thus plausible **iff** `B_r=o(Main)` for all `r`, i.e. iff `a_p mod g`
is asymptotically equidistributed over `(Z/g)^×` under `m_p`-weights along
`{p : g∣d_p}` for each `g∣M`, `g>1` (Chebotarev-type heuristic in the
`Q(ζ_g, 4^{1/g}, k^{1/g})` Frobenius — generically expected, not automatic;
a special algebraic relation between `k` and `M` could bias it and kill
that `M`). Same caveat, in character form, for §3.1 twists: bias of `χ`
is nonzero only for characters induced from some `g∣d_p`, reducing to
`Σ_{p:g∣d_p} m_p·χ(a_p mod g)/φ(g)`.

Numeric bias check (scratch, App. B; `μ_p`-weighted and `ω_Q`-weighted
versions of `B_r` above, exact `a_p,d_p,φ_p`):

| k | M | r | B_r/Main_μ at X=1k→20k | B_r (μ) at X=1k→20k |
|---|---|---|---|---|
| 36 | 3 | 1 | −0.043 → −0.027 | −0.243 → −0.275 |
| 36 | 4 | 1 | −0.015 → −0.007 | −0.083 → −0.067 |
| 18 | 3 | 1 | +0.136 → +0.082 | +0.379 → +0.397 |
| 18 | 4 | 1 | −0.013 → −0.014 | −0.035 → −0.069 |

Absolute biases essentially **saturate** (tail increments `≈0.03`/`0.02`
over `10³→2·10⁴` while `Main_μ` grows `5.6→10.1` / `2.8→4.9`): consistent
with a finite legacy imbalance plus equidistributed tail, i.e.
`B_r=O(1)=o(Main)` in the `Main→∞` regime. At reachable `Main` (~5–15)
`√Main` fluctuations are still `~30%` of `Main` — plausibility is
asymptotic, same as HT-AD itself.

### 3.3 Recommendation: fixed-modulus periodic class

The class `β(q) = f((q : ZMod M))` for fixed `M≥1`, `f:ZMod M→ℂ`:

- **(a) contains `β≡1` exactly** (`f≡1`; no unit/junk cases — contrast
  Dirichlet `χ₀`), so HT-AD derivation is exact and `Main→∞`-free
  `[SCRATCH]` (App. A: `HTADFour_of_BMRespHypFourS`, exit 0);
- **(b) is plausibly true** for each fixed `M` (§3.2: finite-dimensional,
  bias `B_r` conjecturally `O(1)`, fluctuation `O(√Main)=o(Main)` as
  `Main→∞`), and strictly stronger than HT-AD iff `φ(M)>1` (abstract
  countermodel: mass in one residue class with cancelling total);
- subsumes all Dirichlet twists mod `M` (as `f(a)=χ(a)`, `f=χ₀`-exactified
  by defining `f≡1` on nonunits too where wanted).

Degeneracies to avoid in naming/use: `M=1` ⇒ only constant `f`, hypothesis
*equivalent* to HT-AD (repackaging, zero gain — say so if used); `M=0` ⇒
`ZMod 0 = ℤ`, `f(q)` arbitrary in `q`, hypothesis = arbitrary-`β` BMHyp
(heuristic-false). Instantiate a fixed `M≥3` (e.g. `M=4`: only `g=4`
nontrivial bias — `g=2` is trivial since `φ(2)=1` — and numerics above show
the smallest bias; `M=3` is the simplest nontrivial case).

Classes that contain `β≡1` but are **not** recommended: `β(q)=F(ord_q(4))`
arbitrary `F` — infinite partition; per-`e` groups are finite (`q∣Φ_e(4)`)
and typically single-pair, so alignment by `e` reproduces §2.4
(heuristic-false). `β(q)=q^{it}`, `∀t` — contains `1` at `t=0`, each fixed
`t` plausibly true (variance `Main`), but infinite-dimensional, no
finite-class reduction, and `rpow`/phase cast friction in Lean; dominated
by the periodic class. Finite-support and `β→0`-type classes do not contain
`1` and imply nothing.

## 4. Formalization pitfalls and recommended package

### 4.1 Quantifier / `IsLittleO` shape

- Put `∀ β` (resp. `∀ f`) **outside**, `IsLittleO` inside, as in §1.2:
  thresholds depending on `β` are then automatic and specialization is
  one application. Do not write a uniform-rate form
  (`∀ε, ∃X₀, ∀β, …`) — that is `A(X)=o(Main)`, a different (and
  heuristic-false) proposition; if ever stated, name it distinctly
  (e.g. `BMUniformHypFour`) and never conflate with BMHypFour (§2.2).
- Bound shape: `∀ q, ‖β q‖ ≤ 1` (resp. `∀ a, ‖f a‖ ≤ 1`). At `β≡1` the
  side proof is `fun q => by simp`. Avoid `∃ C, ∀q, ‖βq‖≤C` (specialization
  still fine but the hypothesis class then includes rescalings — harmless
  for derivation, muddier for the truth discussion) and avoid
  `Metric.closedBall` membership (simp friction).
- RHS cast: `(fun X => ((mainFour k X : ℝ) : ℂ))`, matching `AvgCharHypFour`/
  `MVHypFour` (`Phase24AvgChar.lean:294-302`, `Phase25MV.lean:52-60`) so
  `congr_left`-style reuse applies. Conversion to real HT-AD via
  `isLittleO_iff` + `Complex.norm_real` (scratch §1.2), no `Main→∞` needed
  here (contrast §3.1, where it *is* needed).

### 4.2 Indicator and cast finesse

- Use ModEq indicator `(if q ≡ discLogFour k p [MOD ordFour p] then (1:ℂ) else 0)`
  (verbatim `hitPrimeDivsFour` predicate) — §1.1/§1.2 scratch-compiled.
  ZMod-cast indicator works too but costs the `hfilter` conversion
  (`ZMod.natCast_eq_natCast_iff`, both directions, `ModEq.symm`).
- Write the indicator directly in `ℂ`; do **not** use
  `((if … then 1 else 0 : ℕ) : ℂ)` (extra `push_cast` through `ite`).
- `Finset.sum_filter` direction: `←` to turn `if`-sum into filter-sum (§1.1).
- Keep `open Classical` as in every repo module of this tower
  (`Phase24AvgChar.lean:33`): it supplies the `DecidablePred` instances that
  make `Finset.sum_filter`/`erase` rewrites match the definitions'. Without
  it, instance mismatch is the expected failure mode (compile-caught).
- `φ` junk: `(Nat.totient (ordFour p) : ℂ)⁻¹` with no `NeZero` side-goal;
  close the constant-sum step by `push_cast` + `div_eq_mul_inv`, never
  `field_simp` (§1.1). Per-prime lemma takes **no** `hp`.
- `β≡1` as `(fun _ => 1)`, not `(1 : ℕ → ℂ)`: after `sum_congr`,
  `simp only [one_mul]` (plus beta) closes against the per-prime lemma as
  compiled; `Pi.one_apply` otherwise.
- Scratch file shape that compiled: `module` + `public import
  ProofGen.Erdos479.Phase25MV` + `@[expose] public section` (App. A).
  `#print axioms` prints `choice` short for `Classical.choice` under
  `open Classical` (Phase-25 precedent) — standard three, no `sorryAx`
  in the final scratch runs.

### 4.3 Recommended Lean package for the lead (exact shapes; derivation [SCRATCH]-verified)

Placement: new Phase-27 module importing `Phase25MV` (transitively
`Phase24→23→15`), `open Classical` retained. Remove `S` suffixes.

```lean
/-- Periodic-mod-M BM double sum. WARNING: arbitrary-β analogue is
heuristically FALSE (Phase 27 S3 §2); this restricted (fixed M) form is
plausibly true conditional on Main→∞ + a_p-mod-g equidistribution (§3.2)
and remains OPEN. -/
noncomputable def BMRespDoubleSumFour (k : ℤ) (M : ℕ) (f : ZMod M → ℂ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeFour k X, ∑ q ∈ bigPrimeDivsFour k p,
    f (q : ZMod M) * ((if q ≡ discLogFour k p [MOD ordFour p] then (1 : ℂ) else 0)
      - (Nat.totient (ordFour p) : ℂ)⁻¹)

def BMRespHypFour (k : ℤ) (M : ℕ) : Prop :=
  ∀ f : ZMod M → ℂ, (∀ a, ‖f a‖ ≤ 1) →
    Asymptotics.IsLittleO Filter.atTop (BMRespDoubleSumFour k M f)
      (fun X => ((mainFour k X : ℝ) : ℂ))

theorem HTADFour_of_BMRespHypFour {k : ℤ} (M : ℕ) (h : BMRespHypFour k M) :
    HTADFour k
  -- f ≡ 1; per-prime identity unconditional (§1.1); cast summed identity;
  -- isLittleO_iff + Complex.norm_real. [SCRATCH]-verified (App. A).
```

Checklist deltas: (a) instantiate fixed `M≥3` when *using* the hypothesis
(`M=1` ≡ HT-AD; `M=0` ≡ arbitrary `β` — docstring must warn); the
implication lemma itself is valid for all `M` (even `0`) since it only uses
`f≡1`. (b) If arbitrary-`β` `BMHypFour` is formalized at all (comparison
only), docstring must state "premise heuristically false (`A(X)≍Θ(Main)`,
Phase 27 S3 §2); logical comparison only", mirroring the `err=o` warning
precedent (`Phase24AvgChar.lean:380-384`). (c) Base-2 duplication, if
wanted, must redo §1 checks against `bigPrimeDivsTwo`/`hitPrimeDivsTwo`
(parallel `hfilter` at `Phase23HTAD.lean:193-206`; not scratch-audited
here). (d) After formalizing: `lake build` exit 0, zero `sorry` warnings,
`#print axioms` standard three only (`AGENTS.md` §3–4).

## 5. Top risk

**Top risk — formalizing arbitrary-`β` BMHyp and reporting
`BMHyp ⟹ HTAD` as progress.** The implication is a one-line specialization
(§1), but the premise is heuristically false by `Θ(Main)` (§2): adversarial
`β` aligns the `≍X` singleton pairs at `2/φ_p` expected mass each. This is
the `err=o`/MV-L2 trap one level up — a true theorem with a false premise.
Runner-up risks: (i) mistaking the pointwise-`∀β` little-o for a uniform
rate (§2.2) when comparing to Bombieri–Vinogradov-shaped statements;
(ii) the Dirichlet-principal slip — deriving "HTAD" from `χ₀ mod m`
without the `Main→∞` input, where the honest conclusion is HT-AD modulo
the constant `C_{k,m}` (§3.1); (iii) periodic-class bias `B_r` when
`gcd(d_p,M)>1` (§3.2) — the only place the recommended restricted hypothesis
could fail for a special `(k,M)`, and it is checkable only heuristically
(Chebotarev equidistribution of `a_p mod g`), not in Lean today.

## Appendix A. Scratch verification (S3, temp files; no `lake build`)

Environment: Windows, repo root, `lake env lean <file>`; files under
`C:\Users\davea\AppData\Local\Temp\opencode\phase27_s3\` (outside repo, not
deliverables). Header: `module` + `public import ProofGen.Erdos479.Phase25MV`
+ `@[expose] public section`, namespace `ProofGen.Erdos479`, `open Classical`.

| File | Contents | Result |
|---|---|---|
| `bm_scratch.lean` | `perPrime_bm_one_ModEq`, `perPrime_bm_one_ZMod` (with `hfilter` via `ZMod.natCast_eq_natCast_iff`), `BMDoubleSumFourS`, `BMHypFourS`, `bm_one_eq_cast`, `HTADFour_of_BMHypFourS`; `#print axioms` ×4 | **exit 0**. Output (verbatim): `'ProofGen.Erdos479.perPrime_bm_one_ModEq' depends on axioms: [propext, choice, Quot.sound]` — same line for `perPrime_bm_one_ZMod`, `bm_one_eq_cast`, `HTADFour_of_BMHypFourS` (`choice` = `Classical.choice` short under `open Classical`). First draft exit 1: forward `Finset.sum_filter` pattern not found in both per-prime proofs — fixed with `← Finset.sum_filter` (§1.1); the failing draft's `sorryAx` lines are superseded by this final run |
| `resp_scratch.lean` | copy of the above + `BMRespDoubleSumFourS`, `BMRespHypFourS`, `bmResp_one_eq_cast`, `HTADFour_of_BMRespHypFourS`; `#print axioms` ×6 | **exit 0**, standard three axioms ×6 (same printed form) |

Key compiled steps (for the formalizer): `Finset.sum_sub_distrib`;
`rw [← Finset.sum_filter]; simp` (indicator sum); `Finset.sum_const,
nsmul_eq_mul` + `push_cast` + `div_eq_mul_inv` (constant sum; no `NeZero`);
`Complex.ofReal_sub`, `Complex.ofReal_sum` ×2, `← Finset.sum_sub_distrib`
(summed cast); `Asymptotics.isLittleO_iff` + `Complex.norm_real` ×2
(complex→real HT-AD); bound side-goal at `β≡1`/`f≡1`: `by simp`.

## Appendix B. Numeric experiment (S3 scratch Python; truncated)

Script: `bm_numeric.py` (temp dir as App. A; not a deliverable). Computes,
for `k∈{36,18}`, `Q=2·10⁵`, adm `p≤2·10⁴`: spf sieve; `ord_q(4)` by
factoring `q−1`; `α_q` and `a_p` by direct enumeration (`ord≤5000`) or BSGS;
adm primes by `ord_p(k)=ord_p(4)`; AP sweep `p≡α_q (mod e_q)`, `p<q≤Q`;
every emitted pair re-verified by `pow(4,p,q)==k%q` (assert, 0 failures).
`φ_p` exact totient. `μ_p = log(p·log4) − log(log p)` (Phase-26 model).
Globally-private: all adm candidates `p<q` in the AP enumerated (adm up to
`Q`), `|P_q|=1`. Checkpoints `X=10³,5·10³,10⁴,2·10⁴`. Full tables in
§2.5/`§3.2`. Runtime ≈1 min per `k` (dominated by `α_q` BSGS over
`~12k`/`5k` primes with discrete logs).

Caveats: fixed `Q` (saturation §2.5); `MainQ ≤ Main` and `A_Q`/labels are
truncated analogues, ratios to `MainQ` are ratios within the same truncated
pair set (legacy-dominated at these `X`); `Main_μ` is a model denominator,
not true `Main`. No asymptotic claim is made from the table alone —
§2.3–2.4 supply the model extrapolation.

## Appendix C. Sources

- Definitions/identities: `Phase15HDBridge.lean:44-95` (`admLeFour`,
  `ordFour`, `discLogFour`, `bigPrimeDivsFour`, `hitPrimeDivsFour`,
  `omegaFour`, `nuFour`, `mainTermFour`, `mainFour`, `nuSumFour`),
  `:108-110` (`mem_admLeFour_iff`), `:214-227` (`hfilter` pattern);
  `Phase23HTAD.lean:304-323` (`HTADFour`, signed derivation),
  `:53-66` (Two-track `hfilter` analogue at `:193-206`);
  `Phase24AvgChar.lean:35-39` (`nuFour_sub_mainTermFour_eq`), `:58-71`
  (`hfilter`), `:282-314` (summed cast identity pattern), `:330-342`
  (HT-AD iff; `isLittleO_iff`+`norm_real` pattern), `:380-390` (err=o
  warning precedent); `Phase25MV.lean:38-60,152-166` (double-sum forms).
- Heuristic inputs: `PHASE26_OFFDIAG.md:23-66` (`e_q,α_q` AP characterization;
  truncated `Main_Q` values), `PHASE26_LSQ_DESIGN.md:229-273` (`μ_p` model,
  `Main_μ(10⁶)`, small-`φ` legacy dominance); `PHASE17_HD_DIVERGENCE_EXTENSION.md:124-180`
  (`S(X)`, `Main_lb` to `10⁶`); `PHASE25_MV_REDTEAM.md:308-362` and
  `PHASE26_LSQ_REDTEAM.md` (Poisson/`√Main` scales, false-premise precedents).
- Mathlib (pinned): `Analysis/Asymptotics/Basic.lean` (`isLittleO_iff`),
  `Analysis/Asymptotics/Lemmas.lean:423-427` (`isLittleO_const_left`),
  `ZMod.natCast_eq_natCast_iff` (repo usage `Phase15HDBridge.lean:222-227`),
  `MulChar.one_apply` (repo usage `Phase15HDBridge.lean:175`).

*End of audit.*
