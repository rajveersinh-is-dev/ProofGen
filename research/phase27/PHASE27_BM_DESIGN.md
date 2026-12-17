# Phase 27 (S2) — Bilinear First-Moment Hypothesis Design (BMHypFour) for Erdős Problem 479

**Scope.** Design the explicit bilinear hypothesis `BMHypFour`
(per-coefficient-system `β : ℕ → ℂ`, `‖β q‖ ≤ 1` for all `q`):

```
Σ_{p ∈ admLeFour k X} Σ_{q ∈ bigPrimeDivsFour k p}
    β(q) · ( 1{q ≡ a_p (mod d_p)} − φ(d_p)⁻¹ )  =  o(Main(X)),
```

verify that `β ≡ 1` is exactly HT-AD, assess the heuristic truth of the
uniform-over-`β` statement by the per-`q` partial-sum/adversary analysis,
propose restricted coefficient classes that still imply HT-AD but are
plausibly true, and recommend the exact Lean statements.

**Deliverable.** This file only. No Lean file was edited by S2 and no
`lake build` was run by S2. Two scratch computations (not deliverables):
(1) a Lean file
`C:\Users\davea\AppData\Local\Temp\opencode\phase27_bm_scratch.lean`
compiled with `lake env lean` (**exit 0**, Appendix A) verifying the
recommended definitions, the `β ≡ 1` identity, and
`BMHyp ⟹ HT-AD` in suffix-`S` form; (2) a Python trial-division
computation (Appendix B) on the `q ≤ 10⁶` stratum.
Per `AGENTS.md` §3–4 the lead must still `lake build` + `#print axioms`
after final edits; this audit claims no repo theorem.

**Tree concordance.** As read during this audit the working tree
already contains `ProofGen/Erdos479/Phase27BM.lean` (imported by
`ProofGen.lean:88`, `Main.lean:59`) implementing the candidate of §1
with names `bmSumFour` (argument order `β k X`), `BMHypFour`,
`bmSumFour_one_per_prime`, `bmSumFour_one`, `HTADFour_of_BMHypFour`,
complete chains (both tracks; base-2 analogues included). §1/§4 are
therefore both the design and an audit of that file; the only
differences from S2's independent scratch replica are the argument
order, the indicator written as a `ZMod` equality instead of
`Nat.ModEq`, and a superfluous admissibility hypothesis in the
per-prime lemma (all flagged in §4.3). The module docstring
(`Phase27BM.lean:21-27`) already carries honest labeling; §5 recommends
sharpening "doubtful" to the quantitative verdict of §2.

**Labels.** `[PROVED-LEAN]` = kernel-checked in this project;
`[PROVED]` = paper derivation written out here;
`[SCRATCH]` = compiled by S2 in a temp file (Appendix A), not in repo;
`[AUDIT]` = grep/read of repo or data files;
`[HEURISTIC]` = random-model size reasoning, not a theorem;
`[OPEN]` = not settled.

## 0. Executive verdict

Notation (base 4): `d_p = ordFour p`, `φ_p = Nat.totient d_p`,
`a_p = discLogFour k p`, `ℬ_p = bigPrimeDivsFour k p`, `ω_p = |ℬ_p|`,
`ν_p = nuFour k p`, `main_p = ω_p/φ_p`, `Main(X) = mainFour k X`,
`t_{p,q} = 1{q≡a_p (mod d_p)} − φ_p⁻¹` (as a complex number, terms
real), and the per-`q` partial sum
`S_q(X) = Σ_{p ∈ admLeFour k X, q ∈ ℬ_p} t_{p,q}`.

| # | Claim | Verdict |
|---|---|---|
| 1 | At `β ≡ 1` the inner `q`-sum is `ν_p − ω_p/φ_p = D_p`, so `BMHypFour ⟹ HTADFour` by specialization | **True** `[PROVED]` §1.2; `[PROVED-LEAN]` as read in `Phase27BM.lean:63-177`; `[SCRATCH]` exit 0 |
| 2 | Uniform version, `X`-dependent adversary: `sup_{‖β‖≤1} |BMsum(β,X)| = Σ_q |S_q(X)| ≍ 2·Main`, ratio `→2` in the model | **Heuristically false as `o(Main)`** `[HEURISTIC]` §2.3: already the stratum `e_q > X` (where `S_q` is a single term) contributes `≍2·Main_{e>X} ≍ 2·Main`; robust miss-only lower bound gives ratio `≥ 1−o(1)` |
| 3 | Formal version `∀β` fixed, `= o(Main)` with rate depending on `β` (the Lean candidate) | **Heuristically false** `[HEURISTIC]` §2.5: the single fixed adversary `β*(q) = sign S_q(∞)` (global per-`q` sum, `p < q`) has modelled ratio `→2`. Conditional on the equidistribution inputs listed in §2.1 — not an unconditional disproof |
| 4 | Variance heuristic `Var(t_{p,q}) ≈ φ_p⁻²` (prompt sketch) | **Wrong; load-bearing correction** `[PROVED]` §2.2: `t` is `1−1/φ_p` on hits (probability `≈1/φ_p`) and `−1/φ_p` on misses, so `Var ≈ φ_p⁻¹` and `E|t| ≈ 2/φ_p`. The rare-hit term `≈1`, not `≈1/φ_p`, dominates both variance and absolute mass |
| 5 | Arbitrary multiplicative / completely multiplicative `β` | **Same as uniform** `[PROVED]` §3: the sum sees only `β` at primes `q`, where multiplicative `β` is arbitrary |
| 6 | `β(q) = γ(e_q)`, `γ(α_q)`, `γ(e_q,α_q)` for arbitrary bounded `γ` | **Heuristically false** `[HEURISTIC]` §3: atoms have Main-mass `≪1` for most mass, adversary aligns miss signs atom-by-atom |
| 7 | `β` periodic with **fixed** period (equivalently fixed-modulus Dirichlet characters `β(q)=χ₀(q)`, `χ₀` fixed mod fixed `m₀`; or `β` through `e_q mod m₁`, `α_q mod m₁`, `m₁` fixed) | **Plausibly true** `[HEURISTIC]` §3: finitely many atoms each of Main-mass `→∞`, per-atom fluctuation `≍√Main`, total `O(√Main) = o(Main)`. Contains `β≡1`, hence implies HT-AD; strictly stronger than HT-AD; open |
| 8 | `β` of finite support | Trivially `O(1)` (conditional on `Main→∞`) but does **not** imply HT-AD — reject |
| 9 | `β → 1` at infinity, or `β≡1` eventually | Equivalent to HT-AD modulo `O(1)`/`o(Main)` discrepancies (§3) — plausible iff HT-AD is; no gain |

**Bottom line.** Formalize `BMHypFour` exactly as the candidate (§4,
matching the lead's file) **only** with the label "sufficient but
heuristically false strengthening — not a plausible route to HT-AD"
(the Phase 25 MV-L2 / Phase 26 LSQ-warning pattern). The implication
`BMHypFour ⟹ HT-AD` is a true specialization theorem whose premise is
modelled false at ratio `→2` by an explicit fixed adversary. If a
plausibly-true bilinear hypothesis is wanted, formalize the
fixed-period variant `BMHypFourPer` of §4.2: it still implies HT-AD
(`β≡1` is periodic) and is modelled true at `√Main` scale, but it is
strictly stronger than HT-AD because its principal component *is*
HT-AD. No coefficient class that is uniform enough to be a genuine
large-sieve strengthening survives the per-`q` adversary; the classes
that survive do so by seeing only finitely many atoms, i.e. by
containing HT-AD itself as one component.

## 1. The candidate, defined precisely; `β ≡ 1` is HT-AD

### 1.1 Notation and the sum

For fixed `k : ℤ`, admissible `p` (`p ∈ admissibleFourPrimes k`):
`d_p = ordFour p ≤ (p−1)/2`, `φ_p = Nat.totient d_p > 0`,
`a_p` the disc-log with `4^{a_p} ≡ k (mod p)`, `gcd(a_p,d_p)=1`
(`Phase15HDBridge.lean:118-147`), `ℬ_p = bigPrimeDivsFour k p`
(prime `q | 4^p − k`, `q > p`, `q ∤ d_p`; `q ∤ d_p` is automatic for
admissible `p` since `q > p > d_p`), `hitPrimeDivsFour k p =
ℬ_p.filter (· ≡ a_p [MOD d_p])`, `ν_p = |hit…|`, `ω_p = |ℬ_p|`,
`main_p = ω_p/φ_p` (`Phase15HDBridge.lean:38-95,108-176`).

**Definition (bilinear sum, base 4), Lean-shaped exactly as formalized
(`Phase27BM.lean:36-55`, argument order `β k X`):**

```lean
noncomputable def bmSumFour (β : ℕ → ℂ) (k : ℤ) (X : ℕ) : ℂ :=
  ∑ p ∈ admLeFour k X, ∑ q ∈ bigPrimeDivsFour k p, β q *
    (((if (q : ZMod (ordFour p)) =
      ((discLogFour k p : ℕ) : ZMod (ordFour p)) then (1 : ℂ) else 0)) -
      (Nat.totient (ordFour p) : ℂ)⁻¹)

def BMHypFour (k : ℤ) : Prop :=
  ∀ β : ℕ → ℂ, (∀ q, ‖β q‖ ≤ 1) →
    Asymptotics.IsLittleO Filter.atTop (bmSumFour β k)
      (fun X => ((mainFour k X : ℝ) : ℂ))
```

Unfolded: for every fixed `β` with `‖β q‖ ≤ 1` everywhere, for every
`ε > 0`, eventually `‖Σ_{p,q} β(q)·t_{p,q}‖_ℂ ≤ ε·‖((Main X:ℝ):ℂ)‖_ℂ`.
The rate of convergence may depend on `β`. This quantifier order
(`∀β` outside `IsLittleO`) is essential and is *weaker* than the
uniform-sup statement `∀ε, ∀ᶠX, ∀β bounded, …` (§2.3); §2.5 shows
even this fixed-`β` version is heuristically false.

- The indicator in the file is the `ZMod` equality
  `(q : ZMod d_p) = (a_p : ZMod d_p)`, equivalent to
  `q ≡ a_p [MOD d_p]` for `q ∈ ℬ_p` and to `q ∈ hitPrimeDivsFour k p`
  (the `hfilter` conversion, `Phase27BM.lean:70-83`). S2's scratch
  replica used the `Nat.ModEq` form directly (the filter predicate of
  `hitPrimeDivsFour`); the two forms are interchangeable at the cost
  of that one conversion — keep the file's form, see §4.3.
- The term `t_{p,q}` is real-valued (`0/1` minus a positive rational),
  `t = 1 − 1/φ_p` if `q` hits, `t = −1/φ_p` otherwise. For admissible
  `p`, `φ_p ≥ 1`; if `φ_p = 1` both values are `0`.
- `β` is evaluated only at primes `q ∈ ℬ_p`; its values at composite
  numbers (and at non-occurring primes) are irrelevant to the sum.
  This trivial observation kills the multiplicative classes (§3).

### 1.2 The `β ≡ 1` specialization `[PROVED]`

**Per-prime identity.** For every `p` (admissibility is not needed
for the algebra, see below):

```
Σ_{q ∈ ℬ_p} t_{p,q} = ((ν_p − main_p : ℝ) : ℂ) =: D_p^ℂ.        (★)
```

*Proof.* Split the finite sum (`Finset.sum_sub_distrib`):
`Σ_q 1{hit} = (hitPrimeDivsFour k p).card = ν_p` in `ℂ`
(`Finset.sum_filter`/`Finset.sum_boole` against the filter definition
of `hitPrimeDivsFour`), and
`Σ_q (φ_p:ℂ)⁻¹ = ω_p·(φ_p:ℂ)⁻¹ = ((ω_p/φ_p : ℝ):ℂ) = ((main_p:ℝ):ℂ)`
(`Finset.sum_const`, `omegaFour`, `mainTermFour`, `push_cast`).
Subtract and cast. ∎

This is `bmSumFour_one_per_prime` (`Phase27BM.lean:63-100`, stated
under `hp : p ∈ admissibleFourPrimes k` although the proof never uses
`hp` — the identity is pure algebra for every `p`, with `φ_p = 0`
junk agreeing on both sides: `(0:ℂ)⁻¹ = 0` and `ω/0 = 0` in `ℝ`).
S2's scratch proved the unconditional form `[SCRATCH]` (App. A).
Dropping `hp` is optional cleanup; keeping it is harmless because the
summed identity only applies it on `admLeFour`.

**Summed identity.** For every `X`:

```
bmSumFour (fun _ => 1) k X = ((nuSumFour k X − mainFour k X : ℝ) : ℂ).  (★★)
```

*Proof.* `one_mul` per term, (★) per prime (`Finset.sum_congr`,
admissibility from `mem_admLeFour_iff`), then
`Complex.ofReal_sum` + `Finset.sum_sub_distrib` over the common finset
`admLeFour k X` (Phase 24 pattern). This is `bmSumFour_one`
(`Phase27BM.lean:141-153`) `[PROVED-LEAN]`; `[SCRATCH]`-replicated.

**Derivation.** `BMHypFour k ⟹ HTADFour k`: apply the hypothesis to
`β ≡ 1` (bounded by `norm_one`), rewrite by (★★) (`funext`), and
transfer `IsLittleO` by norms (`Asymptotics.isLittleO_iff` twice,
`Complex.norm_real` twice — Phase 24 §1.2 pattern; no `Main → ∞` or
positivity side condition). This is `HTADFour_of_BMHypFour`
(`Phase27BM.lean:169-177`) `[PROVED-LEAN]`; `[SCRATCH]`-replicated
(App. A). Composing with the Phase 23 chain gives the complete
`BMHyp` chains (`Phase27BM.lean:189-207`). There is no reverse
implication to formalize: `HT-AD ⇏ BMHypFour` is the expected
(heuristic) truth (§2), and any `BMHypFour_iff_HTADFour` statement
must not be written.

**Equivalent collapsed form (remark).** By Phase 25 §1.3, for
admissible `p`, `t_{p,q} = φ_p⁻¹ Σ_{χ≠1} χ(a_p⁻¹)χ(q)`. Hence
`bmSumFour β` is also
`Σ_p Σ_q β(q)·φ_p⁻¹Σ_{χ≠1}χ(a_p⁻¹)χ(q)`. The indicator form above is
the right primary definition (the `β≡1` identity is then a two-line
computation); the character form is useful only for recognizing that
`BMHyp(β≡1) ≡ MVHypFour` (`Phase25MV.lean:37-55`).

## 2. Heuristic truth of the uniform version

### 2.1 Random model (assumptions, all `[HEURISTIC]`)

Fix `k`. The estimates below use the standard random model already
adopted in Phases 22/24/26, stated explicitly so the verdict's
conditional status is clear:

- **(A1) Hit independence.** For fixed `q`, the hit events over
  distinct admissible `p` with `q ∈ ℬ_p` are independent with
  `P(hit at p) = 1/φ_p`; for fixed `p`, the residues `q mod d_p`
  (`q ∈ ℬ_p`) are uniform on the `φ_p` unit classes. (No
  equidistribution theorem for `q mod d_p`, `q | 4^p − k`, exists;
  this is the model, not a theorem.)
- **(A2) Sizes.** `ω_p ≈ Poisson(μ_p)`, `μ_p = Σ_{p<q≤4^p} 1/q
  ≈ log p − loglog p`; `π_{P_k}(X) ≍ c_k X/log X`;
  `S(X) := Σ_{adm p≤X} 1/φ_p ≍ c'_k loglog X` (Phase 17/20/22 fits;
  `S(X) → ∞` is itself the project's reciprocal-divergence
  hypothesis). Hence `Main(X) = Σ ω_p/φ_p ≈ Σ (log p)/φ_p`. **[AUDIT]
  Scale note:** the prompt's `Main ~ loglog X` is the scale of
  `main_lb` (which replaces `ω_p` by `≈1`) and of `S(X)`. With true
  `ω_p ≈ log p`, integration by parts against `S(t) ≍ loglog t`
  gives `Main(X) ≍ c log X`; Phase 26's model denominator `Main_μ`
  at `X=10⁶` is `7.6–15.6` with decade increments `1.8–3.8`
  (recomputed by S2 from the Phase 17 records, App. B), consistent
  with `c·log X`, not `c·loglog X`. Every verdict below is a *ratio*
  to `Main` and is unaffected by which scale is inserted; absolute
  sizes of sub-strata are quoted on the `Main_μ ~ log X` scale.
- **(A3) AP share.** For a prime `q` with solution `α` mod
  `e = ord_q(4)` (§2.2), `Σ_{adm p≤Y, p≡α (e)} 1/φ_p ≈ S(Y)/φ(e)`
  (for `(α,e)=1`), i.e. the `1/φ_p` weight equidistributes over unit
  classes mod `e`.
- **(A4) Small-order strata are negligible.** `Main_{e_q≤X}(X) =
  o(Main(X))`, derived in §2.4 from `E|Q_e| ≲ 1/log e` (below).
  This is the least rigorous input; §2.5 notes exactly how much of
  it the verdict needs.
- **(A5) Regime.** `Main(X) → ∞`; hit-correction terms
  `Σ_p ω_p/φ_p² = o(Main)` (tail `1/φ_p → 0` along admissible `p`,
  Phase 26 §1.2 finite-fibre argument).

### 2.2 Per-`q` partial sums: exact form and corrected variance

Fix a prime `q`. Let `e_q = ord_q(4) = orderOf (4 : ZMod q)`, dividing
`q−1`. Exactly one of the following holds `[PROVED]` (elementary):

- `k ∉ ⟨4⟩` in `(ZMod q)ˣ`: no `p` has `q | 4^p − k`; `q` never occurs.
- `4^α ≡ k (mod q)` for a unique `α ∈ [0,e_q)`: then
  `q | 4^p − k ⇔ p ≡ α (mod e_q)`, and for admissible `p<q`,
  `q ∈ ℬ_p ⇔ p ≡ α (mod e_q)` (the extra filter conditions are
  automatic for `p<q`, `p` admissible).

Write `α = α_q`, `e = e_q`, and

```
S_q(X) = Σ_{p adm, p≤X, p≡α(e), p<q} (1{hit_{p,q}} − 1/φ_p)
       = H_q(X) − V_q(X),   H_q = #{hits},  V_q = Σ 1/φ_p,     (exact)
```

the `H − V` form being definitional (each term is
`1{hit} − 1/φ_p`). Model (A1): `H_q(X)` is a sum of independent
Bernoulli(`1/φ_p`), `E H_q = V_q`, and

```
Var(t_{p,q}) = (1/φ_p)(1 − 1/φ_p) ≈ 1/φ_p,   E|t_{p,q}| ≈ 2/φ_p.   (†)
```

**Correction to the prompt sketch:** the variance is `Σ 1/φ_p`, not
`Σ 1/φ_p^2`. The miss value `−1/φ_p` is tiny, but the hit value
`1 − 1/φ_p ≈ 1` occurs with probability `1/φ_p` and dominates both
variance and `E|t|`. With `Σ1/φ_p²` one would (wrongly) conclude the
per-`q` sums are much smaller than they are.

Regimes for `E|S_q|` (Poisson approximation `H ≈ Poisson(V)`):

```
V_q ≪ 1:  E|S_q| ≈ 2V_q      (no hit w.p. ≈1−V: |S|=V; one hit w.p. ≈V: |S|≈1)
V_q ≫ 1:  E|S_q| ≈ √(2V_q/π) (Gaussian fluctuation of H−V)
```

i.e. `E|S_q| ≍ min(V_q, √V_q)` up to absolute constants. The
prompt's `√(count/φ̄)` is the second regime only; the first regime —
which carries almost all of the Main mass (§2.4) — has
`|S_q| ≈ V_q`, dominated by the *miss* terms `−1/φ_p`, all of the
same sign. This sign coherence of misses is what the adversary
exploits; no CLT cancellation is available to save `o(Main)`.

Deterministic structural facts `[PROVED]`:

- **(D1) `e > X ⇒ M_{q,X} ≤ 1`**, where `M_{q,X}` = number of terms in
  `S_q(X)`: two distinct `p,p' ≤ X` in one class mod `e` differ by
  `≥ e > X`, impossible.
- **(D2) `gcd(α,e) = g > 1 ⇒ M_{q,∞} ≤ 1`**: `p ≡ α (mod e)` gives
  `g | p`, so prime `p` must equal `g` (and `g` must itself be prime).
  Includes `α = 0` (`g = e`).
- **(D3) `q ≤ X ⇒ S_q(X) = S_q(∞)`** (`p < q ≤ X` are all included).
- **(D4)** `e | q−1`, `gcd(e,q)=1`, `q | Φ_e(4)` (since
  `ord_q(4)=e`), hence `3^{φ(e)} ≤ Φ_e(4)` gives the deterministic
  bound `φ(e) ≥ log q / log 5` (`Φ_e(4) = ∏_{(j,e)=1}|4−ζ^j|`,
  each factor in `[3,5]`). Also `φ(e) ≳ √e` (elementary
  `φ(n) ≥ √n/2`).

Under (A3), `V_q(∞) ≈ S(q)/φ(e)`. Combined with (D4) and
`S(q) ≲ loglog q` (A2), for large `q`:

```
V_q(∞) ≲ (loglog q)/(log q) → 0   uniformly in e = e_q.          (‡)
```

So in the model, *every* sufficiently large `q` has `V_q(∞) ≪ 1`:
`S_q(∞)` is either `−V_q` (no hit) or `≈1−V_q` (one hit), and groups
with `V_q ≳ 1` can only occur for bounded `q` (solve
`φ(e) ≤ S(q) ≲ loglog q` with `log q ≤ φ(e) log 5`: `q` bounded by an
absolute constant). The within-`q` cancellation loss (§2.3) is
therefore confined to finitely many small `q` in the model.

### 2.3 The `X`-dependent adversary (uniform-sup version)

Regrouping the finite double sum by `q` (a permutation of finitely
many incidences),

```
Σ_{p,q} β(q) t_{p,q} = Σ_q β(q) S_q(X),
sup_{‖β‖≤1} |Σ_q β(q)S_q(X)| = Σ_q |S_q(X)| =: U(X),            (exact)
```

attained at `β_X(q) = sign S_q(X) ∈ {±1}` (`S_q` real). Upper bound
by the triangle inequality *inside* each `q`-group:

```
U(X) ≤ Σ_{p,q} |t_{p,q}| = Σ_p [ν_p + main_p − 2ν_p/φ_p]
     = νSum(X) + Main(X) − 2Σ_{hit} 1/φ_p  ≈ 2·Main(X)          (†le)
```

(model: `νSum ≈ Main`, correction `o(Main)` by (A5)). Lower bound
from the stratum `e_q > X` alone, where by (D1) `|S_q(X)| = |t_{p,q}|`
exactly (no within-group cancellation possible):

```
U(X) ≥ Σ_{e_q>X} |t_{p,q}|
     = Main_{e>X}(X) + νSum_{e>X}(X) − 2Σ_{e>X,hit} 1/φ_p
     ≈ 2·Main_{e>X}(X)   (model),   ≥ Main_{e>X}(X)·(1−o(1))  (misses only).
```

With (A4) (`Main_{e≤X} = o(Main)`), `U(X)/Main(X) → 2` in the model,
and `≥ 1−o(1)` from misses alone (the hit correction is `o(Main)`
by (A5) given `νSum = O(Main)`). **The uniform-sup statement
"`sup_β |BMsum| = o(Main)`" is therefore heuristically false by a
constant factor `≈2`, not by a growing factor** — the absolute mass
`Σ|t|` cap (†le) prevents anything larger. It cannot be rescued by
any `√N`-type loss accounting: there is no cancellation left to find,
because the adversary aligns the (mostly negative, tiny) miss terms
with `β(q) = −1` and the (rare, `≈1`) hit terms with `β(q) = +1`,
per `q`.

*Count of relevant `q`.* Total incidences
`I_X = Σ_{adm p≤X} ω_p ≈ Σ log p ≍ c_k X` (A2). The `e>X` stratum
contributes `I_{e>X} = (1−o(1))I_X` incidences with *distinct* `q`
(by D1), so the number of relevant distinct `q` is `≍ X` up to the
constant `c_k`, almost all of them singleton at cutoff `X`.

### 2.4 Strata estimates: why `e ≤ X` is negligible

For `e ≤ X`, `q` must lie in
`Q_e = {prime q : ord_q(4)=e, k ∈ ⟨4⟩ mod q}`, so `q | Φ_e(4)` and
`q | 4^α − k` for some `α<e`. Model count: a prime `q ≡ 1 (mod e)`
divides the fixed integer `Φ_e(4)` with "probability" `1/q`, and a
random residue `k mod q` lies in `⟨4⟩` with generator-log with
probability `φ(e)/(q−1)`; hence

```
E|Q_e| ≈ Σ_{q≡1(e)} (1/q)·φ(e)/(q−1) ≈ φ(e)·Σ_{q>e} q⁻² ≈ φ(e)/(e log e) ≲ 1/log e.
```

(For fixed `e`, `Q_e` is finite and `q ≤ 5^{φ(e)}` is bounded anyway.)
Each `q ∈ Q_e` with `q > X` contributes
`M_{q,X} ≈ π_{P_k}(X)/φ(e)` incidences (good case) or `≤1` (bad case,
(D2)); each `q ≤ X` contributes `≤ π_{P_k}(q)/φ(e)`. Summing,

```
I_{e≤X} ≲ Σ_{e≤X} (1/log e)·X/(φ(e) log X) + Σ_{e≤X} 1/log e
        ≈ X·(loglog X)/(log X) = o(X) = o(I_X),
```

using `Σ_{e≤X} 1/(φ(e) log e) ≍ loglog X` (standard average
`Σ_{e≤X}1/φ(e) ≍ log X` + partial summation). Per admissible `p`,
`E ω_p^{e≤X} ≈ Σ_e |Q_e|/φ(e) ≍ loglog X`, against `ω_p ≈ log p`:
the small-order prime divisors of `4^p−k` are a `≍(loglog X)/(log X)`
fraction. Main-weighted (A3: `V_{q,X} ≈ S(min(X,q))/φ(e) ≤ S(X)/φ(e)`):

```
Main_{e≤X}(X) ≲ S(X)·Σ_e |Q_e|/φ(e) ≍ (loglog X)² = o(Main(X) ≍ log X).
```

Similarly the `q ≤ X` stratum (any `e`) has
`Main_{q≤X} ≈ ∫(loglog X − loglog t)dS(t) ≈ ½(loglog X)² = o(Main)`
(only `p < q ≤ X` contribute, with
`E ω_p^{q≤X} ≈ loglog X − loglog p`). Fixed `e` strata contribute
`O(1)` each. This is (A4). The trial-division computation (App. B)
illustrates the *small-`q`* end of this picture only: for `q ≤ 10⁶`
incidences at `X ≤ 2·10⁵`, `Σ_q|S_q| = Σ|t|` exactly in range (no
group mixes a hit with misses), `91–95%` of trial Main mass is in
singleton groups `M_q(X)=1`, and no group has `V_q > 1` — consistent
with (‡) and with negligible within-group loss. (The trial stratum
is biased to small `q`, hence small `e`; the `e>X` mass lives in the
large cofactor prime divisors `q > 10⁶`, which is precisely why the
argument of §2.3–2.5 is needed and trial data alone cannot decide it.)

### 2.5 The fixed adversary `β*` (the actual Lean statement)

The Lean candidate quantifies over *fixed* `β` first. The
`X`-dependent choice `β_X` of §2.3 is not a counterexample to it.
The correct adversary is the single fixed function

```
β*(q) = sign S_q(∞) ∈ {+1,−1},   S_q(∞) = Σ_{adm p<q, q∈ℬ_p} t_{p,q}  (finite sum),
```

well-defined for every `q` (finite sum since `p<q` in `ℬ_p`; the sum
is real). `β*` has `‖β* q‖ = 1`. Its BM sum at cutoff `X` decomposes
by stratum. Deterministic inputs: (D3) groups `q ≤ X` contribute
`|S_q(∞)| ≥ 0` exactly; (D1) groups `e_q > X` have `M_{q,X} ≤ 1`;
(D2) bad-`gcd` groups have `M_{q,∞} ≤ 1` hence are also perfectly
aligned once their unique `p` is included. For good `e_q > X`
groups, write `S_q(∞) = S_q(X) + (H_fut − V_fut)` over
`X < p < q` in the AP. With `v = 1/φ_p` for the unique `p ≤ X` and
`V_fut` the future mass, model (A1) gives (case split on the hit at
`p`, using `V_∞ < 1`):

```
E[β*(q)S_q(X)] = E|t_{p,q}| − 2v(1−v)·P(H_fut ≥ 1) ≥ E|t|·(1 − 2V_fut).
```

By (‡) and `φ(e) ≥ √X/2` for `e > X`, while relevant
`q ≤ 4^X` gives `S(q) ≲ loglog q ≲ log X`:

```
sup_{e_q>X, q>X} V_q(∞) ≲ (log X)/√X → 0   in the model,
```

so the alignment penalty over the whole `e>X` stratum is
`o(Main_{e>X})`. The remaining stratum `e ≤ X, q > X` is bounded by
triangle: contribution `≥ −Σ|S_q(X)| ≥ −Σ|t| ≈ −2·Main_{e≤X,q>X}
= −o(Main)` by (A4). Assembling (dropping the nonnegative `q≤X`
contribution):

```
E[BMsum(β*,X)] ≥ 2·Main_{e>X}(X)·(1−o(1)) − o(Main) ≈ 2·Main(X),
```

and the deterministic squeeze `BMsum(β*,X) ≤ Σ|t| ≈ 2·Main(X)`
(†le) gives **modelled ratio `→ 2`**. Misses alone (dropping hit
contributions, which are `≥ −o(Main)` after alignment penalty)
give the robust modelled lower bound `liminf ≥ 1`. ∎ (heuristic)

**Status.** This is a heuristic falsity verdict in the same sense as
Phase 24's "`err=o(main)` is heuristically false" — but one level
weaker epistemically: there the Parseval diagonal gave an
unconditional `[PROVED-LEAN]` lower bound `err_p ≳ √main_p`; here
the lower bound is conditional on (A1)–(A4), in particular (A4)
`Main_{e≤X} = o(Main)`. If (A4) failed with
`Main_{e≤X}/Main → θ`, the argument still gives ratio
`≥ 2(1−2θ) − o(1)`, so falsity survives any `θ < 1/2`; it would take
`θ → 1` (almost all Main mass at small order `e_q ≤ X`, against the
per-`p` estimate `Eω_p^{e≤X} ≍ loglog X ≪ log X`) to rescue the
uniform statement. No unconditional disproof is claimed; the actual
asymptotics remain `[OPEN]`. The correct label for `BMHypFour` is
therefore **"heuristically false at natural scale (modelled ratio
`→2` via the fixed adversary `β*`)"**, exactly parallel to MV-L2 in
Phase 25 §4.2 and the `err` premise in Phase 23 — formalize it, if at
all, as a named false strengthening whose specialization theorem is
the content.

## 3. Restricted coefficient classes

### 3.1 The atom principle

Let `𝒫` be a partition of the primes into atoms `A` and restrict to
`β` constant on each atom (`β(q) = γ(A)` for `q ∈ A`, `|γ|≤1`
arbitrary). The uniform-sup version over this class at cutoff `X` is
exactly `Σ_A |S_A(X)|`, `S_A = Σ_{q∈A} S_q(X)`. With
`V_A = Σ_{(p,q): q∈A} 1/φ_p` (the Main-mass of the atom,
`Σ_A V_A = Main(X)`) and `S_A = H_A − V_A` exactly, (A1) gives
`E|S_A| ≍ min(V_A, √V_A)`, so

```
sup_β E|BMsum| ≍ Σ_A min(V_A, √V_A),   o(Main)  iff  this sum is o(Σ V_A).   (‡‡)
```

Criterion: the class is plausible iff almost all Main mass lies in
atoms with `V_A → ∞` (Gaussian regime, where
`min(V,√V)/V = 1/√V → 0`); it is false iff a positive proportion of
Main mass lies in atoms with `V_A = O(1)` (there
`min(V,√V) ≍ V`, no gain). Finitely many atoms each carrying
`≍Main/#atoms` mass pass; atoms indexed by `q`, by `e_q`, by `α_q`,
or by fine log-scale intervals fail because their Main masses are
`≪1` or `O(1)` on most of the mass. The fixed-`β` version for a
class fails iff the class contains the single adversary built from
atom signs of `S_A(∞)`; for finite partitions `S_A(∞)` is not needed
(the Gaussian estimate applies directly at each `X`), and for the
infinite partitions below the `β*`-penalty argument of §2.5 applies
atom-wise since `V_A(∞) → 0` along most atoms by (‡).

### 3.2 Verdicts per class

| Class (`β` allowed) | Atoms / Main mass | Implies HT-AD? | Verdict |
|---|---|---|---|
| All bounded `β` (candidate) | `{q}`, `V_q ≈ 1/φ_p ≪ 1` | Yes (`β≡1`) | **Heuristically false** (§2.5) |
| Multiplicative / completely multiplicative, `|β|≤1` | Same on primes: `β(p)` arbitrary for prime `p`; composites never occur in the sum | Yes | **Heuristically false** `[PROVED]` reduction: class restricts to *all* bounded functions on primes |
| `γ(e_q)`, arbitrary `γ` | Per `e`: finite `Q_e`, `V^{(e)}(X) ≪ 1` for `e ≳ log X` (and `e>X` groups are singletons by D1) | Yes | **Heuristically false**: misses in group `e` all `−1/φ_p`; `γ*(e)=sign S^{(e)}(∞)` aligns them; total `≈2Main_{e>X}` |
| `γ(α_q)`, `γ(e_q,α_q)` | Finer than per-`e` (per `α`: `q | 4^α−k`, finite) | Yes | **Heuristically false**, same argument with smaller atoms |
| `γ(⌊log₂log q⌋)` (log-scale) | `~log X` atoms; atoms with `2^k ∈ [X^δ,X]` have `V_k = O(1)` and carry positive Main proportion (integral in §2.2 scales) | Yes | **Heuristically false**: `Σ min(V_k,√V_k) ≍ Main` over those atoms |
| Periodic, **fixed** period `m₀` (`β(q)=γ(q mod m₀)`) | `φ(m₀)` nonempty atoms, each `V ≍ Main/φ(m₀) → ∞` (prime divisors equidistribute mod fixed `m₀` in the model) | Yes (`γ≡1`) | **Plausibly true**: total `O(√(φ(m₀)Main)) = o(Main)` |
| `β(q)=χ₀(q)`, `χ₀` fixed Dirichlet char. mod **fixed** `m₀` | Same atoms, Fourier components of periodic class | Yes (principal char. mod `1` is `β≡1`; mod `m₀>1` it is `1` on all relevant `q` for `p ≥ m₀`, finite discrepancy) | **Plausibly true** per fixed `(m₀,χ₀)`; rate depends on `m₀`. Nontrivial `χ₀` alone: plausible but does not imply HT-AD |
| All periodic `β` (period fixed per `β`) / all Dirichlet characters (modulus fixed per character) | Each `β` finite-atom as above | Yes | **Plausibly true** as a `∀β` statement (conjunction over fixed periods); **false** if read uniformly in the period (period `≫` cutoff isolates atoms) |
| `γ(e_q mod m₁)`, `γ(α_q mod m₁)`, `m₁` fixed | Finitely many atoms `≍Main/m₁` each (model equidistribution of `e_q mod m₁`) | Yes | **Plausibly true**; more painful in Lean than `q mod m₀` — not recommended as the formal variant |
| `β → 1` as `q → ∞` | One atom at infinity + finite atoms | Yes (`β≡1` included) | Equivalent to HT-AD modulo `o(Main)` *given* `Σ|t| = O(Main)` (§3.3); no gain |
| `β ≡ 1` eventually (differs from `1` at finitely many `q`) | — | Yes, and conversely HT-AD `⟹` class statement up to `O(1)` | **Equivalent to HT-AD** `[PROVED]` modulo constants (§3.3) |
| Finite support (`β(q)=0` for `q > Q₀(β)`) | Finitely many `p < q ≤ Q₀` contribute | **No** | Trivially `O(1)` in the `Main→∞` regime; useless, reject |

### 3.3 Notes on the borderline classes

- **Multiplicative.** `[PROVED]` The BM sum depends only on the
  restriction of `β` to primes. A completely multiplicative
  `β` is determined by arbitrary values `β(p) ∈` unit disc at primes
  `p`; hence the multiplicative class and the uniform class have
  *identical* BM sums. "Dirichlet coefficients can mimic signs on
  primes" — exactly: there is no constraint left. Any restriction
  that only constrains `β` at composites is vacuous here.
- **Fixed character `χ₀`.** For `(m₀,χ₀)` fixed,
  `BMsum(χ₀) = Σ_{r mod m₀} χ₀(r) S^{(r)}(X)` with
  `S^{(r)} = H^{(r)} − V^{(r)}`, `V^{(r)} ≍ Main/φ(m₀)`. Modelled
  size `O(√Main)` by triangle over the finitely many `r` (phases
  `χ₀(r)` cannot align the Gaussian fluctuations within a class).
  This is a genuine fixed-modulus equidistribution statement about
  the prime divisors of `4^p − k` — plausible, and the nontrivial
  components are in principle the kind of input fixed-modulus
  Chebotarev/BV-type arguments address — **except** that the class
  also contains the principal component, which *is* HT-AD. So
  `BMHypFourPer ⟹ HT-AD` is specialization, and no proof of the
  periodic statement can be easier than HT-AD itself. Its value is
  as a correctly-calibrated plausible strengthening, not as a
  reduction.
- **`β → 1`.** `[PROVED]` (deterministic given the bound on
  `Σ|t|`): `|BMsum(β) − BMsum(1)| ≤ Σ_q |β(q)−1|·|S_q(X)|`-type
  splitting at `Q₀`: finite `q ≤ Q₀` contribute `O_{Q₀}(1)`
  (`p<q≤Q₀`), tail contributes `≤ sup_{q>Q₀}|β(q)−1| · Σ|t|`.
  Modelling `Σ|t| ≈ 2Main` (needs `νSum = O(Main)`, the upper half
  of HT-AD), the class statement is HT-AD-equivalent. Without that
  bound it is not even formally equivalent — another reason to
  prefer the clean eventually-`≡1` subclass, where the discrepancy
  is a genuine finite sum of constants `S_q(∞)`, `q ≤ Q₀`, hence
  `O(1)` unconditionally, and `o(Main)` iff `Main→∞`.

## 4. Recommended Lean statements

Placement: the lead's `ProofGen/Erdos479/Phase27BM.lean` (importing
`Phase26LSQ`), keeping the existing names `bmSumFour/bmSumTwo`,
`BMHypFour/BMHypTwo`. Items T1–T3 are already in the tree as read;
§4.2 (periodic variant) is the only addition S2 recommends. S2's
scratch replica (suffix `S`, `ModEq` indicator, argument order
`k β X`) proved T1–T3 + the periodic derivation with exit 0 (App. A);
the lead's file differed only in the respects listed in §4.3 and
compiles per the Phase 27 baseline audit as read.

### 4.1 Primary package (already formalized; keep verbatim)

```lean
noncomputable def bmSumFour (β : ℕ → ℂ) (k : ℤ) (X : ℕ) : ℂ := …
  -- §1.1 verbatim, Phase27BM.lean:36-41
def BMHypFour (k : ℤ) : Prop :=
  ∀ β : ℕ → ℂ, (∀ q, ‖β q‖ ≤ 1) →
    Asymptotics.IsLittleO Filter.atTop (bmSumFour β k)
      (fun X => ((mainFour k X : ℝ) : ℂ))          -- :52-55

theorem bmSumFour_one_per_prime {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    (∑ q ∈ bigPrimeDivsFour k p,
      ((if (q : ZMod (ordFour p)) = ((discLogFour k p : ℕ) : ZMod (ordFour p))
         then (1 : ℂ) else 0) - (Nat.totient (ordFour p) : ℂ)⁻¹)) =
      (((nuFour k p : ℝ) - mainTermFour k p : ℝ) : ℂ)   -- :63-69, hp unused

theorem bmSumFour_one (k : ℤ) (X : ℕ) :
    bmSumFour (fun _ => 1) k X = (((nuSumFour k X - mainFour k X : ℝ)) : ℂ)
  -- :141-153

theorem HTADFour_of_BMHypFour {k : ℤ} (h : BMHypFour k) : HTADFour k
  -- :169-177; proof: h (fun _ => 1) (by simp), bmSumFour_one,
  -- isLittleO_iff ×2, Complex.norm_real ×2
```

Proof sketch for the lead (already implemented): T1 by
`Finset.sum_sub_distrib`, indicator sum by `Finset.sum_boole` +
`hfilter` (the `ZMod`-equality filter equals `hitPrimeDivsFour`),
constant sum by `Finset.sum_const`/`omegaFour`/`mainTermFour` +
`push_cast`; summed identity by `Complex.ofReal_sub/sum` +
`←Finset.sum_sub_distrib` + `sum_congr` with T1 at admissible `p`
(`mem_admLeFour_iff`); derivation by the norm characterization (never
`isLittleO_iff_tendsto` — `Main X = 0` junk).

**Required docstring sharpening** for `BMHypFour` (replace
"doubtful" at `Phase27BM.lean:21-27`):

```lean
/-- **Bilinear hypothesis (base 4).** For every bounded β, the bilinear
double sum is o(Main). Specializing β≡1 gives HT-AD.
WARNING (Phase 27 S2): heuristically FALSE at natural scale. The fixed
adversary β*(q)=sign(Σ_{p<q} t_{p,q}) aligns miss terms (−1/φ_p) and
hit terms (≈1) per q; in the random model BMsum(β*,X)/Main(X) → 2
(miss terms alone give liminf ≥ 1), since most Main mass has
ord_q(4) > X, where each q-group is a single term. BMHypFour is a
sufficient but heuristically false strengthening of HT-AD — formalized
to pinpoint where uniformity over phases breaks the large-sieve
analogy. Do not cite as plausible input. Open (no unconditional
disproof known). -/
```

### 4.2 Plausibly-true restricted variant (recommended addition, not in tree as read)

Fixed-period coefficients, with the `m0+1` trick to exclude the
vacuous period `0` (`a ≡ b [MOD 0]` means `a = b`, which would let
*arbitrary* `β` — i.e. uniform BMHypFour, heuristically false —
smuggle itself into the periodic class; see pitfall P5):

```lean
/-- **Periodic-coefficient bilinear hypothesis (base 4).** For every
period m0+1 and every bounded β periodic mod (m0+1), the bilinear sum
is o(Main). Plausibly true at √Main scale per residue class (fixed
period); strictly stronger than HT-AD (β≡1 is periodic); open. -/
def BMHypFourPer (k : ℤ) : Prop :=
  ∀ (m0 : ℕ) (β : ℕ → ℂ), (∀ q, ‖β q‖ ≤ 1) →
    (∀ a b : ℕ, a ≡ b [MOD m0 + 1] → β a = β b) →
    Asymptotics.IsLittleO Filter.atTop (bmSumFour β k)
      (fun X => ((mainFour k X : ℝ) : ℂ))

theorem HTADFour_of_BMHypFourPer {k : ℤ} (h : BMHypFourPer k) : HTADFour k := by
  -- apply h 0 (fun _ => 1): bounded by norm_one, periodic by rfl;
  -- then bmSumFour_one + norm transfer as in HTADFour_of_BMHypFour.
  -- [SCRATCH]-verified pattern (App. A, suffix-S form).
```

A Dirichlet-character formulation (`∀ (m0) [NeZero m0]
(χ : DirichletCharacter ℂ m0), IsLittleO … (bmSumFour (fun q =>
χ (q : ZMod m0)) k) …`, boundedness automatic by
`DirichletCharacter.norm_le_one`) is equivalent modulo finite
`p < m0` discrepancies (Fourier expansion on `(ZMod m0)ˣ`; relevant
`q` are coprime to `m0` once `p ≥ m0`) and should only be added if a
character-shaped statement is wanted downstream; the periodic form
above implies HT-AD in one line with no `ZMod 1` principal-character
subtlety. Base-2 duplicate (`BMHypTwoPer`) by identical proof with
`bmSumTwo` if the lead wants both tracks.

### 4.3 Pitfalls (all hit or nearly hit)

1. **Quantifier order.** `BMHypFour` is `∀β, IsLittleO` (rate depends
   on `β`). The uniform-sup variant
   `∀ε>0, ∀ᶠX, ∀β bounded, ‖·‖ ≤ ε‖Main‖` is a *different, stronger,
   heuristically false* statement (ratio `→2`, §2.3). If ever written,
   name it e.g. `BMHypFourUnif` with the false-strengthening warning;
   never silently substitute it for `BMHypFour`.
2. **No reverse implication.** Do not state/prove
   `HTADFour_of_BMHypFour` converses or `BMHypFour_iff_HTADFour`
   (modelled false). The iff pattern from Phases 24–25 does *not*
   apply: phases `β(q)` are inserted *inside* the `q`-sum, where
   `Finset.sum_comm`-type rearrangements cannot remove them.
3. **Indicator form.** The file's `ZMod` equality needs the `hfilter`
   conversion to `hitPrimeDivsFour` (present, `:70-83`). The
   `Nat.ModEq` form `q ≡ discLogFour k p [MOD ordFour p]` matches the
   filter predicate verbatim and needs no conversion (scratch form);
   either is fine — do not mix the two in one proof without the
   conversion. Never replace the hit class by `q ≡ a_p⁻¹`.
4. **Per-prime lemma hypotheses.** `hp` in `bmSumFour_one_per_prime`
   is unused (identity is unconditional algebra, incl. `φ_p=0` junk);
   keeping it is fine (discharge by `mem_admLeFour_iff` in the summed
   identity, as done), dropping it is optional cleanup. Do not
   "strengthen" it to a character-sum identity — not needed.
5. **Period `0` trap (§4.2).** `∀ m0, periodic [MOD m0]` with `m0=0`
   allowed is exactly uniform `BMHypFour`. Use `m0+1` or an explicit
   `0 < m0` hypothesis. This is the one-line difference between the
   plausibly-true and heuristically-false statements.
6. **Casts.** Keep `(Nat.totient (ordFour p) : ℂ)⁻¹` and cast `Main`
   on the right side only: `(fun X => ((mainFour k X : ℝ) : ℂ))`
   (matching `MVHypFour`). Norm-transfer via `Complex.norm_real`;
   do not route through ratio/tendsto forms.
7. **Chains.** Complete chains from `BMHypFour` are logically valid
   (already present) but must carry the heuristically-false warning
   wherever cited, exactly like `HTADFour_of_isLittleO_err`
   (Phase 23: "premise heuristically false"). Chains from
   `BMHypFourPer` may be cited as conditional on a plausibly-true
   strengthening of HT-AD.

## 5. Verdict and honest labeling

**Verdict.** `BMHypFour` (uniform over bounded `β`) is a *true*
implication away from HT-AD (`β≡1` specialization, `[PROVED-LEAN]`)
whose premise is **heuristically false**: both the `X`-dependent
supremum and the single fixed adversary `β*(q)=sign S_q(∞)` give
modelled ratio `→2` (miss terms alone: `liminf ≥ 1`), because almost
all Main mass sits at primes `q` with `ord_q(4) > X`, where each
per-`q` group is one term `t_{p,q} ∈ {1−1/φ_p, −1/φ_p}` and an
adversary loses nothing. The large-sieve analogy fails precisely
here: a first-moment statement with a *free phase per* `q` is not a
mean-value bound but the absolute sum `Σ|t| ≈ 2Main` in disguise.
Restricted to coefficients with finitely many atoms of unbounded
Main mass (fixed period / fixed character), the statement becomes
plausibly true at `√Main` scale — but then it contains HT-AD as its
principal component and is strictly stronger than HT-AD, so it is a
calibrated strengthening, not a route around the open problem.

Labeling recommendations for reports/docstrings:

- **Say:** "`BMHypFour` is the uniform-over-`β` bilinear strengthening
  of HT-AD: `BMHyp(β≡1)` is HT-AD by the inner-sum identity, and
  `BMHypFour ⟹ HT-AD` is kernel-checked. The uniform premise is
  heuristically false (per-`q` adversary `β*`, modelled ratio `→2`;
  Phase 27 S2 design). `BMHypFourPer` (fixed-period `β`) is the
  plausibly-true variant: modelled `O(√Main)`, strictly stronger
  than HT-AD, open."
- **Do not say:** "`BMHypFour` is a plausible large-sieve input";
  "large sieve / BV implies `BMHypFour`"; "`BMHypFour` is weaker
  than HT-AD" (it is stronger, and heuristically false);
  "`BMHypFour ⟺ HT-AD`".
- **Do not formalize:** uniform-sup forms, `HTAD ⟹ BMHyp` directions,
  per-`e_q`/`α_q` arbitrary-coefficient variants as plausible
  targets (heuristically false, §3.2), or periodic variants with
  period `0` allowed (pitfall P5).

## Appendix A. Scratch Lean verification (S2, temp file, exit 0)

Command (Windows, repo root):
`lake env lean C:\Users\davea\AppData\Local\Temp\opencode\phase27_bm_scratch.lean`
→ **EXIT:0**, no diagnostics (after two fixes during development:
`← Finset.sum_filter` orientation + `mul_comm` finish in the constant
sum; separate `isLittleO_iff` rewrites at hypothesis and goal — the
lead's `Phase27BM.lean` proofs as read compile per the Phase 27
baseline audit; S2 did not rerun `lake build`).
No `lake build`; scratch file is outside the repo, not a deliverable.

Contents (suffix `S`; `ModEq` indicator, argument order `k β X`):
`BMSumFourS`, `BMHypFourS`, `BMHypFourPerS` (period `m0+1`) defs;
`bmSumFourS_per_prime_one` (**unconditional** in `p`: `Finset.sum_sub_distrib`,
`←Finset.sum_filter` + `simp` for `ν_p`, `Finset.sum_const` +
`mainTermFour/omegaFour` + `push_cast`/`ring` for `main_p`);
`bmSumFourS_one_eq` (Phase 24 cast pattern);
`HTADFour_of_bmSumFourS_one` (generic norm transfer, reused);
`HTADFour_of_BMHypFourS` and `HTADFour_of_BMHypFourPerS`
(the latter: apply `h 0 (fun _ => 1)`, periodic by `rfl`).

## Appendix B. Scratch Python computation (S2, temp, truncated stratum)

Script `C:\Users\davea\AppData\Local\Temp\opencode\phase27_bm_scratch.py`
(reusing `research/phase22/computational/phase22_nusum.py` sieve/DLP
machinery; output `phase27_bm_scratch.json` alongside). Parameters:
`k ∈ {18,36}`, admissible `p ≤ 2·10⁵`, trial primes `q ≤ 10⁶`
(exact incidences `q ∈ ℬ_p` with `q ≤ 10⁶` by the AP sweep, hits
recomputed `q ≡ a_p (mod d_p)`). Per `q`: `e_q`, `M_q(X)`, `V_q(X)`,
`H_q(X)`, `S_q(X)`. Headline `[COMPUTED truncated]` values at
`X = 2·10⁵` (`Main_trial` = Main mass from `q ≤ 10⁶` only):

| `k` | `Main_trial` | `U=Σ_q\|S_q\|` | `Σ\|t\|` | `U/Main_trial` | singleton (`M=1`) Main fraction | groups with `V_q>1` |
|---|---|---|---|---|---|---|
| 18 | 1.237 | 2.112 | 2.112 | 1.71 | 0.948 | none |
| 36 | 4.395 | 5.804 | 5.804 | 1.32 | 0.913 | none |

Also: `U = Σ|t|` exactly at every checkpoint `X ∈ {10⁴,5·10⁴,10⁵,2·10⁵}`
for both `k` (no `q`-group mixes a hit with misses in range;
`ν_trial = 1` resp. `2`), and the trial-restricted fixed adversary
`β*` on `q ≤ 2·10⁵` (globally complete there) gives
`BMsum(β*)/Main_{q≤2·10⁵} ≈ 1.79 (k=18)`, `1.37 (k=36)`, stable from
`X=10⁴` to `2·10⁵`. Caveats: truncated to `q ≤ 10⁶` (biased to small
`e_q`; the decisive `e_q > X` mass is in cofactor primes `q > 10⁶`,
invisible here); `Main_trial ≪ Main_true`; ratios `<2` because
truncated `ν_trial ≪ Main_trial` by Poisson noise at these tiny
counts (Phase 22 caveats apply). The computation is a consistency
check on (‡)/(D1) mechanics, not evidence for/against the verdict
beyond the model.

Scale recomputation (S2, from Phase 17 exact `(p,φ_p)` records):
`S(10⁵)→S(10⁶)`: `1.488→1.662 (k=18)`, `2.896→3.258 (k=36)`;
`Main_μ` (model `μ_p` of Phase 26 App. B): `5.32→7.13 (k=18)`,
`11.03→14.80 (k=36)` — decade increments `≈1.8`/`3.8`, i.e.
`Main_μ ≍ log X` scale (§2.1 scale note).

## Appendix C. Sources

- Definitions: `Phase15HDBridge.lean:38-95`
  (`admFourBool/admLeFour`, `ordFour`, `discLogFour`,
  `bigPrimeDivsFour`, `hitPrimeDivsFour`, `nuFour`, `omegaFour`,
  `mainTermFour`, `mainFour`), `:108-176` (`mem_admLeFour_iff`,
  `discLogFour_spec/coprime`, `mem_bigPrimeDivsFour_iff`,
  `charSumFour_one`).
- HT-AD/AvgChar/MV equivalences: `Phase23HTAD.lean:304-311,383-407`;
  `Phase24AvgChar.lean:35-39,280-342`;
  `research/phase24/PHASE24_AVGCHAR_AUDIT.md` §§1–2;
  `Phase25MV.lean:37-185`; `research/phase25/PHASE25_MV_AUDIT.md`
  §§1–4 (collapse `t_{p,q}=(φ_p−1)/φ_p / −1/φ_p`, MV-L2 false
  strengthening pattern).
- Second-moment insufficiency: `research/phase26/PHASE26_LSQ_DESIGN.md`
  §§2–5 (random-residue model, `Main_μ` data, finite fibres
  `φ_p→∞` §1.2, countermodels); `Phase26LSQ.lean:1-31`.
- Lead formalization audited: `Phase27BM.lean` (full file, 215 lines);
  `research/phase27/PHASE27_BASELINE_AUDIT.md` (build/axiom status as
  read there; not rerun by S2).
- Data/fits: `research/phase17/PHASE17_FINAL_REPORT.md:48-53`,
  `research/phase17/computational/phase17_hd_divergence2.json`
  (exact `p,d_p,φ_p` records);
  `research/phase22/PHASE22_NUSUM_GROWTH.md` (truncated ν/Main data,
  `S(X)` values); `research/phase22/computational/phase22_nusum.py`
  (sieve/DLP machinery reused in App. B).

*End of design.*
