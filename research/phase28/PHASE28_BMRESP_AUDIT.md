# Phase 28 (S1) — BMResp Truth Audit: the gcd(d_p,M)>1 bias B_r

**Scope.** Truth audit of the fixed-modulus periodic hypothesis
`BMRespHypFour k M` (base 4; base-2 parallel remarks only), continuing
Phase 27 S3 (`research/phase27/PHASE27_BM_REDTEAM.md` §3.2–3.3, §4.3)
and Phase 27 S2 (`research/phase27/PHASE27_BM_DESIGN.md` §3.2, §4.2),
using the adopted definition in `ProofGen/Erdos479/Phase28BMResp.lean`.
Questions: (1) restate the definition exactly for Lean; (2) derive the
CRT bias `B_r` when `gcd(d_p,M)>1` exactly; (3) decide whether
`B_r = o(Main)` per residue class is plausible, false, or open —
separately for generic `(k,M)` and for special algebraic `(k,M)`.

**Deliverable.** This file only. No Lean file was edited and no
`lake build` was run (per instructions; the adopted
`Phase28BMResp.lean` is audited as read, its build status is the
lead's Phase-28 verification, cf. `PHASE28_FINAL_REPORT.md` §4).
Supporting computation: `research/phase28/computational/bmresp_bias.py`
(+ `bmresp_bias_output.txt`), μ-weighted census to `X=5·10⁴` (§6).

**Labels.** `[PAPER]` = elementary derivation written out here;
`[HEURISTIC]` = random-model/Chebotarev-type plausibility, not a
theorem; `[COMPUTED]` = exact `(d_p,a_p)` census with Phase-26 μ_p
weights (script §6); `[AUDIT]` = read/grep of repo files. Unconditional
truth status of BMResp (even at `f≡1`, i.e. HT-AD) is **open**; all
verdicts below are model-conditional.

## 0. Executive verdict

| # | Item | Verdict |
|---|---|---|
| 1 | Lean shape: keep the adopted per-`M` definition verbatim (`Phase28BMResp.lean:38-41`, §1.2). `M` general in the def (no `NeZero`, no `1≤M`); `[NeZero M]` only in the per-residue equivalence lemma; instantiate concrete `M≥3` in use | Recommendation §5 |
| 2 | `BMRespHypFour k M ⟺ ∀r, S_r = o(Main)` (`M≥1`), via `f = 1_{{r}}`; strictly stronger than HT-AD for `φ(M)>1` (sum over `r` vs each `r`) | `[PAPER]` §1.3 (lemma not yet in repo; statement proposed §5) |
| 3 | Exact CRT bias (unit `r`, `g_p=gcd(d_p,M)`): `E_p = (m_p/φ(M))·(φ(g_p)·1[a_p≡r (g_p)] − 1)`, conditional hit probability `φ(g_p)/φ_p` or `0` — **not** `1/φ_p` when `g_p>1` | `[PAPER]` §2.2–2.3 (Phase 27 S3 §3.2 formula confirmed and extended to general `f`/characters) |
| 4 | Magnitude if equidistribution fails: `B_r ≍ κ_r·Main`, `κ_r = Σ_{g|M,g>1} (c_g/φ(M))(φ(g)π_{g,r}−1)`, `c_g>0` main-mass fraction, `π` = main-weighted `a_p mod g` proportions. Mass fractions are **positive** generically (`c^{(3)}≈0.38–0.59` μ-weighted at `X=5·10⁴`, §6), so vanishing cannot come from mass vanishing — it must come from `π_{g,s}→1/φ(g)` | `[PAPER]` formula §2.4; `[COMPUTED]` mass §6 |
| 5 | Generic `(k,M)` (e.g. `k∈{36,18,6,10}`, `M=3,4,5`): counting proportions of `a_p mod h` inside `{h|d_p}` are uniform within noise, tail μ-weighted proportions move to uniform, `|B_r|` saturates `O(1)` | **[PLAUSIBLY TRUE (conditional)]** on `Main→∞` + per-residue equidistribution + Poisson fluctuation `O(√Main)` (§3.1, §6) |
| 6 | Dependent `(k,M)`: if `[k]=λ[4]` in `ℚˣ/(ℚˣ)^ℓ`, `λ≠0`, for an odd prime `ℓ|M` (e.g. `k=108,432,54` at `ℓ=3`, `k=972,3888` at `ℓ=5`), then `a_p mod ℓ` concentrates on `λ` (~96–99% counting) and `B_χ ≍ const·Main`, `const≠0` | **[HEURISTIC-FALSE]** for those `(k,M)` (§3.2, §6). Extreme subcase `k=±2ⁿ`: concentration is exact (`π=1`), elementary forcing lemma [PAPER] §3.3 |
| 7 | Universal claim "`BMRespHypFour k M` plausibly true for all even `k`, all `M≥3`" | **False as stated** (`[HEURISTIC]` counterexamples in row 6 lie inside the repo's even-`k` scope). Prime factors of `M` alone do **not** falsify it (row 5); falsity is a `(k,M)`-relation phenomenon |

**Bottom line.** Adopted Lean definition: correct and keepable.
Truth: split verdict —
**[PLAUSIBLY TRUE (conditional)] for generic `(k,M)`,**
**[HEURISTIC-FALSE] for Kummer-dependent `(k,M)`,**
**[OPEN] unconditionally** (HT-AD itself is open).
The bias formula and the exact extra input needed are boxed in §2.3/§2.4;
the docstring caveat to add is in §5.3. No repair of the *definition*
is needed; a repair of the *plausibility prose* is.

Notation (base 4, repo names). `d_p = ordFour p = orderOf (4:ZMod p)`,
`a_p = discLogFour k p` (`4^{a_p}≡k (mod p)`, `0≤a_p<d_p`,
`gcd(a_p,d_p)=1` for adm `p`; `Phase15HDBridge.lean:47-54,118-147`),
`φ_p = Nat.totient d_p`, `ℬ_p = bigPrimeDivsFour k p` (prime
`q∣4^p−k`, `q>p`, `q∤d_p`; `Phase15HDBridge.lean:57-58`),
`ω_p=#ℬ_p`, `m_p = mainTermFour k p = ω_p/φ_p`,
`Main(X)=mainFour k X = Σ_{adm p≤X} m_p` (`:76-87`),
`c_{p,q} = 1[q≡a_p (mod d_p)] − 1/φ_p ∈ {1−1/φ_p, −1/φ_p}`.
For brevity `p` below always ranges over `admLeFour k X` unless stated.

## 1. Exact statement

### 1.1 Per-residue sums

For fixed `M≥1` and `r∈ZMod M` define (real-valued; the Lean version
is complex via the same embedding)

```
S_r(X) := Σ_{adm p≤X} Σ_{q∈ℬ_p, (q:ZMod M)=r} c_{p,q}.
```

Grouping the pairs `(p,q)` by the finite set of classes `r∈ZMod M`
(Heuristic-free finite algebra `[PAPER]`):

```
Σ_{adm p≤X} Σ_{q∈ℬ_p} f(q mod M)·c_{p,q} = Σ_{r∈ZMod M} f(r)·S_r(X).   (1)
```

In particular `Σ_r S_r(X) = Σ_{p,q} c_{p,q} = νSum−Main` (the HT-AD
sum, `Phase27BM.lean:141-153`): HT-AD is the single summed functional,
BMResp is all `M` functionals simultaneously.

### 1.2 Adopted Lean definition (keep verbatim)

`ProofGen/Erdos479/Phase28BMResp.lean:38-41` (base 4; base-2 at
`:44-47`):

```lean
def BMRespHypFour (k : ℤ) (M : ℕ) : Prop :=
  ∀ f : ZMod M → ℂ, (∀ r, ‖f r‖ ≤ 1) →
    Asymptotics.IsLittleO Filter.atTop (bmSumFour (fun q => f (q : ZMod M)) k)
      (fun X => ((mainFour k X : ℝ) : ℂ))
```

with `bmSumFour` (`Phase27BM.lean:37-41`) the double sum with the
**ZMod-cast indicator** `if (q:ZMod d_p) = ((a_p:ℕ):ZMod d_p) then 1
else 0`. Phase 27 S3 §4.3 recommended a separate
`BMRespDoubleSumFour` with the ModEq indicator; the adopted reuse of
`bmSumFour β` with `β(q)=f(q mod M)` is mathematically identical and
structurally better (no duplicated double sum to drift):

- ZMod-cast indicator `↔` ModEq indicator
  `if q ≡ a_p [MOD d_p] then (1:ℂ) else 0` pointwise, by
  `(ZMod.natCast_eq_natCast_iff _ _ _)` (all moduli, no `NeZero`
  needed; this is the repo `hfilter` pattern,
  `Phase27BM.lean:70-83`). So the adopted def *is* the statement
  `∀f bounded, Σ_{p}Σ_{q∈ℬ_p} f(q mod M)(1[q≡a_p]−1/φ_p) = o(Main)`.
- `∀f` and the bound `(∀r,‖f r‖≤1)` sit **outside** `IsLittleO`
  (rate may depend on `f`), matching `BMHypFour`/`AvgCharHypFour`
  shape (`Phase27BM.lean:52-55`). Good: specialization at `f≡1`
  (`fun _ => 1`, bound `by simp`) is unconditional in `M`
  (`HTADFour_of_BMRespHypFour`, `Phase28BMResp.lean:62-72`,
  including `M=0,1`; per-prime identity needs no admissibility,
  Phase 27 S3 §1.1).

Reconciliation with Phase 27 S2 §4.2 (`BMHypFourPer`: `∀m0 β, β`
periodic mod `m0+1`): factoring a periodic `β:ℕ→ℂ` (period `M≥1`)
through `ZMod M` is a bijection onto such `f`, so
`BMHypFourPer k ⟺ ∀m0, BMRespHypFour k (m0+1)` `[PAPER]` at the level
of the sums (formalizing that iff is optional; the per-`M`
parameterization is strictly more flexible). S2's `m0+1` trick exists
only because the period is *inside* the `∀`; with `M` outside (adopted
shape) there is nothing to smuggle. **Hazard:** never assert
`∀M, BMRespHypFour k M` as a plausibility claim — at `M=0`,
`ZMod 0 = ℤ` and `f` ranges over arbitrary bounded functions of `q`,
i.e. `BMRespHypFour k 0` is (up to the indicator form) arbitrary-`β`
`BMHypFour`, heuristically false (Phase 27 §2). The safe conjunction
is `∀m0, BMRespHypFour k (m0+1)`.

### 1.3 Equivalence to per-residue cancellation `[PAPER]`

**Claim.** For `M≥1` (`[NeZero M]` in Lean):
`BMRespHypFour k M ⟺ ∀r:ZMod M, S_r = o(Main)` (with `S_r` as the
complex sum, e.g. `bmSumFour (fun q => if (q:ZMod M)=r then 1 else 0) k`).

*Proof sketch.* (⇒) Take `f = 1_{{r}}`: `f(a)=if a=r then 1 else 0`,
`‖f a‖≤1` by cases; (1) collapses to `S_r`. (⇐) By (1) and
`‖f r‖≤1`, `‖Σ_r f(r)S_r(X)‖ ≤ Σ_r ‖S_r(X)‖`, a *finite* sum of
`o(Main)` terms (finite `ZMod M` for `M≥1`), hence `o(Main)`. ∎

Consequences, all `[PAPER]`:

- BMResp ⟺ per-residue cancellation `S_r=o(Main)` for every `r`;
  HT-AD is only `Σ_r S_r = o(Main)`. Strictly stronger whenever the
  class set has a nontrivial unit class to isolate (schema
  countermodel Phase 27 S3 §2.1; arithmetic separator §3.2–3.3).
- Finite-`M` bonus: pointwise-in-`f` little-o **equals**
  uniform-in-`f` little-o here, because
  `sup_{‖f‖≤1}|Σ_r f(r)S_r| = Σ_r|S_r|` (align phases per class) is a
  finite sum. The §2.2 "uniform is a misnomer" trap of arbitrary-`β`
  BMHyp disappears for `M≥1`; it returns at `M=0` (infinitely many
  classes `= Σ_q|C_q|` envelope).
- The equivalence needs `M≥1` only for the finite partition; the
  *definition* needs nothing. Hence the recommended split in §5:
  general `M:ℕ` in the def, `[NeZero M]` in this lemma.

### 1.4 Degeneracies (docstring must warn)

- `M=0`: `ZMod 0≃ℤ`; `BMRespHypFour k 0` = arbitrary-`β` BMHyp
  (heuristic-false, envelope `≍2·Main`). The implication
  `BMRespHypFour k 0 ⟹ HT-AD` in Lean remains true and harmless;
  never instantiate `0` for plausibility.
- `M=1`: `ZMod 1` subsingleton; BMResp ⟺ HT-AD exactly (repackaging).
- `M=2`: units `={1}`, `S_0≡0` on adm pairs (`q≡0 mod 2` forces
  `q=2≤p`, impossible), `S_1` = HT-AD sum. BMResp ⟺ HT-AD exactly.
- `M≥3`: first genuinely stronger cases (`φ(M)≥2`). Canonical
  instance recommended in §5: `M=3`.

**No `Main→∞` is needed for the definition or the HT-AD derivation**
(it is needed for *truth*: `O(1)` legacy/non-unit contributions are
`o(Main)` only if `Main→∞`, §2.5; in the repo's complete chains
`Main→∞` is already an assumption via abc + reciprocal divergence).

## 2. The CRT bias: exact formula

### 2.1 Model (explicitly heuristic)

For fixed adm `p`, model the `ω_p` elements of `ℬ_p` as
(mean-field)/Poisson over **unit classes mod `L_p=lcm(d_p,M)`**:
each unit class mod `L_p` equally likely, counts Poisson with mean
`ω_p/φ(L_p)` per class, independent across classes and across `p`.
This is the same random model underlying HT-AD plausibility
(`q mod d_p` uniform over the `φ_p` unit classes; Phase 27 S2 (A1),
Phase 26), with `mod M` adjoined. Everything labelled "bias" below is
the expectation of `S_r` in this model, with the *actual* `a_p,d_p,ω_p`
inserted — i.e. `B_r(X)` is a concrete deterministic sequence in
`(a_p,d_p,m_p)`; only `S_r = B_r + fluctuation` is heuristic.

Correction to S2 §3.2's atom argument: S2 modelled each atom
`{q≡r}` with hit probability `1/φ_p` unconditionally. That is false
conditionally on the atom when `gcd(d_p,M)>1` (§2.2) — this is
precisely the S3 §3.2 caveat, now derived in full generality.

### 2.2 Conditional hit probability `[PAPER]` (within the model)

Fix unit `r∈(ZMod M)^×`, `g=gcd(d_p,M)`, `L=lcm(d_p,M)=d_pM/g`.
Reduction `(Z/L)^×→(Z/M)^×` is surjective with fibres of size
`φ(L)/φ(M)`; `φ(L)=φ(d_p)φ(M)/φ(g)` (primewise identity
`φ(lcm(a,b))=φ(a)φ(b)/φ(gcd(a,b))`, `φ(1)=1`). Hence
`P(q≡r (mod M)) = 1/φ(M)`. By CRT there is **exactly one** class mod
`L` with `q≡a_p (d_p)` and `q≡r (M)` if `a_p≡r (mod g)`, and none
otherwise (it is a unit class iff both components are units — `a_p`
is a unit mod `d_p` by adm, `r` by assumption). Therefore

```
P(q≡a_p ∧ q≡r) = 1[a_p≡r (mod g)] / φ(L),
P(q≡a_p | q≡r) = 1[a_p≡r (mod g)] · φ(g)/φ(d_p)
               = { φ(g)/φ_p  if compatible;  0  if not }.        (2)
```

For `g=1`: `φ(1)=1`, always compatible, conditional probability
`=1/φ_p` — the prompt's "independent-ish (CRT)" case, bias exactly 0.
For `g>1` the conditional probability is inflated by the factor
`φ(g)` on compatible classes and killed on incompatible ones.
(This corrects the garbled factor in the task sketch; (2) is the
whole mechanism.)

### 2.3 Bias formulas `[PAPER]`

Per-`p` expectation of the `r`-contribution (expected hit count minus
`φ_p⁻¹`× expected class count):

```
E[contrib. of p to S_r]
  = ω_p·( 1[a_p≡r(g)]/φ(L) − 1/(φ(M)φ_p) )
  = (m_p/φ(M))·( φ(g)·1[a_p≡r (mod g)] − 1 ),        m_p=ω_p/φ_p.  (3)
```

**Boxed bias (unit `r`):**

```
B_r(X) := Σ_{adm p≤X} (m_p/φ(M))·(φ(g_p)·1[a_p≡r (mod g_p)] − 1),
          g_p = gcd(d_p,M).                                          (B_r)
```

Equivalent forms, each `[PAPER]` from (3):

(a) **General `f`** (unit average notation
`⨍_r` = average over `(Z/M)^×`):

```
B_f(X) = Σ_p m_p·( ⨍_{r∈(Z/M)ˣ, r≡a_p (mod g_p)} f(r) − ⨍_{r∈(Z/M)ˣ} f(r) ).  (4)
```

The first average is over the fibre above `a_p mod g_p`
(`φ(M)/φ(g_p)` classes). `g_p=1`: fibre = all units, difference `0`
for every `p`. `f` constant on units (e.g. `f≡1`): difference `0`
for every `p` — total bias over `r` vanishes **termwise**, see §2.3(c).

(b) **Character form.** Let `χ` be a nonprincipal Dirichlet character
mod `M` with (primitive) conductor `h|M`, `χ_*` the primitive character
mod `h`. Summing (3) against `χ(r)` (nonprincipal ⇒ unit-average term
vanishes; fibre sum `Σ_{r≡a(g)}χ(r)` is `0` unless `χ` is trivial on
the fibre subgroup `1+gℤ`, i.e. unless `h|g`, in which case it equals
`χ_*(a_p)`):

```
B_χ(X) = Σ_{adm p≤X, h|d_p} m_p·χ_*(a_p mod h).                      (5)
```

(`h|gcd(d_p,M) ⟺ h|d_p` since `h|M`.) For general unit-supported `f`,
Fourier expansion on `(Z/M)^×` gives `B_f = Σ_{χ≠1} f̂_χ B_χ` with the
obvious finite coefficients. Hence, within the model,

```
[∀f, B_f=o(Main)] ⟺ [∀h|M, h>1, ∀ primitive χ mod h:
                      Σ_{p: h|d_p} m_p·χ_*(a_p) = o(Main)]          (6)
```

— finitely many explicit equidistribution conditions on `a_p mod h`,
one per conductor. This is the precise analytic content beyond HT-AD.

(c) **Sum over `r`.** For fixed `p`, exactly `φ(M)/φ(g_p)` unit classes
`r` satisfy `r≡a_p (mod g_p)`, so `Σ_{unit r}(φ(g_p)1[·]−1)=0`:
`Σ_{unit r} B_r = 0` termwise. Consistently, `f≡1` has `B_f≡0`:
HT-AD's difficulty is *not* bias but fluctuation `(S_1 − 0)`.
The task sketch's phrase "total bias = 0 exactly (HT-AD content)"
should be corrected to: total bias vanishes by CRT fibre counting;
HT-AD content is the centred fluctuation cancellation.

### 2.4 Mass decomposition and the κ_r criterion `[PAPER]`

Decompose (B_r) by the exact gcd `g|M` (only `g>1` contributes):

```
B_r(X) = Σ_{g|M, g>1} (1/φ(M))·( φ(g)·M_{g,r mod g}(X) − M_g(X) ),   (7)
M_g(X)    := Σ_{adm p≤X, gcd(d_p,M)=g} m_p,
M_{g,s}(X):= Σ_{p: gcd=g, a_p≡s (mod g)} m_p,   s∈(Z/g)^×.
```

If limits exist, write `c_g = lim M_g/Main` (mass fraction),
`π_{g,s} = lim M_{g,s}/M_g` (main-weighted proportions of
`a_p mod g` inside `{gcd=g}`, when `c_g>0`), `δ_{g,s}=π_{g,s}−1/φ(g)`.
Then

```
B_r/Main → κ_r := Σ_{g|M,g>1} (c_g/φ(M))·(φ(g)π_{g,r mod g} − 1)
                 = Σ_{g>1} (c_g·φ(g)/φ(M))·δ_{g, r mod g},           (8)
Σ_{unit r} κ_r = 0   (per-g fibre count, §2.3(c)).
```

Read-off:

- `π_{g,s}=1/φ(g)` for all `g,s` with `c_g>0` ⟹ `κ_r=0` ∀`r`.
  More precisely (finite `M`) `B_r=o(Main)` ∀`r` ⟺ the character sums
  (6) are `o(Main)`; proportion form: deviations
  `M_{g,s}−M_g/φ(g)` must be `o(Main)` (not merely `o(M_g)` if
  `c_g→0` — then that `g` is automatically harmless).
- If some `κ_r≠0` (equivalently some character sum in (6) is
  `≍Main`), then `Σ_r κ_r=0` forces another `κ_{r'}≠0`, and aligning
  `f` phases per class (`f(r)=conj sign κ_r`, or an indicator) gives
  `B_f ≍ Main`: BMResp fails in the model. Per-residue bias is
  proportional to `Main` with `r`-dependent constant — the prompt's
  `κ_r − (mass fraction)` guess is (8) (`π` form), with the
  `−1` mass term cancelling exactly under summation.
- Trivial deterministic bound `|B_χ| ≤ Σ_{h|d_p} m_p =: M^{(h)}`
  shows the only automatic rescue is `M^{(h)}=o(Main)` (mass
  vanishing). §3/§6: for generic `k` this rescue is **not** available
  (`h=3` mass fraction `≈0.4`), so equidistribution is load-bearing.

Note `g=2` never contributes: `φ(2)=1`, `a_p≡1 (mod 2)` forced
(`gcd(a_p,d_p)=1`, `2|d_p`), factor `φ(2)·1−1=0`. The `2`-part enters
only through `g=4,8,…` (§3.4).

### 2.5 Non-unit residues `[PAPER]`

If `gcd(r,M)>1`, pick prime `ℓ|r`, `ℓ|M`. Then `q≡r (M) ⇒ ℓ|q ⇒ q=ℓ`,
but `q∈ℬ_p` requires `q>p`; only `p<ℓ` can contribute — finitely many
pairs total. So `S_r(X)` is **eventually constant** (often `0`:
for even `r` mod `2^e`, `q=2` impossible since `p≥3`). Model bias
`B_r≡0`. Hence non-unit classes contribute `o(Main)` iff
`Main→∞` (or the constant is `0`). Reduction: BMResp truth ⟺ unit
classes (§2.4) + `Main→∞`. This also disposes of the `f`-values at
non-units (arbitrary in the Lean def; asymptotically irrelevant).

### 2.6 Fluctuation scale `[HEURISTIC]` (same status as HT-AD)

Poisson thinning per `p`: with `N_{hit,r},N_{miss,r}` independent
Poisson (means `μ_hit`, `μ_r−μ_hit` from §2.2),
`Var_p(S_r) = μ_hit(1−1/φ_p)² + μ_miss/φ_p² ≤ m_p·φ(g_p)/φ(M) + m_p/(φ_p φ(M)) = O_M(m_p)`.
Summed: `Var(S_r) = O_M(Main)`, typical size `O(√Main)=o(Main)` iff
`Main→∞`. Same for `S_f`, `‖f‖≤1` (constant depends on fixed `M`).
So in the model

```
S_r = B_r + O_p(√Main),   BMResp ⟺ [B_r=o(Main) ∀r] + [Main→∞]     (9)
```

with the fluctuation half exactly HT-AD-strength. The prompt's
"`BMResp ⟺ B_r=o(Main)`" is (9) read inside the model — not an
exact Lean equivalence (the exact equivalence is §1.3 with `S_r`).

## 3. When does the bias vanish? (truth analysis)

The question (6)/(8) reduces to: for each fixed `h|M`, `h>1`, is
`a_p mod h` equidistributed over `(Z/h)^×` under `m_p`-weights along
`{adm p : h|d_p}` (when that population has positive main-mass
fraction)? Two inputs must *both* hold heuristically:
(i) the population `{h|d_p}` has a definite density/mass fraction
(possibly `0` — harmless), and (ii) `a_p mod h` is uniform inside it.
Input (ii) is a Chebotarev-type statement in the Kummer tower
`ℚ(ζ_{ℓ^e}, 4^{1/ℓ^e}, k^{1/ℓ^e})` (`e=v_ℓ(h)`; Phase 27 S3 §3.2) —
expected generically (Galois group transitive on the `s`-fibres
above a fixed valuation pattern), with failure exactly when the
Kummer classes of `k` and `4` become dependent (§3.2). Note the
needed equidistribution is **main-weighted** (`m_p=ω_p/φ_p`), not
merely counting equidistribution of `a_p mod h` among adm `p`; the
numerics (§6) check both, and the distinction is legacy-dominated
but real at finite `X`.

### 3.1 Generic case: plausibly true

For `k` multiplicatively independent from `4` at every level `h|M`
(e.g. the tested `k∈{36,18,6,10}` at `h=3,4,5`: prime-exponent
vectors of `k` mod `h` are not scalar multiples of that of `4`,
§3.2), `[COMPUTED]` §6 shows:

- mass fractions are **not** small: `M^{(3)}/Main_μ ≈ 0.38–0.59`,
  `M^{(5)}/Main_μ ≈ 0.13–0.23`, `M^{(4)}/Main_μ ≈ 0.06–0.11` at
  `X=5·10⁴` (μ-weights; cumulative fractions stable in `X`).
  `gcd(d_p,M)>1` is a positive-proportion event per prime `ℓ|M`
  (heuristically: `ℓ|ord_p(4)` is a fixed Frobenius condition of
  density in `(0,1)`; no mechanism forces it to `0` or `1` for
  generic `k`). So §2.4's automatic rescue is unavailable and
  equidistribution must (and numerically does) do the work.
- counting proportions of `a_p mod 3` inside `{3|d_p}` are uniform
  within sampling noise (e.g. `k=36`: `0.500/0.500`, `n=848`;
  `k=18`: `0.536/0.464`, `n=291`).
- μ-weighted cumulative proportions deviate more (legacy: finitely
  many small-`p`, small-`φ_p` terms carry large `μ_p/φ_p` weight and
  persist), but **tail** (`2·10⁴<p≤5·10⁴`) weighted proportions are
  close to uniform (`k=36,h=3`: `0.509/0.491`; `k=18`: `0.564/0.436`)
  and the increments `ΔB_1/ΔMain_μ` on `[2·10⁴,5·10⁴]` are
  `|·|≤0.03`, i.e. `B_r` saturates at `O(1)` while `Main_μ` grows —
  exactly the `B_r=O(1)=o(Main)` picture of Phase 27 S3 §3.2,
  now to `5·10⁴` and four generic `k`.

Verdict for generic `(k,M)`: **[PLAUSIBLY TRUE (conditional)]** —
conditional on `Main→∞`, on (6) (main-weighted equidistribution of
`a_p mod h` for the finitely many `h|M`), and on the Poisson
fluctuation model (9) shared with HT-AD. No step is proved; each is
the same epistemic type as HT-AD plausibility, plus the finite
character conditions (6).

### 3.2 Kummer-dependent case: heuristic falsity at odd primes `[HEURISTIC]`

Let `ℓ` be an odd prime, `[x]` the class of `x∈ℚˣ` in
`ℚˣ/(ℚˣ)^ℓ` (prime-exponent vectors mod `ℓ`; sign invisible, `ℓ` odd).

**Predictor.** If `[k]=λ[4]` with `λ∈F_ℓ^×` — i.e.
`k = 4^λ·t^ℓ` for some `t∈ℚˣ` — then inside `{ℓ|d_p}` the class
`a_p mod ℓ` concentrates on `λ`: the `ℓ`-th-power test
`k/4^s ∈ (F_p^×)^ℓ` holds for `s=λ` always (`=t^ℓ`), and in the
**top-valuation case** `v_ℓ(d_p)=v_ℓ(p−1)` it is also necessary
(`k/4^s∈(F_p^×)^ℓ ⟺ a_p≡s (mod ℓ)` there; the top-valuation
subpopulation has positive density by finite-level Chebotarev in
`ℚ(ζ_{ℓ²},4^{1/ℓ},k^{1/ℓ})`). Off the top case the test is vacuous
and `a_p mod ℓ` is (heuristically) uniform; hence
`π_λ > 1/(ℓ−1)≥1/ℓ` strictly (data: `π_λ≈0.96` counting at `ℓ=3`,
`≈0.98` at `ℓ=5`), and for the quadratic (resp. detecting) character
`B_χ/Main → c^{(ℓ)}·(Σ_s π_sχ(s)) ≠ 0`. BMResp at any `M` divisible
by `ℓ` is then **[HEURISTIC-FALSE]** (model (9): `S_{r=λ}` has ratio
`κ_λ≠0`; fluctuation `o(Main)` cannot cancel a `Θ(Main)` bias).

Computed examples (§6, counting proportions inside `{ℓ|d_p}`):
`k=108=4·3³` (`λ=1,ℓ=3`): `0.959` at `s=1`;
`k=432=4²·3³` (`λ=2`): `0.967` at `s=2`;
`k=54=2·3³` (`λ=2`, since `[2·3³]=(1,0)=2·(2,0)=2[4]`): `0.967` at `s=2`;
`k=972=4·3⁵` (`λ=1,ℓ=5`): `0.986` at `s=1`;
`k=3888=4²·3⁵` (`λ=2,ℓ=5`): `0.979` at `s=2`.
μ-weighted `B_1/Main_μ` at `X=5·10⁴` for `M=3`: `+0.161` (`k=108`),
`−0.190` (`k=432`), `−0.153` (`k=54`), stable from `X=10³`
(`|ratio|` moves `<0.03` over `10³→5·10⁴`) — a `Θ(Main)` bias, not
saturating `O(1)`. Controls with independent classes
(`k=162,288,60` at `ℓ=3`) are balanced (`0.47–0.54` counting).
All of `108,432,54,972,3888` are even, i.e. inside the Four-track
chain hypothesis `hk_even` (`Phase28BMResp.lean:88-95`): the
universal plausibility claim fails inside the repo's own scope.

Boundary cases of the predictor (do not overclaim a classification):
`[k]=0` (`k=t^ℓ`, e.g. `k=27,125` at `ℓ=3`): no concentration
(counting `≈uniform`, thin population — top case is *excluded* by
`ℓ|d_p`, forcing `v_ℓ(d_p)<v_ℓ(p−1)`); no bias at level `ℓ`
predicted. Prime powers `ℓ^e`: relations in
`ℚˣ/(ℚˣ)^{ℓ^e}` refine the picture level by level (data at `h=9`
for `k=432`: mass concentrated on the three lifts of `λ=2 mod 3`,
roughly uniform among lifts — level-3 bias, no level-9 bias);
a complete classification is **not** claimed. The exact criterion
remains (6); Kummer dependence is the heuristic predictor of its
failure.

### 3.3 Global forcing: `k=±2ⁿ` `[PAPER]` lemma + `[HEURISTIC]` consequence

Stronger than §3.2 (concentration `π=1`, not `≈0.96`): if
`k=ε·2ⁿ`, `ε=±1`, `n≥0`, then for every adm `p` and every **odd**
`g|d_p`,

```
2·a_p ≡ n (mod g),   i.e. a_p ≡ n·2⁻¹ (mod g).                        (10)
```

*Proof sketch.* In `F_pˣ`, `2^{2a_p}=4^{a_p}≡ε2ⁿ`, so `ε∈⟨2⟩`
(if `ε=−1`, `e:=ord_p(2)` is even and `−1=2^{e/2}`), and with
`d=ord_p(4)=e/gcd(e,2)`: positive case gives `2a_p≡n (mod e)`
(`e` even forces `n` even; `e` odd gives `d=e`); negative case
gives `2a_p≡n+d (mod 2d)`. Reducing mod any `g|d` (odd `g` used
only to invert `2`; for `ε=−1` note `d≡0 (mod g)`) yields (10). ∎

Consequences. Let `s₀(h)=n·2⁻¹ mod h` for odd `h`.
If `s₀(h)` is a **unit** mod `h` and the mass fraction
`c^{(h)}>0`, then `π_{h,s₀}=1` and (8)/(5) give
`B_χ/Main→c^{(h)}χ_*(s₀)≠0`: **[HEURISTIC-FALSE]** (mass positivity
is the remaining heuristic input; data below).
If `s₀(h)` is a **non-unit**, `gcd(a_p,d_p)=1` forbids `h|d_p`
entirely: `c^{(h)}=0`, that `h` is vacuous — no bias from `h`.
Examples (computed, `M=3`, `h=3`, `s₀=n·2⁻¹ mod 3`):
`k=4 (n=2,s₀=1)`: `B_1/Main_μ=+0.213`, massfrac `0.426`, counting
`1.000` at `s=1`; `k=16 (n=4,s₀=2)`: `−0.205`;
`k=2 (n=1,s₀=2)`: `−0.212`; `k=32 (n=5,s₀=1)`: `+0.216`;
`k=−4 (n=2,s₀=1)`: `+0.255`; `k=−2 (n=1,s₀=2)`: `−0.197` — all
stable `Θ(Main)`. Vacuous example: `k=8 (n=3,s₀=0)`: no adm `p`
with `3|d_p` at all (`B^{M=3}≡0` exactly in census), but at `h=5`,
`s₀=4` forced with massfrac `0.279` and `B_4^{M=5}/Main_μ=+0.209`:
falsity is a `(k,M)`-pair property, exactly as (6) says.
For even `h` (e.g. `h=4`): positive `n≡2 (mod 4)` forces
`a_p≡n/2 (mod 4)` (`k=4`: `B_1^{M=4}/Main_μ=+0.086`); negative `k`
does **not** force `a_p mod 4` (`k=−4`: proportions `0.489/0.511`
weighted, massfrac `1.000`) — the `(n+d)/2` term in the proof varies.

### 3.4 The 2-adic caveat

`d_p|(p−1)/2` (base `4` is a square), so `v₂(d_p)≤v₂(p−1)−1`: the
"top-valuation" case of §3.2 is **impossible** at `ℓ=2`, and a mere
mod-4th-power relation does not bias `a_p mod 4` (control
`k=324=4·3⁴`, `[k]=[4]` in `ℚˣ/(ℚˣ)⁴`: counting `a mod 4`
proportions `0.512/0.488`, `B^{M=3}` also balanced — Kummer
independence at odd levels, no bias at `2`). Only global relations
(`k=4^m`, §3.3) force mod-4 classes. Generic `M=4` data (§6):
massfrac `0.06–0.11`, `|B^{M=4}|≤0.19` absolute at `5·10⁴`,
ratios `≤0.026` falling. `M=4` is empirically the mildest modulus,
but `M=3` is the cleaner canonical instance (single character
condition, §5.2).

## 4. Verdict and downstream consequences

**Verdict (split, replacing the single-label request).**

```
BMRespHypFour k M (fixed M≥3):
  [PLAUSIBLY TRUE (conditional)]  if (k,M) is Kummer-independent at
      every h|M (generic; tested k=36,18,6,10), conditional on
      Main→∞ + character equidistribution (6) + fluctuation (9).
  [HEURISTIC-FALSE]               if some conductor h|M carries a
      Kummer relation [k]=λ[4] (λ≠0, odd part) with positive mass
      (tested k=108,432,54 at M∋3; k=972,3888 at M∋5), in
      particular the global subcase k=±2ⁿ with s₀(h) a unit.
  [OPEN]                          unconditionally, in all cases.
```

- "FALSE for `M` with prime factors" (prompt option): **not** the
  right dichotomy. Generic `(k,M=3)` has prime factor `3`, mass
  fraction `≈0.4`, and cancelling bias. Falsity needs the `(k,M)`
  relation; `M`'s prime factors merely index where to look (6).
- Strictness over HT-AD is real in both regimes: logically
  (§1.3), and arithmetically-heuristically in dependent cases
  (HT-AD bias `≡0` while `B_1≍0.2·Main` for `k=4,M=3`): a concrete
  (model-conditional) separator showing `HT-AD ⇏ BMResp` cannot be
  proved from HT-AD alone even with arithmetic input of this shape.
- The Lean implications `BMRespHyp ⟹ HT-AD` and the complete chains
  (`Phase28BMResp.lean:62-105`) are unaffected: a false premise
  makes a conditional theorem vacuous for those `(k,M)`, not false.
  What must change is any prose calling BMResp "plausibly true"
  without the genericity qualification (§5.3).
- BMResp remains strictly between BMHyp (heuristic-false for all
  `k` with private mass) and HT-AD; for dependent `k` it joins
  BMHyp on the false side **at specific `M`** while HT-AD stays
  plausibly true — the ladder `BMHyp ⊃ BMResp(M) ⊃ HT-AD` is
  `k`-dependent at the middle rung.

## 5. Exact Lean recommendation

### 5.1 Definition: keep adopted shape verbatim

```lean
def BMRespHypFour (k : ℤ) (M : ℕ) : Prop :=
  ∀ f : ZMod M → ℂ, (∀ r, ‖f r‖ ≤ 1) →
    Asymptotics.IsLittleO Filter.atTop (bmSumFour (fun q => f (q : ZMod M)) k)
      (fun X => ((mainFour k X : ℝ) : ℂ))
```

(`Phase28BMResp.lean:38-41`, already in tree.) Rationale for every
choice:

- `M : ℕ` **general, no `[NeZero M]`, no `1≤M` in the def**: the
  `f≡1` specialization (the only derivation used downstream) is then
  unconditional in `M`, and `M=0,1` instances remain statable for
  comparison/degeneracy warnings. Putting `0<M` in the def would
  force instance plumbing into every chain theorem for zero gain.
- `∀f` + pointwise `(∀r,‖f r‖≤1)` outside `IsLittleO`: correct
  quantifier order (§1.2); avoid `∃C` bounds and avoid uniform-rate
  forms (for `M≥1` they coincide anyway, §1.3 — but stating the
  pointwise form matches `BMHypFour` precedent).
- Reuse `bmSumFour (fun q => f (q:ZMod M))`: no new double-sum def
  (contra Phase 27 S3 §4.3's separate `BMRespDoubleSumFour` — that
  recommendation predates the adopted file's reuse; indicator-form
  equivalence §1.2). One double sum, one specialization identity.

### 5.2 Proposed follow-up lemma (not in repo; statement only)

```lean
theorem BMRespHypFour_iff_forall_residue {k : ℤ} {M : ℕ} [NeZero M] :
    BMRespHypFour k M ↔
      ∀ r : ZMod M, Asymptotics.IsLittleO Filter.atTop
        (bmSumFour (fun q => if (q : ZMod M) = r then (1 : ℂ) else 0) k)
        (fun X => ((mainFour k X : ℝ) : ℂ))
```

Proof route: ⇒ indicator `f`; ⇐ grouping (1) by
`Finset.sum_fiberwise`-style partition of `bigPrimeDivsFour` by
`q↦(q:ZMod M)` + finite sum of little-o's. `[NeZero M]` lives here
(where `Fintype (ZMod M)`/finite partition is used), not in the def.
Instantiation guidance: use a **literal** `M=3` (needs a local
`haveI : NeZero (3:ℕ) := ⟨by norm_num⟩` if instance search does not
find it) when a nontrivial plausible instance is wanted in prose;
`M=3` reduces (6) to the single condition
`Σ_{3|d_p} m_p·χ₃(a_p)=o(Main)`, `χ₃` the mod-3 quadratic character.

### 5.3 Docstring amendments recommended to the lead (prose only)

Current `Phase28BMResp.lean:23-27` says "strictly stronger than
HT-AD for `M>1` … plausibility conditional on Main→∞ plus vanishing
of the gcd bias". Amend to (§1.4, §4):

- "strictly stronger for `M≥3`" (`M=1,2` collapse to HT-AD;
  `M=0` is arbitrary-`β` BMHyp, heuristic-false);
- add: "plausibility is `(k,M)`-dependent: heuristically **false**
  when `[k]=λ[4]` in `ℚˣ/(ℚˣ)^ℓ` for some odd prime `ℓ|M` with
  `λ≠0` and positive mass (e.g. `k=108,M=3`; globally forced for
  `k=±2ⁿ`, e.g. `k=4,M=3` with `B₁≍0.21·Main`), plausibly true
  otherwise conditional on `Main→∞` + `a_p mod h` equidistribution
  (Phase 28 S1 audit)". No def or theorem change needed.

## 6. Computation (supporting, `[COMPUTED]`)

Script `research/phase28/computational/bmresp_bias.py`, output
`bmresp_bias_output.txt`. Method: sieve to `X=5·10⁴`; for each prime
`p`, exact `ord_p(4)`, `ord_p(k)` by factoring `p−1`; adm iff equal
and `p∤k`; `a_p` by BSGS (asserted `4^{a_p}≡k`, range-checked);
weights `m_p^μ = μ_p/φ(d_p)`, `μ_p=log(p·log4)−log(log p)` (Phase 26
model). `B_r` from (B_r) with `m_p^μ`; mass fractions/proportions
μ-weighted and counting, cumulative and tail `(2·10⁴,5·10⁴]`.
**Not computed:** exact `ω_p` (no factorisation of `4^p−k`), hence
no exact `S_r` — this tests the bias input `(d_p,a_p,m_p)`, i.e.
conditions (6)/(8), under μ-weights. `Main_μ≠Main` (model
denominator); ratios are the content. Checkpoints
`X=10³,5·10³,2·10⁴,5·10⁴`.

Generic `k` (M=3 column; `B₁` = `r=1` bias):

| k | Main_μ(5·10⁴) | massfrac{3\|d} | counting π̂₁ (s=1) | tail wtd π̂₁ | B₁(5·10⁴) | B₁/Main_μ | ΔB₁/ΔMain (2·10⁴→5·10⁴) |
|---|---:|---:|---:|---:|---:|---:|---:|
| 36 | 11.345 | 0.586 | 0.500 (n=848) | 0.509 | −0.269 | −0.024 | +0.005 |
| 18 | 5.546 | 0.403 | 0.536 (n=291) | 0.564 | +0.412 | +0.074 | +0.022 |
| 6 | 5.957 | 0.397 | 0.475 (n=324) | 0.437 | −0.177 | −0.030 | −0.026 |
| 10 | 7.299 | 0.382 | 0.485 (n=344) | 0.419 | −0.598 | −0.082 | −0.030 |

`B₁` absolute values saturate (`10³→5·10⁴`: `0.24→0.27`, `0.38→0.41`,
`0.06→0.18`, `0.57→0.60` while `Main_μ` roughly doubles); cumulative
ratios fall. `M=4`: `|B|≤0.19`, ratios `≤0.026`; `M=5`: ratios
`≤0.033` at `5·10⁴` falling. Reading: legacy-dominated cumulative
weighted proportions (worst `k=10`: cum `0.286` vs tail `0.419`)
converging toward uniform; no `Θ(Main)` drift in tails.

Dependent `k` (M=3 unless stated; counting proportion at forced class):

| k | relation | class | massfrac | counting π̂ | B/Main_μ (5·10⁴) | B/Main_μ (10³→5·10⁴) |
|---|---|---|---:|---:|---:|---:|
| 4 | `4¹` global | 1 mod 3 | 0.426 | 1.000 | +0.213 | 0.198→0.213 |
| 16 | `4²` global | 2 mod 3 | 0.409 | 1.000 | −0.205 | 0.199→0.205 |
| 2 | `2¹` n odd | 2 mod 3 | 0.424 | 1.000 | −0.212 | 0.238→0.212 |
| 32 | `2⁵` | 1 mod 3 | 0.432 | 1.000 | +0.216 | 0.258→0.216 |
| −4 | `−2²` | 1 mod 3 | 0.509 | 1.000 | +0.255 | 0.252→0.255 |
| −2 | `−2¹` | 2 mod 3 | 0.394 | 1.000 | −0.197 | 0.149→0.197 |
| 108 | `4·3³`, λ=1 | 1 mod 3 biased | 0.434 | 0.959 | +0.161 | 0.127→0.161 |
| 432 | `4²·3³`, λ=2 | 2 mod 3 biased | 0.404 | 0.967 | −0.190 | 0.195→0.190 |
| 54 | `2·3³`, λ=2 | 2 mod 3 biased | 0.349 | 0.967 | −0.153 | 0.130→0.153 |
| 8 | `2³`, s₀(3)=0 vacuous; s₀(5)=4 | 4 mod 5 forced | 0.279 (h=5) | 1.000 | +0.209 (M=5, r=4) | 0.271→0.209 |

Ratios are **stable non-zero** (no decay), with
`κ = c^{(h)}(π−1/φ(h))·φ(h)/φ(M)`-form (8) matching numerically
identically at `M=h` prime (`κ₁=c^{(3)}/2` for forced `π=1`).
Controls: `k=324=4·3⁴` balanced at `h=3,4` (§3.4);
`k=162,288` balanced at `h=3` (independent classes).
Caveats: μ-weights (exact-`ω_p` proportions will differ in detail;
the forced-class counting proportions `1.000/0.96+` are weight-free
and already decide the direction); finite `X`; no exact `S_r`
(truncated-pair computation à la Phase 27 §2.5 could be added for
`k=4,M=3` as a direct `S₁/Main` check — not needed for the bias
verdict, which is about (B_r) itself).

## 7. Sources

- Phase 27 S3: `research/phase27/PHASE27_BM_REDTEAM.md` §3.2
  (bias formula + saturating numerics, lines 402–454), §3.3/§4.3
  (recommended periodic package, lines 456–568), §1 (specialization
  algebra), §2 (arbitrary-`β` falsity).
- Phase 27 S2: `research/phase27/PHASE27_BM_DESIGN.md` §2.1 model
  (A1)–(A5), §3.2 atom table (periodic row), §4.2 `BMHypFourPer`
  shape + period-0 pitfall (lines 607–640).
- Adopted Lean: `ProofGen/Erdos479/Phase28BMResp.lean:38-47`
  (defs), `:62-105` (derivations/chains);
  `ProofGen/Erdos479/Phase27BM.lean:36-55` (`bmSumFour/BMHypFour`),
  `:63-177` (per-prime/summed identities);
  `ProofGen/Erdos479/Phase15HDBridge.lean:38-95,108-147`
  (`admLeFour/ordFour/discLogFour/bigPrimeDivsFour/mainFour`,
  `discLogFour_spec/coprime`).
- Phase 27 final/Phase 28 final reports (adoption + build status):
  `research/phase27/PHASE27_FINAL_REPORT.md:34-38`,
  `research/phase28/PHASE28_FINAL_REPORT.md:13-30`.
- Computation: `research/phase28/computational/bmresp_bias.py`
  (+`bmresp_bias_output.txt`); μ_p model from
  `research/phase26/PHASE26_LSQ_DESIGN.md:229-249`.

*End of audit.*
