# Phase 18 (S4) — ABC-Route Feasibility Audit for Eventual $\omega(p)\ge 1$

**Scope.** No project Lean files were edited. This audit checks, against the
local Mathlib checkout (`.lake/packages/mathlib`, toolchain
`leanprover/lean4:v4.36.0`), whether the informal Phase 17 §2.5 argument
(`research/phase17/PHASE17_SMOOTH_VALUES_THEORY.md:286-320`: assuming $abc$,
for fixed $k\ne0$, $P^+(4^p-k)>p$ for all large primes $p$, via
$\operatorname{rad}(4^p-k)\le\prod_{q\le p}q=e^{\theta(p)}$ and
$\theta(p)\sim p<(\log4)p$) can be formalized as

$$(abc\text{ as an explicit Prop})\ \Longrightarrow\ 
\exists P_0,\ \forall p\ge P_0,\ p\in P_k\ \Longrightarrow\ 0<\omegaFour\ k\ p,$$

where `omegaFour`, `admissibleFourPrimes` are the project definitions
(`ProofGen/Erdos479/Phase15HDBridge.lean:57-61`,
`ProofGen/Erdos479/Phase9PrimePairConstruction.lean:40-41`) and
`omegaFour_eq_zero_iff_smooth` is the project lemma
(`ProofGen/Erdos479/Phase15HDBridge.lean:457-474`, needs admissibility and
$(4:\mathbb Z)^p-k\ne0$).

Every substantive claim is labelled `[PROVED-INFORMAL]`, `[CONDITIONAL]`,
`[OPEN]`, or `[MISSING-API]`; three small helper lemmas additionally marked
`[COMPILED-SCRATCH]` were checked with `lake env lean` on a scratch file
*outside* the repo (see §7) — that is **not** a project `lake build`, and no
theorem in the project is claimed proved here.

## 0. Verdict up front

- `[CONDITIONAL]` **Feasible.** Every non-$abc$ ingredient of the Phase 17
  §2.5 proof — Chebyshev/PNT bound $\theta(p)\le\frac65p$ eventually, radical
  API, primorial bound under smoothness — is already in Mathlib with the
  exact names in §1–§2. The only genuinely new formalization work is:
  (a) stating $abc$ (absent from Mathlib, §3), (b) the gcd-divided triple
  construction (§4, steps 3–5), (c) $\mathbb Z\leftrightarrow\mathbb N$
  cast/sign-case plumbing (§4, steps 1–2).
- `[PROVED-INFORMAL]` Estimated size: **250–400 lines** for the main
  conditional theorem assuming the specialized integer-power $abc$
  hypothesis `AbcPow10` (§3.2), plus an optional **25–40 lines** for the
  bridge from the full real-exponent $abc$ statement (§3.1, §3.4).
  Single riskiest gap: §5, R1 (the $\mathbb Z\leftrightarrow\mathbb N$
  sign-case translation) — not the theta bound, which is settled.
- `[OPEN]` $abc$ itself remains open; nothing here proves it or weakens it.
  The final theorem would be conditional on an explicit Prop (§3), exactly
  as the lead requested.

## 1. Task 1 — Chebyshev $\theta$ / primorial / PNT API audit

All paths are relative to `.lake/packages/mathlib/`. Statements below were
read at the cited lines and additionally `#check`-verified (§7).

### 1.1 Definitions and the borderline elementary bound

| Name | Statement (exact) | Location |
|---|---|---|
| `Chebyshev.theta` | `∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log p` (Mathlib `log` = `Real.log`) | `Mathlib/NumberTheory/Chebyshev.lean:76-77` |
| `primorial` | `∏ p ∈ range (n+1) with p.Prime, p` — **root namespace**, not `Nat.primorial` (the file has `open Nat` but no `namespace Nat`) | `Mathlib/NumberTheory/Primorial.lean:37-40` |
| `Chebyshev.theta_eq_log_primorial` | `θ x = log (primorial ⌊x⌋₊)` | `Mathlib/NumberTheory/Chebyshev.lean:183` |
| `primorial_eq_prod_primesLE` | `n# = ∏ p ∈ primesLE n, p` | `Mathlib/NumberTheory/Primorial.lean:44` |
| `primeFactors_primorial` | `(primorial n).primeFactors = primesLE n` | `Mathlib/NumberTheory/Primorial.lean:46` |
| `primorial_pos` | `0 < primorial n` (also `primorial_ne_zero`, line 59) | `Mathlib/NumberTheory/Primorial.lean:56` |
| `primorial_le_four_pow` | `primorial n ≤ 4 ^ n` | `Mathlib/NumberTheory/Primorial.lean:142` |
| `Chebyshev.theta_le_log4_mul_x` | `0 ≤ x → θ x ≤ Real.log 4 * x` | `Mathlib/NumberTheory/Chebyshev.lean:190` |

`[PROVED-INFORMAL]` **The elementary bound is exactly borderline and does
not suffice alone.** `theta_le_log4_mul_x` has constant $\log4$ itself
(its proof at `Chebyshev.lean:191-197` is `primorial_le_four_pow` in log
form), so after multiplying by $(1+\varepsilon)$ from $abc$ there is no
margin left. The Phase 17 §2.5 argument needs $\theta(p)\le c\,p$ eventually
for some *fixed* $c<\log4\approx1.386$; $c=6/5$ is more than enough.

### 1.2 PNT asymptotics — sufficient, and present over $\mathbb N$

| Name | Statement (exact) | Location |
|---|---|---|
| `Chebyshev.tendsto_theta_div_atTop` | `Tendsto (fun x ↦ θ x / x) atTop (𝓝 1)` | `Mathlib/NumberTheory/LSeries/WeakPNT.lean:96` |
| `Chebyshev.isEquivalent_theta_id` | `θ ~[atTop] id` | `Mathlib/NumberTheory/LSeries/WeakPNT.lean:102` |
| `Nat.isEquivalent_primeCounting` | `(fun x ↦ (primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] fun x ↦ x / Real.log x` | `Mathlib/NumberTheory/LSeries/WeakPNT.lean:143-144` |
| `Nat.tendsto_log_primorial_div_atTop` | `Tendsto (fun n ↦ Real.log (primorial n) / n) atTop (𝓝 1)` | `Mathlib/NumberTheory/LSeries/WeakPNT.lean:237-238` |
| `Nat.isEquivalent_log_primorial_id` | `(fun n ↦ Real.log (primorial n)) ~[atTop] (↑·)` | `Mathlib/NumberTheory/LSeries/WeakPNT.lean:243` |

The $\mathbb N$-form (`tendsto_log_primorial_div_atTop`) is the recommended
route: it avoids the floor in `theta_eq_log_primorial` entirely, and
`primorial p` is literally the product $\prod_{q\le p}q$ needed in §4.

### 1.3 Extracting $\theta(p)\le\frac65p$ eventually `[COMPILED-SCRATCH]`

The following compiled verbatim in the scratch check (§7), using
`Filter.Tendsto.eventually_lt_const` (`Mathlib/Topology/Order/OrderClosed.lean:236-244`,
the `@[to_dual]` partner of `eventually_const_lt`; signature confirmed by
`#check` and by usage at `Mathlib/MeasureTheory/Measure/Prokhorov.lean:713`),
`Filter.eventually_atTop` (`Mathlib/Order/Filter/AtTopBot/Basic.lean:80`),
and `div_lt_iff₀`:

```lean
theorem eventually_log_primorial_le : ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
    Real.log (primorial p) ≤ (6 / 5) * (p : ℝ) := by
  have h := Nat.tendsto_log_primorial_div_atTop.eventually_lt_const
    (show (1 : ℝ) < 6 / 5 by norm_num)
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp (h.and (Filter.eventually_gt_atTop 0))
  refine ⟨max P 1, fun p hp => ?_⟩
  obtain ⟨hdiv, hp0⟩ := hP p (le_trans (le_max_left P 1) hp)
  have hp0R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  exact ((div_lt_iff₀ hp0R).mp hdiv).le
```

`[PROVED-INFORMAL]` Any constant $c\in(1,\log4)$ works the same way;
$6/5$ is used below because with $\varepsilon=1/10$ (§3.2) the margin is
$10\log4-\frac{66}{5}\approx0.663>0$ (§4, step 8).

### 1.4 Absences `[MISSING-API]`

- No explicit bound $\theta(x)\le c\,x$ with $c<\log4$, and no `6/5`-type
  constant anywhere in `Mathlib/NumberTheory` (grep `theta_le` finds only
  `theta_le_log4_mul_x` above, `theta_le_psi`
  (`Chebyshev.lean:432`), `theta_le_pi_mul_log` (`Chebyshev.lean:889,892`);
  grep `6 / 5` in `Mathlib/NumberTheory`: no matches). The best elementary
  $\psi$-bound, `Chebyshev.psi_le_const_mul_self : ψ x ≤ (log 4 + 4) * x`
  (`Chebyshev.lean:484-485`), is far worse. **Workaround:** the PNT route
  of §1.2, which is present — so this absence is not a blocker.
- No primorial bound stronger than `primorial_le_four_pow` (`≤4^n`);
  `primorial_add_le` (`Primorial.lean:90`) is a relative splitting bound
  used to prove it. Same workaround.
- No $abc$ statement of any form (grep `abc conjecture|ABCConjecture`:
  only unrelated hits, e.g. variable names in
  `Mathlib/NumberTheory/FLT/Polynomial.lean:104`). $abc$ must be defined
  (§3). `[MISSING-API]`

**Import cost note.** `Nat.tendsto_log_primorial_div_atTop` lives in
`Mathlib.NumberTheory.LSeries.WeakPNT`, which publicly imports
`Mathlib.NumberTheory.LSeries.PrimesInAP` and
`...WienerIkehara` (`WeakPNT.lean:9-11`) — a heavy transitive closure. The
corresponding `.olean` files are already built in the local Mathlib cache
and the scratch check (§7) importing `WeakPNT` completed without timeout,
so this is a build wall-time risk to budget for in `lake build`, not a
missing-API blocker. `[PROVED-INFORMAL]`

## 2. Task 2 — `Nat.radical` API audit

### 2.1 The name trap (read this first)

There is **no** `Nat.radical` definition. The radical is
`UniqueFactorizationMonoid.radical`, defined as
`(primeFactors a).prod id` in a unique factorization (normalization) monoid
(`Mathlib/RingTheory/Radical/Basic.lean:141-144`, namespace
`UniqueFactorizationMonoid` at line 44). The $\mathbb N$/$\mathbb Z$
lemmas are named `Nat.radical_*` / `Int.radical_*` in
`Mathlib/RingTheory/Radical/NatInt.lean` (namespace `Nat` at line 46,
`open UniqueFactorizationMonoid` at line 35), but their statements are
about `UniqueFactorizationMonoid.radical n`. In code, write the fully
qualified `UniqueFactorizationMonoid.radical (a * b * c)` in the $abc$
definition (§3) to avoid clashes with `Ideal.radical` etc.

### 2.2 Lemmas the proof needs (all present)

| Name | Statement | Location |
|---|---|---|
| `Nat.radical_eq_prod_primeFactors` | `radical n = ∏ p ∈ n.primeFactors, p` | `Mathlib/RingTheory/Radical/NatInt.lean:50` |
| `Nat.radical_pos` | `0 < radical n` (for all $n$; `radical 0 = 1`) | `NatInt.lean:53`; `Radical/Basic.lean:146` |
| `Nat.radical_le_self_iff` | `radical n ≤ n ↔ n ≠ 0` | `NatInt.lean:69` |
| `Nat.radical_dvd_iff` | `k ≠ 0 → (radical n ∣ k ↔ n.primeFactors ⊆ k.primeFactors)` | `NatInt.lean:78-80` |
| `Nat.mem_primeFactors` | `p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0` | `Mathlib/Data/Nat/PrimeFin.lean:42` |
| `Nat.primeFactors_prime_pow` | `k ≠ 0 → Nat.Prime p → (p^k).primeFactors = {p}` — argument is `Nat.Prime`, **not** `_root_.Prime` (confirmed by `#check`, §7) | `PrimeFin.lean:132-134`; also `Nat.primeFactors_pow` line 127 |
| `UniqueFactorizationMonoid.radical_mul` | `IsRelPrime a b → radical (a*b) = radical a * radical b` | `Radical/Basic.lean:317-320` |
| `UniqueFactorizationMonoid.radical_mul_dvd` | `radical (a*b) ∣ radical a * radical b` (unconditional) | `Radical/Basic.lean:333` |
| `UniqueFactorizationMonoid.radical_dvd_radical` | `a ∣ b → b ≠ 0 → radical a ∣ radical b` | `Radical/Basic.lean:278` |
| `UniqueFactorizationMonoid.radical_prod_dvd` | `radical (∏ i ∈ s, f i) ∣ ∏ i ∈ s, radical (f i)` | `Radical/Basic.lean:343` |
| `Nat.radical_le_self_iff` usage pattern | `radical K ≤ K` for `K ≠ 0` | above |

Key design point: **`radical_mul_dvd` (unconditional divisibility) is
sufficient** for §4 step 6; the coprimality hypothesis is only needed to
*apply* $abc$, not to bound the radical. So no `IsRelPrime`
$\leftrightarrow$ `Nat.Coprime` conversion (`coprime_iff_isRelPrime`, used
e.g. at `Mathlib/Data/Nat/Squarefree.lean:375`) is needed on the radical
side at all. `[PROVED-INFORMAL]`

### 2.3 Two radical helpers `[COMPILED-SCRATCH]`

Both compiled verbatim in the scratch check (§7). Note `Nat.le_of_dvd`
needs its `Nat.` prefix unless `open Nat` (the unqualified `le_of_dvd`
failed in scratch — a real namespace trap, cf. `Primorial.lean:35`
`open Nat`):

```lean
theorem radical_four_pow {p : ℕ} (hp : p ≠ 0) :
    UniqueFactorizationMonoid.radical ((4 : ℕ) ^ p) = 2 := by
  have h4 : (4 : ℕ) ^ p = 2 ^ (2 * p) := by
    rw [pow_mul]; norm_num
  rw [Nat.radical_eq_prod_primeFactors, h4,
    Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
  simp

theorem radical_le_primorial_of_subset {n p : ℕ}
    (h : n.primeFactors ⊆ Nat.primesLE p) :
    UniqueFactorizationMonoid.radical n ≤ primorial p := by
  apply Nat.le_of_dvd (primorial_pos p)
  rw [Nat.radical_dvd_iff (primorial_ne_zero p), primeFactors_primorial]
  exact h
```

`[PROVED-INFORMAL]` Under $p$-smoothness, `rad(4^p-k) ≤ primorial p` is
therefore a 3-lemma application (`Nat.mem_primeFactors` to get the subset
from §4 step 2, then the above), not a missing API. The alternative route
via `Squarefree.dvd_primorial` (`Primorial.lean:103-106`, whose proof uses
`Finset.prod_dvd_prod_of_subset` at lines 104–105) is strictly more work.

## 3. Task 3a — The $abc$ hypothesis as a Lean `Prop`

Recommendation: state the faithful full conjecture **and** the specialized
integer-power consequence actually used in §4. The main theorem should take
the specialized form as its hypothesis; the bridge is isolated (§3.4).

### 3.1 Full form (for fidelity; $\mathbb N$, one coprimality condition)

```lean
/-- The abc conjecture, ℕ form. `^` with real exponent is `Real.rpow`. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)
```

Design choices, each minimizing friction: triples in $\mathbb N$ (the
application in §4 is $\mathbb N$ after the sign-case split, whereas the
project's $4^p-k$ lives in $\mathbb Z$ — stating $abc$ over $\mathbb Z$
would force `Int.radical` (`NatInt.lean:133`, codomain $\mathbb Z$) into
every inequality); only `Nat.Coprime a b` is assumed (for $a+b=c$ this is
equivalent to pairwise coprime, and it is exactly what
`Nat.coprime_div_gcd_div_gcd` supplies in §4 step 4, signature
`0 < m.gcd n → (m / m.gcd n).Coprime (n / m.gcd n)`, verified in §7);
positivity of $a,b$ only ($c=a+b$ is then positive). `[PROVED-INFORMAL]`
(as a design; the `def` itself was not compiled — it is a plain `Prop`
with no proof obligations).

### 3.2 Specialized form actually used: `AbcPow10` ($\varepsilon=1/10$, integer powers)

```lean
/-- The ε = 1/10 instance of abc in integer-power form. -/
def AbcPow10 : Prop :=
  ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ 10 ≤ C₀ * (UniqueFactorizationMonoid.radical (a * b * c)) ^ 11
```

Why this form: (i) no `Real.rpow` anywhere in the main proof — the final
contradiction (§4 step 8) takes `Real.log` of an integer inequality via
`Real.log_pow` (`Mathlib/Analysis/SpecialFunctions/Log/Basic.lean:287`:
`log (x^n) = ↑n * log x`), `Real.log_mul` (line 132), `Real.log_le_log`
(line 150), all `#check`-verified; (ii) $\varepsilon=1/10$ pairs with the
$6/5$ theta constant to leave margin $10\log4-66/5\approx0.663$
(§4 step 8); (iii) `0 < C₀` is included so `Real.log_mul` side conditions
are one `Nat.cast_ne_zero` away. `[CONDITIONAL]` on `AbcPow10` for
everything downstream; `[CONDITIONAL]` on `AbcConjecture` modulo §3.4.

### 3.3 What is *not* assumed

No coprimality beyond `a,b`; no $\mathbb Z$ triples; no `∀ ε` in the
working hypothesis. Note `AbcPow10` is **weaker** than `AbcConjecture`
(it is one instance), so a theorem conditional on `AbcPow10` is the
stronger formalization result — it says strictly less is needed.
`[PROVED-INFORMAL]`

### 3.4 Bridge `AbcConjecture → AbcPow10` (sketch, not compiled)

Apply `AbcConjecture` at $\varepsilon=1/10$, get $C:\mathbb R$; replace by
$C_1=\max(C,1)$; obtain $C_0:\mathbb N$ with $(C_0:\mathbb R)>C_1^{10}$ via
`exists_nat_gt` (`Mathlib/Algebra/Order/Archimedean/Defs.lean:76`). For a
coprime triple, raise $(\mathrm{RHS})$ to the 10th power and rewrite
$(R^{11/10})^{10}=R^{11}$ for $R\ge0$ via `Real.rpow_natCast`
(`Mathlib/Analysis/SpecialFunctions/Pow/Real.lean:61`) and
`Real.rpow_mul` (`Pow/Real.lean:414`: `x^(y*z) = (x^y)^z`); finish by
`exact_mod_cast`. Estimated 25–40 lines; the `rpow` manipulations are the
only fiddly part, and they are quarantined in this one lemma.
`[CONDITIONAL]` (on `AbcConjecture`, modulo this bridge lemma being
written). `[MISSING-API]` for nothing — all three `rpow` lemmas exist;
the risk is only elaboration friction, hence the recommendation to assume
`AbcPow10` directly in the main theorem.

## 4. Task 3b — Proof sketch: `AbcPow10 → ∃ P₀, ∀ admissible p ≥ P₀, 0 < omegaFour k p`

Target statement (proposed, in project namespace `ProofGen.Erdos479`):

```lean
theorem omegaFour_pos_eventually_of_abcPow10 {k : ℤ} (hk : k ≠ 0)
    (habc : AbcPow10) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p ∈ admissibleFourPrimes k →
      0 < omegaFour k p
```

Fix $k\ne0$, put $K:=k.natAbs>0$, $F:=4^p$, $N:=(4:\mathbb Z)^p-k$,
$N_{nat}:=N.natAbs$. Let $P_\theta$ be from §1.3, $C_0$ from `AbcPow10`,
$A:=\log C_0+11\log2+21\log K$ (as reals), $\delta:=10\log4-66/5$, and
$P_1$ a natural with $(P_1:\mathbb R)>A/\delta$ (`exists_nat_gt`).
Set $P_0:=\max(P_1,P_\theta,K+1,1)$. Fix admissible $p\ge P_0$; suppose
for contradiction `omegaFour k p = 0`. Steps:

1. **Thresholds and $N\ne0$** `[PROVED-INFORMAL]`. $p\ge K+1$ gives
   $F\ge2^p>p>K$ via `Nat.lt_two_pow_self` (`n < 2^n`, `#check`-verified in
   §7) and `Nat.pow_le_pow_left`. Hence $N\ne0$ in $\mathbb Z$: if
   $k\le0$ then $N=F-k>0$; if $k>0$ then $N\ge F-K>0$ (casts via
   `Int.natCast_natAbs`, used at `Mathlib/Data/Int/Lemmas.lean:70`).
   This discharges the load-bearing `hN` hypothesis of
   `omegaFour_eq_zero_iff_smooth` (`Phase15HDBridge.lean:457-459`) —
   without it the smoothness equivalence is *false* ($p=3,k=64$,
   Phase 17 red-team T2). Also $p\ge1$, so §2.3's `radical_four_pow`
   applies.

2. **Smoothness $\Rightarrow$ radical bound** `[PROVED-INFORMAL]`.
   `omegaFour_eq_zero_iff_smooth hp hN` turns `omegaFour k p = 0` into:
   every prime $q$ with $(q:\mathbb Z)\mid N$ satisfies $q\le p$.
   Convert to $\mathbb N$: $q\mid N_{nat}\iff(q:\mathbb Z)\mid N$ via
   `Int.natAbs_dvd_natAbs` (used at
   `Mathlib/NumberTheory/NumberField/Discriminant/Different.lean:182`)
   with `Int.natAbs_natCast`. With `Nat.mem_primeFactors`
   (`PrimeFin.lean:42`) and `Nat.mem_primesLE`
   (`Mathlib/NumberTheory/PrimeCounting.lean:162`:
   `p ∈ primesLE n ↔ p ≤ n ∧ p.Prime`), get
   $N_{nat}.primeFactors\subseteq primesLE\ p$, hence
   $\operatorname{rad}(N_{nat})\le primorial\ p$ by §2.3, and
   $\log(primorial\ p)\le\frac65p$ by §1.3 ($p\ge P_\theta$).

3. **The $\mathbb N$ triple (sign split)** `[PROVED-INFORMAL]`.
   Case $k>0$: $(X,Y,Z):=(F-K,\ K,\ F)$, so $X+Y=Z$ by
   `Nat.sub_add_cancel` ($K\le F$), $X>0$, $4^p\le Z$ (equality), and
   $N_{nat}=X$: $(4:\mathbb Z)^p-k=\uparrow(F-K)$ by `Nat.cast_sub`
   (core lemma, cf. doc at `Mathlib/Data/Nat/Cast/Order/Ring.lean:73`)
   using $\uparrow K=k$ (`Int.natCast_natAbs`, $k>0$), then
   `Int.natAbs_natCast` (used at
   `Mathlib/RingTheory/Polynomial/Cyclotomic/Eval.lean:159`).
   Case $k<0$: $(X,Y,Z):=(F,\ K,\ F+K)$, $N_{nat}=Z$, $4^p\le Z$ by
   `Nat.le_add_right`. In both cases: $X>0$, $Y=K>0$, $X+Y=Z$,
   $F\le Z$, $Z\ne0$, and
   $\operatorname{rad}X\cdot\operatorname{rad}Y\cdot\operatorname{rad}Z
   \le 2\cdot K\cdot primorial\ p$ in $\mathbb N$ — from
   `radical_four_pow` (§2.3) for the $F$-term, `Nat.radical_le_self_iff`
   for $\operatorname{rad}K\le K$, step 2 for the $N_{nat}$-term, and
   `mul_le_mul`/`gcongr` with one `ring` rearrangement in the $k>0$ case.
   *This step replaces the Phase 17 §2.5 $g=2^{v_2(k)}$ division: no
   $2$-adic valuation is ever computed.*

4. **Divide by $g:=\gcd(X,Y)$** `[PROVED-INFORMAL]`. $g>0$ by
   `Nat.gcd_pos_of_pos_left` (usage `Mathlib/Data/Nat/GCD/Basic.lean:298`).
   $X':=X/g$, $Y':=Y/g$, $Z':=Z/g$ satisfy: $X'>0,Y'>0$ by
   `Nat.div_pos` with `Nat.gcd_le_left` (usages
   `Mathlib/Data/Nat/Squarefree.lean:388`,
   `Mathlib/NumberTheory/MaricaSchoenheim.lean:59`);
   $\operatorname{Coprime}X'Y'$ by `Nat.coprime_div_gcd_div_gcd`
   (`#check`-verified signature §7; usage `Squarefree.lean:341`);
   $X'+Y'=Z'$ by `Nat.add_div_of_dvd_right`
   (`Mathlib/Data/Nat/ModEq.lean:544`, `#check`-verified) with
   `Nat.gcd_dvd_right` and step 3's $X+Y=Z$.

5. **Lower bound on $Z'$** `[PROVED-INFORMAL]`. $g\mid Z$ (since
   $Z=X+Y$), so $Z'\cdot g=Z$ by `Nat.mul_div_cancel'`; $g\le Y=K$ by
   `Nat.gcd_le_right` (usage
   `Mathlib/NumberTheory/DirichletCharacter/Basic.lean:341`). Casting to
   $\mathbb R$: $4^p\le Z\le Z'\cdot K$, i.e.
   $(4:\mathbb R)^p/K\le Z'$, hence
   $\log Z'\ge p\log4-\log K$ by `Real.log_le_log`, `Real.log_div`
   (`Log/Basic.lean:137`), `Real.log_pow` (line 287).

6. **Radical of the divided triple** `[PROVED-INFORMAL]`.
   $\operatorname{rad}(X'Y'Z')\mid
   \operatorname{rad}X'\operatorname{rad}Y'\operatorname{rad}Z'$ by
   `UniqueFactorizationMonoid.radical_mul_dvd` twice
   (`Radical/Basic.lean:333`); each $\operatorname{rad}X'\mid
   \operatorname{rad}X$ by `radical_dvd_radical` (`Basic.lean:278`,
   $X'\mid X$ since $g\mid X$ — one `⟨g, Nat.mul_div_cancel' …⟩` witness);
   so $\operatorname{rad}(X'Y'Z')\le
   \operatorname{rad}X\operatorname{rad}Y\operatorname{rad}Z\le
   2K\cdot primorial\ p$ by step 3 (`Nat.le_of_dvd` with
   `Nat.radical_pos`, `NatInt.lean:53`).

7. **Apply `AbcPow10`** `[CONDITIONAL]` (on `AbcPow10`). Steps 4+6 give,
   in $\mathbb N$ then cast to $\mathbb R$:
   $(Z')^{10}\le C_0\cdot\operatorname{rad}(X'Y'Z')^{11}
   \le C_0\cdot(2K\cdot primorial\ p)^{11}$ (monotonicity by `gcongr`).

8. **Logarithmic contradiction** `[PROVED-INFORMAL]`. Taking logs
   (`Real.log_le_log`, `Real.log_pow`, `Real.log_mul`; positivity from
   $C_0>0$, $K\ge1$, $Z'>0$, `primorial_pos`) and inserting step 5 and
   $\log(primorial\ p)\le\frac65p$:
   $10(p\log4-\log K)\le\log C_0+11(\log2+\log K)+\frac{66}5p$, i.e.
   $p\,\delta\le A$ with $\delta=10\log4-\frac{66}5$.
   $\delta>0$: `Real.log_four_eq : log 4 = 2 * log 2`
   (`Mathlib/Analysis/Complex/ExponentialBounds.lean:110`) and
   `Real.log_two_gt_d9 : 0.6931471803 < log 2` (line 86) give
   $\delta>10\cdot1.3862943606-13.2>0.66$ by `linarith`
   (pattern as at `Mathlib/Combinatorics/Additive/AP/Three/Behrend.lean:302`).
   But $p\ge P_1$ and $(P_1:\mathbb R)>A/\delta$ give $p\,\delta>A$ —
   contradiction. Hence `omegaFour k p ≠ 0`, i.e. `0 < omegaFour k p`
   by `Nat.pos_of_ne_zero`. $\square$

`[PROVED-INFORMAL]` (the implication, modulo formalizing steps 1–8) /
`[CONDITIONAL]` (on `AbcPow10`). Note admissibility is used only through
`omegaFour_eq_zero_iff_smooth`; the argument proves the statement for
*every* admissible $p\ge P_0$ (vacuously if $P_k$ were finite, e.g.
$k=\pm1$ — $P_0$ exists regardless; $hk:k\ne0$ is essential, since for
$k=0$ every $4^p$ is $2$-smooth and $\omega(p)=0$ always).

## 5. Effort estimate and riskiest gaps

Estimated new Lean code (main theorem assuming `AbcPow10`, helper lemmas
separated in project style):

| Component | Est. lines | Status |
|---|---:|---|
| `AbcPow10` def + $P_0$ assembly | ~15 | design in §3.2 |
| `eventually_log_primorial_le` (§1.3) | ~15 | `[COMPILED-SCRATCH]` done |
| Radical helpers (§2.3: `radical_four_pow`, `≤ primorial`, `≤ self`) | ~30 | 2 of 3 `[COMPILED-SCRATCH]` |
| Smoothness $\Rightarrow$ `primeFactors ⊆ primesLE` (step 2) | ~25 | API verified |
| Sign cases: $N_{nat}$ identities, $N\ne0$, triple bounds (steps 1,3) | 50–80 | **R1 below** |
| Divided triple + $Z'$ lower bound (steps 4–5) | 60–80 | API verified, cast work |
| Radical product bound (step 6) | 35–55 | API verified |
| Log chain + Archimedean threshold (step 8) | 45–65 | constants verified |
| **Total (main theorem)** | **250–400** | |
| Optional bridge `AbcConjecture → AbcPow10` (§3.4) | +25–40 | avoidable by hypothesis choice |

Riskiest gaps, ranked:

- **R1 — $\mathbb Z\leftrightarrow\mathbb N$ sign-case translation
  (steps 1–3).** No single Mathlib lemma packages
  $((4:\mathbb Z)^p-k).natAbs$ in the two sign cases together with
  $N\ne0$ and the smoothness-subset conversion; it is ~50–80 lines of
  cast-lemma name hunting (`Int.natCast_natAbs`, `Int.natAbs_natCast`,
  `Int.natAbs_dvd_natAbs`, `Nat.cast_sub`, `push_cast`/`omega`
  interplay). Mitigation: prove one helper
  `natAbs_four_pow_sub : ((4:ℤ)^p - k).natAbs = if 0 ≤ k then 4^p - k.natAbs else 4^p + k.natAbs`
  (under $k.natAbs\le4^p$ in the first branch) and one helper for
  step 2's subset, once each. **This is the single riskiest gap.**
- **R2 — `rpow` bridge (only if starting from full `AbcConjecture`).**
  `Real.rpow_mul`/`rpow_natCast` exist (`Pow/Real.lean:414,61`), but
  exponent arithmetic $(11/10)\cdot10$ with casts is fiddly.
  Mitigation: assume `AbcPow10` (§3.2) — recommended.
- **R3 — `WeakPNT` import weight (§1.4).** Oleans prebuilt and scratch
  import succeeded; residual risk is `lake build` wall time only.
  Mitigation: isolate the import in the one new module; measure once.
- **R4 — core-lemma argument order** (`Nat.gcd_le_left/right`,
  `Nat.div_pos`, `Nat.gcd_pos_of_pos_left`): names verified by Mathlib
  usages (cited in §4), argument order is core-dependent — expect
  minutes of `exact?`-style fixes, not a structural risk.

Non-risks (explicitly checked off): the $\theta(p)\le\frac65p$ bound
(§1.3, compiled), radical-under-smoothness (§2.3, compiled),
$\operatorname{rad}(4^p)=2$ (§2.3, compiled), coprimality after gcd
division (§4 step 4, `#check`-verified signature), constant
$\delta>0$ (§4 step 8, `log_two_gt_d9`/`log_four_eq` located).

## 6. Recommendation to the lead

`[CONDITIONAL]` Proceed, with the theorem stated over `AbcPow10` (§3.2)
in a new module (e.g. `ProofGen/Erdos479/Phase18AbcRoute.lean`) importing
`Mathlib.NumberTheory.LSeries.WeakPNT`,
`Mathlib.RingTheory.Radical.NatInt`,
`Mathlib.Analysis.Complex.ExponentialBounds`, and
`ProofGen.Erdos479.Phase15HDBridge`, with helper lemmas in the order:
`eventually_log_primorial_le` → radical helpers (§2.3) → sign-case
`natAbs` helper (R1) → smoothness-subset helper → divided-triple helper →
main theorem (§4). Keep `AbcConjecture` (§3.1) as a documented `def`
for fidelity; prove the §3.4 bridge only if a downstream consumer needs
the full-strength hypothesis. Do **not** spend effort on an elementary
$c<\log4$ theta bound: `[MISSING-API]` in Mathlib, and §1.2 supersedes it.

## 7. Verification log (this audit)

- Greps run on `.lake/packages/mathlib/Mathlib`: `primorial` (59 hits),
  `Chebyshev.*theta|theta_le|theta_ge|psi_le_const|pi_le_log4`
  (`NumberTheory/Chebyshev.lean`), `~[atTop]` + `primeCounting`
  (`Mathlib/NumberTheory/LSeries/WeakPNT.lean:144`),
  `def radical|Nat.radical`, `radical.*mul|radical_dvd|radical_le`,
  `prod_primeFactors_dvd|mem_primeFactors`, `abc conjecture` (absence,
  §1.4), `log_two_gt_d9|log_four_eq`, `coprime_div_gcd_div_gcd`,
  `add_div_of_dvd`, `natAbs_dvd_natAbs`, `gcd_le_left/right`,
  `exists_nat_gt`, `eventually_atTop`, `rpow_mul|rpow_natCast`.
- Files read in full or at cited ranges: `NumberTheory/Chebyshev.lean`
  (1–260, 425–554), `NumberTheory/Primorial.lean` (whole),
  `NumberTheory/LSeries/WeakPNT.lean` (whole),
  `RingTheory/Radical/Basic.lean` (whole),
  `RingTheory/Radical/NatInt.lean` (whole),
  `Data/Nat/PrimeFin.lean` (35–136), `Data/Nat/Squarefree.lean` (340–399),
  `Analysis/Complex/ExponentialBounds.lean` (30–119),
  `Topology/Order/OrderClosed.lean` (220–279),
  project `Phase15HDBridge.lean` (1–130, 440–511) and
  `Phase9PrimePairConstruction.lean` (35–64).
- Scratch compile (outside the repo, per the no-Lean-edits constraint):
  `lake env lean` on a temp file importing `WeakPNT`, `Radical.NatInt`,
  `ExponentialBounds`, containing `#check`s for every name in §1–§2 plus
  the three lemmas of §1.3/§2.3. First run: exit 1 with exactly three
  errors (missing `norm_num` after `pow_mul`; `Nat.Prime` vs
  `_root_.Prime` argument in `Nat.primeFactors_prime_pow`;
  unqualified `le_of_dvd`). Second run after fixes: **no errors**, only
  `#check` output. This validates names/signatures and the three helper
  proofs; it is not a project build and proves no project theorem.
- No web search was used (HTTP 402 per tasking); no bibliographic
  citations beyond local file:line references are made.
