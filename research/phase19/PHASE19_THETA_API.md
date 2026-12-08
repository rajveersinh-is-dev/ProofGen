# Phase 19 (S4) — Mathlib primorial / Chebyshev θ API audit

**Scope.** Exactly what Mathlib (checkout in `.lake/packages/mathlib/`, Lean
4.36.0 per `lean-toolchain`, `lake --version` = 4.36.0-src) provides for the
primorial/θ bound usable in the implication “$abc \Rightarrow
P^{+}(4^{p}-k)>p$ eventually”, and a compile-checked extraction of the
eventual bound $\operatorname{primorial}(p)\le e^{(6/5)p}$. No repo Lean
files were edited; all checks were scratch runs via `lake env lean --stdin`.

## 0. Verdict (TL;DR)

- **The eventual bound is extractable, in one step, from PNT.** Mathlib has
  the ℕ-form primorial asymptotics `Nat.tendsto_log_primorial_div_atTop`:
  $\log(\operatorname{primorial} n)/n\to1$. From it, for **any** $c>1$,
  $\log(\operatorname{primorial} p)\le c\,p$ eventually, hence
  $(\operatorname{primorial} p:\mathbb R)\le e^{c p}$ eventually. Compiled
  below (§4), exit 0, standard axioms only. Specialise $c=6/5$.
- **No named Mathlib lemma gives $\theta(x)\le c x$ with $c<\log4$, nor any
  $6/5$-type constant.** The best *explicit, unconditional* bound is
  Chebyshev's $\theta(x)\le(\log4)x$, equivalently
  $\operatorname{primorial} n\le 4^{n}$ — and $\log4\approx1.386$ is exactly
  borderline for the $abc$ application (no margin after the $(1+\varepsilon)$
  factor). The PNT route is therefore *required*, not optional, if a margin
  $c<\log4$ is needed. §2.
- **$\operatorname{primorial} p=\prod_{q\le p}q$ and its prime-factor API are
  fully present** (root-namespace `primorial`, `primorial_eq_prod_primesLE`,
  `primeFactors_primorial`, `Nat.primesLE`). **The radical API is present**
  but under the trap name `UniqueFactorizationMonoid.radical` (there is no
  `Nat.radical` *definition*; `Nat.radical_*` lemmas are about it). Two glue
  lemmas are missing as names and are proved in §5 (compiled):
  `radical_primorial : rad (primorial n) = primorial n` and
  `radical_le_primorial_of_subset`.
- **There is no `Nat.theta`.** θ is `Chebyshev.theta : ℝ → ℝ` (real argument,
  floor inside; scoped notation `θ`). The ℕ-flavoured object is
  `primorial`; the bridge is `Chebyshev.theta_eq_log_primorial`. §1.

## 1. Definitions (exact statements)

Paths below are relative to `.lake/packages/mathlib/`.

| Name | Exact statement | Location |
|---|---|---|
| `primorial` (**root** namespace, not `Nat.primorial`; the file has `open Nat`, no `namespace Nat`) | `def primorial (n : ℕ) : ℕ := ∏ p ∈ range (n + 1) with p.Prime, p` | `Mathlib/NumberTheory/Primorial.lean:37-40` |
| `Chebyshev.theta` (there is **no** `Nat.theta`; `θ` alone would also match unrelated `OrderType.theta`, `Mathlib/Order/Types/Arithmetic.lean:150`) | `noncomputable def theta (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, log p` (`log` = `Real.log`; scoped notation `θ` at lines 79–80) | `Mathlib/NumberTheory/Chebyshev.lean:76-80` |
| `Nat.primesLE` | `def primesLE (n : ℕ) : Finset ℕ := primesBelow (n + 1)`, i.e. `{p ∈ range (n+1) \| p.Prime}` | `Mathlib/NumberTheory/PrimeCounting.lean:131-136` |
| `Nat.primeCounting` (π) | `def primeCounting (n : ℕ) : ℕ := primeCounting' (n + 1)` where `primeCounting' = Nat.count Prime` | `Mathlib/NumberTheory/PrimeCounting.lean:50-58` |
| `Chebyshev.theta_eq_log_primorial` | `theorem theta_eq_log_primorial (x : ℝ) : θ x = log (primorial ⌊x⌋₊)` | `Mathlib/NumberTheory/Chebyshev.lean:182-183` |
| `primorial_eq_prod_primesLE` | `lemma primorial_eq_prod_primesLE (n : ℕ) : n # = ∏ p ∈ primesLE n, p := rfl` | `Mathlib/NumberTheory/Primorial.lean:44` |
| `primeFactors_primorial` | `lemma primeFactors_primorial (n : ℕ) : primeFactors (n#) = primesLE n` (`Nat.primeFactors` of primorial = primes ≤ n) | `Mathlib/NumberTheory/Primorial.lean:46` |
| `Nat.mem_primesLE` | `p ∈ primesLE n ↔ p ≤ n ∧ p.Prime` | `Mathlib/NumberTheory/PrimeCounting.lean:162` |
| `Nat.primesLE_card_eq_primeCounting` | `#(primesLE n) = π n` | `Mathlib/NumberTheory/PrimeCounting.lean:261` |

Notes:

- The file header of `Primorial.lean:21-22` states it “defines the primorial
  function … and proves that `primorial n ≤ 4 ^ n`” — that $4^n$ bound is the
  *only* explicit primorial growth bound in the file (§2).
- `Mathlib/Data/Nat/PrimeFin.lean` (the file named in the task) contains
  **no** θ/primorial material (grep `theta|primorial`: no matches). It
  provides the underlying `Nat.primeFactors` API used in §5:
  `def primeFactors (n : ℕ) : Finset ℕ := n.primeFactorsList.toFinset`
  (`PrimeFin.lean:37-38`) and
  `mem_primeFactors : p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0`
  (`PrimeFin.lean:42`, `@[simp, grind =]`).
- The `θ`↔primorial bridge is only needed if you work with the real
  Chebyshev θ; for a prime index $p$ the ℕ-form in §3 avoids the floor
  entirely.

## 2. Explicit Chebyshev bounds — present, but borderline ($c=\log4$)

All in `Mathlib/NumberTheory/Chebyshev.lean` unless stated. **Import note:**
these need `Mathlib.NumberTheory.Chebyshev` (pulled in transitively by
`WeakPNT`); `Mathlib.NumberTheory.Primorial` alone does *not* provide
`Chebyshev.theta_le_log4_mul_x` (verified: `#check` under a Primorial-only
import fails with “unknown identifier”; under `WeakPNT` it resolves).

| Name | Exact statement | Location |
|---|---|---|
| `primorial_le_four_pow` | `theorem primorial_le_four_pow (n : ℕ) : n# ≤ 4 ^ n` (strict version `primorial_lt_four_pow (n) (hn : n ≠ 0) : n# < 4 ^ n` at line 122) | `Mathlib/NumberTheory/Primorial.lean:142-145` |
| `Chebyshev.theta_le_log4_mul_x` | `theorem theta_le_log4_mul_x {x : ℝ} (hx : 0 ≤ x) : θ x ≤ log 4 * x` — proof is `primorial_le_four_pow` in log form (lines 191–197) | `Mathlib/NumberTheory/Chebyshev.lean:189-197` |
| `Chebyshev.theta_ge` | `theorem theta_ge (n : ℕ) : n * log 2 - log (n + 1) - 2 * √n * log n ≤ θ n` (real form `theta_ge'` at 543–546) | `Mathlib/NumberTheory/Chebyshev.lean:537-541` |
| `Chebyshev.psi_le_const_mul_self` | `theorem psi_le_const_mul_self {x : ℝ} (hx : 0 ≤ x) : ψ x ≤ (log 4 + 4) * x` — worse constant, and for ψ not θ; with `theta_le_psi` (`Chebyshev.lean:432`) it does not beat $\log4$ | `Mathlib/NumberTheory/Chebyshev.lean:482-485` |
| `Chebyshev.eventually_primeCounting_le` | `theorem eventually_primeCounting_le {ε : ℝ} (εpos : 0 < ε) : ∀ᶠ x in atTop, π ⌊x⌋₊ ≤ (log 4 + ε) * x / log x` — an eventual π-bound, still with $\log4$ | `Mathlib/NumberTheory/Chebyshev.lean:858-860` |
| `Chebyshev.pi_le_log4_mul_div` | `theorem pi_le_log4_mul_div {x : ℝ} (hx : 1 < x) : π ⌊x⌋₊ ≤ log 4 * x / log √x + √x` | `Mathlib/NumberTheory/Chebyshev.lean:917-918` |

**Missing-API finding.** Grep over `Mathlib/NumberTheory` for `theta_le`
finds only `theta_le_log4_mul_x`, `theta_le_psi` (432) and
`theta_le_pi_mul_log`/`theta_le_pi_mul_log'` (889/892, which bound θ by
$\pi(x)\log x$, not by $cx$); grep for `6 / 5` in `Mathlib/NumberTheory`
finds no matches. So: **no explicit bound $\theta(x)\le c x$ with any fixed
$c<\log4$, and no eventual $\log(\mathrm{primorial}\,n)\le c n$ lemma with
$c<\log4$, exists in Mathlib.** The only route to $c<\log4$ is the PNT
asymptotics of §3. Since $\log4\approx1.386>6/5=1.2$, the explicit bound
leaves no exponential margin for an $abc$ step that multiplies the RHS by
$(1+\varepsilon)$; the extracted $c=6/5$ bound (§4) is the usable one.

## 3. PNT asymptotics — the sufficient API (all in `Mathlib/NumberTheory/LSeries/WeakPNT.lean`)

| Name | Exact statement | Location |
|---|---|---|
| `Chebyshev.tendsto_theta_div_atTop` | `theorem tendsto_theta_div_atTop : Tendsto (fun x ↦ θ x / x) atTop (𝓝 1)` ($x:\mathbb R$) | `WeakPNT.lean:94-98` |
| `Chebyshev.isEquivalent_theta_id` | `theorem isEquivalent_theta_id : θ ~[atTop] id` | `WeakPNT.lean:100-104` |
| `Nat.tendsto_log_primorial_div_atTop` | `theorem tendsto_log_primorial_div_atTop : Tendsto (fun n ↦ Real.log (primorial n) / n) atTop (𝓝 1)` ($n:\mathbb N$; in `namespace Nat`, line 140) | `WeakPNT.lean:236-240` |
| `Nat.isEquivalent_log_primorial_id` | `theorem isEquivalent_log_primorial_id : (fun n ↦ Real.log (primorial n)) ~[atTop] (↑·)` | `WeakPNT.lean:242-246` |
| `Nat.isEquivalent_primeCounting` | `theorem isEquivalent_primeCounting : (fun x : ℝ ↦ (primeCounting ⌊x⌋₊ : ℝ)) ~[atTop] fun x ↦ x / Real.log x` — full PNT for π; **not needed** for the primorial bound (going via π is lossy) | `WeakPNT.lean:142-144` |

The ℕ-form `Nat.tendsto_log_primorial_div_atTop` is the recommended route:
its proof (`WeakPNT.lean:239-240`) is literally
`Chebyshev.tendsto_theta_div_atTop` composed with
`tendsto_natCast_atTop_atTop` and rewritten by
`theta_eq_log_primorial`, so using it avoids the `⌊x⌋₊` floor and matches
`primorial p` (the product over primes $\le p$) syntactically.

**Import cost.** `WeakPNT.lean:9-11` publicly imports
`Mathlib.NumberTheory.Chebyshev`, `...LSeries.PrimesInAP` and
`...LSeries.WienerIkehara`. In this checkout the oleans are already built and
the scratch check importing `WeakPNT` completed well within timeout — a
`lake build` wall-time consideration, not a blocker.

## 4. Extracted eventual bound `[COMPILED]`

General form (any $c>1$), plus the $\exp$ form requested in the task and the
real-θ analogue. The whole block below was fed verbatim to
`lake env lean --stdin` (see §6 for the exact command and the Windows UTF-8
caveat); it exited **0** with no errors/warnings, and `#print axioms` on each
of the five theorems returned exactly `[propext, Classical.choice, Quot.sound]`.

```lean
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.RingTheory.Radical.NatInt

open Filter

theorem eventually_log_primorial_le (c : ℝ) (hc : 1 < c) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      Real.log (primorial p) ≤ c * (p : ℝ) := by
  have h := Nat.tendsto_log_primorial_div_atTop.eventually_lt_const hc
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp (h.and (Filter.eventually_gt_atTop 0))
  refine ⟨max P 1, fun p hp => ?_⟩
  obtain ⟨hdiv, hp0⟩ := hP p (le_trans (le_max_left P 1) hp)
  have hp0R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  exact ((div_lt_iff₀ hp0R).mp hdiv).le

theorem eventually_primorial_le_exp (c : ℝ) (hc : 1 < c) :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      (primorial p : ℝ) ≤ Real.exp (c * (p : ℝ)) := by
  obtain ⟨P₀, hP₀⟩ := eventually_log_primorial_le c hc
  refine ⟨P₀, fun p hp => ?_⟩
  have hpos : (0 : ℝ) < (primorial p : ℝ) := by exact_mod_cast primorial_pos p
  rw [← Real.exp_log hpos]
  exact Real.exp_le_exp.mpr (hP₀ p hp)

theorem eventually_theta_le (c : ℝ) (hc : 1 < c) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → Chebyshev.theta x ≤ c * x := by
  have h := Chebyshev.tendsto_theta_div_atTop.eventually_lt_const hc
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp (h.and (Filter.eventually_gt_atTop 0))
  refine ⟨max X 1, fun x hx => ?_⟩
  obtain ⟨hdiv, hx0⟩ := hX x (le_trans (le_max_left X 1) hx)
  exact ((div_lt_iff₀ hx0).mp hdiv).le
```

(The two radical lemmas of §5 were in the same stdin run; see there.)

**Usage.** The task's requested shape is the $c=6/5$ instance:
`eventually_primorial_le_exp (6 / 5) (by norm_num)` gives
`∃ P₀ : ℕ, ∀ p ≥ P₀, (primorial p : ℝ) ≤ Real.exp ((6 / 5) * (p : ℝ))`.
Remarks:

- Primality of $p$ is **not** needed: the bound holds for all naturals
  $p\ge P_0$, so it applies a fortiori when $p$ ranges over primes in the
  $abc$ implication.
- The log form (`eventually_log_primorial_le`) is the cheaper primary lemma
  (one `eventually_lt_const` + one division); the exp form costs one extra
  `Real.exp_log`/`Real.exp_le_exp` step. Keep the log form if the downstream
  $abc$ inequality is manipulated in logs, the exp form if it is kept
  multiplicative.
- Mechanism: `Filter.Tendsto.eventually_lt_const` (the `@[to_dual]` partner
  of `eventually_const_lt`, `Mathlib/Topology/Order/OrderClosed.lean:236-239`;
  `#check` signature: `v < u → Tendsto f l (𝓝 v) → ∀ᶠ a in l, f a < u`) turns
  $\log(\mathrm{primorial}\,n)/n\to1<c$ into an eventual strict bound;
  intersecting with `eventually_gt_atTop 0` legitimises division
  (`div_lt_iff₀`). Any constant $c\in(1,\log4)$ works identically.

## 5. Primorial = ∏ primes ≤ p, primeFactors, and radical API

### 5.1 Available directly

| Name | Exact statement | Location |
|---|---|---|
| `primorial_eq_prod_primesLE` | `primorial n = ∏ p ∈ primesLE n, p` (by `rfl`) — this **is** the “product of primes ≤ p” API | `Primorial.lean:44` |
| `primeFactors_primorial` | `(primorial n).primeFactors = primesLE n` | `Primorial.lean:46` |
| `primorial_pos` / `primorial_ne_zero` | `0 < primorial n` / `primorial n ≠ 0` | `Primorial.lean:56, 59` |
| `primorial_mono`, `primorial_monotone`, `primorial_dvd_primorial` | monotonicity and `m ≤ n → primorial m ∣ primorial n` | `Primorial.lean:61-67` |
| `Nat.Prime.dvd_primorial_iff` | `Nat.Prime p → (p ∣ primorial n ↔ p ≤ n)` (argument resolves to `Nat.Prime p`; `#check`-verified) | `Primorial.lean:93` |
| `Squarefree.dvd_primorial` | `Squarefree n → n ∣ primorial n` | `Primorial.lean:103-106` |
| `squarefree_primorial` | `Squarefree (primorial n)` | `Primorial.lean:147-152` |
| `Nat.prod_primeFactors_of_squarefree` | `Squarefree n → ∏ p ∈ n.primeFactors, p = n` | `Mathlib/Data/Nat/Squarefree.lean:343` |
| `Nat.mem_primeFactors` | `p ∈ n.primeFactors ↔ Nat.Prime p ∧ p ∣ n ∧ n ≠ 0` | `Mathlib/Data/Nat/PrimeFin.lean:42` |

### 5.2 Radical: the name trap, and what is missing

- There is **no `Nat.radical` definition**. The radical is
  `UniqueFactorizationMonoid.radical`, defined at
  `Mathlib/RingTheory/Radical/Basic.lean:141-144` as
  `def radical (a : M) : M := (primeFactors a).prod id`
  (here `primeFactors` is the unique-factorization-monoid one).
  The ℕ-lemmas live in `namespace Nat` in
  `Mathlib/RingTheory/Radical/NatInt.lean` (with
  `open UniqueFactorizationMonoid` at line 35), but their statements are
  about `UniqueFactorizationMonoid.radical n`. Write the fully qualified
  name in $abc$-related definitions.
- Present ℕ-lemmas (`NatInt.lean`): `Nat.radical_eq_prod_primeFactors :
  radical n = ∏ p ∈ n.primeFactors, p` (line 50);
  `Nat.radical_pos` (53); `Nat.radical_le_self_iff : radical n ≤ n ↔ n ≠ 0`
  (69–70, `@[simp]`); `Nat.primeFactors_radical` (75);
  `Nat.radical_dvd_iff (hk : k ≠ 0) : radical n ∣ k ↔ n.primeFactors ⊆
  k.primeFactors` (78–80). Also unconditional (any UFM):
  `UniqueFactorizationMonoid.radical_mul_dvd : radical (a * b) ∣ radical a *
  radical b` (`Basic.lean:333`) — no coprimality needed to *bound* a radical.
- **Missing as named lemmas** (grep-verified): (i)
  `radical (primorial n) = primorial n`; (ii) any
  `radical n ≤ primorial p` bound from `n.primeFactors ⊆ primesLE p`, i.e.
  the formal “$p$-smooth ⇒ $\operatorname{rad}(n)\le\prod_{q\le p}q$” step.
  Both are 2–4 line compositions of the above and are proved here
  `[COMPILED]` (same stdin run as §4):

```lean
theorem radical_primorial (n : ℕ) :
    UniqueFactorizationMonoid.radical (primorial n) = primorial n := by
  rw [Nat.radical_eq_prod_primeFactors, primeFactors_primorial,
    ← primorial_eq_prod_primesLE]

theorem radical_le_primorial_of_subset {n p : ℕ}
    (h : n.primeFactors ⊆ Nat.primesLE p) :
    UniqueFactorizationMonoid.radical n ≤ primorial p := by
  apply Nat.le_of_dvd (primorial_pos p)
  rw [Nat.radical_dvd_iff (primorial_ne_zero p), primeFactors_primorial]
  exact h
```

  (An alternative route to (i): `squarefree_primorial` +
  `Nat.prod_primeFactors_of_squarefree` +
  `Nat.radical_eq_prod_primeFactors`. The route above is shorter.)
  Caveat, verified in scratch: `Nat.le_of_dvd` needs its `Nat.` prefix
  unless `open Nat` is in scope (the unqualified `le_of_dvd` fails; cf.
  `Primorial.lean:35` `open Nat`).

**How the $abc$ step consumes this.** Under the smoothness assumption
$P^{+}(N)\le p$ (every prime divisor $q\mid N$ satisfies $q\le p$),
`Nat.mem_primeFactors` turns it into `N.primeFactors ⊆ Nat.primesLE p`, and
`radical_le_primorial_of_subset` gives
$\operatorname{rad}(N)\le\operatorname{primorial}(p)$ in ℕ; composing with
§4's `eventually_log_primorial_le` (resp. `eventually_primorial_le_exp`)
gives $\log\operatorname{rad}(N)\le\frac65p$ (resp.
$\operatorname{rad}(N)\le e^{(6/5)p}$) for all large $p$ — the primorial
input the $abc\Rightarrow P^{+}(4^{p}-k)>p$ argument needs. Contraposition
(handle $N=0$ separately where the application requires it) yields the
large prime factor. The rest of that implication (the $abc$ hypothesis
itself, gcd-reduction of the triple) is outside this audit's scope; in
particular Mathlib has no $abc$ statement — see Phase 18 §3 for the proposed
`Prop` formulations.

## 6. Verification log

- Command (PowerShell, Windows): the §4+§5 code block piped as
  `$code | lake env lean --stdin`, after setting
  `$OutputEncoding = [System.Text.UTF8Encoding]::new()` and
  `[Console]::OutputEncoding = [System.Text.UTF8Encoding]::new()`.
  **Result: exit code 0, no errors, no `sorry` warnings.** `#print axioms`
  for `eventually_log_primorial_le`, `eventually_primorial_le_exp`,
  `eventually_theta_le`, `radical_primorial`,
  `radical_le_primorial_of_subset` each reported exactly
  `[propext, Classical.choice, Quot.sound]`.
- **Windows pitfall (for whoever re-runs this):** without the UTF-8
  `$OutputEncoding` setting, PowerShell 5.1 mangles `ℝ`/`∃`/`∀` in the pipe
  and Lean fails with spurious `unexpected token` parse errors at the type
  ascriptions. This is an encoding artefact of the shell, not a Lean error;
  with UTF-8 encoding the identical code compiles clean (first attempt
  failed this way, second attempt exit 0).
- A second scratch stdin run `#check`ed `@Nat.Prime.dvd_primorial_iff`
  (argument is `Nat.Prime p`), `@Squarefree.dvd_primorial`,
  `@squarefree_primorial`, `@Nat.prod_primeFactors_of_squarefree`,
  `@Nat.mem_primeFactors`, `@Nat.primesLE_card_eq_primeCounting`,
  `@primorial_le_four_pow` — all resolved — and confirmed
  `@Chebyshev.theta_le_log4_mul_x` is *unknown* under a Primorial-only import
  (needs `Mathlib.NumberTheory.Chebyshev`/`WeakPNT`), as flagged in §2.
- All file:line citations above were read directly from
  `.lake/packages/mathlib/` at the cited lines in this checkout.
