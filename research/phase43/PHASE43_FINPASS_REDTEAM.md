# Phase 43 — S3 FinPass Identity Red Team

**Scope.** Audit of the Phase 43 FinPass inclusion–exclusion identity
(`radCondEquiv` → per-prime identity → summed identity →
`SectorSplitHypFour ⟹ FinPass` derivation), exact Mathlib name hunt,
edge-case traps, and scratch-compiled replacement snippets.

**Snapshot audited.** `ProofGen/Erdos479/Phase43Split.lean` at commit
`f52b0b1` ("Erdos479 Phase 43: FinPass reduced to complete-splitting
densities", file SHA-256 `565F61DEF10BA59351555AAFD1434687D5943F141FDEDCE4FD1157B7DBA5E5D6`),
imports `ProofGen.Erdos479.Phase42LargeTail` (Phase 41 definitions:
`levelCountFour` :135, `finPassFour` :354, `FinPassHypFour` :598,
`sectorCard_eq_moebius` :277 in `Phase41UB.lean`).
Toolchain `leanprover/lean4:v4.36.0`. No Lean files were edited by S3;
all scratch work is in temp files (Section 9).

**Bottom line.**

| Item | Verdict |
|---|---|
| `radCondEquiv` statement (incl. $t=0$, $S=\varnothing$) | **PASS** — true as stated; committed proof compiles |
| `Finset.prod_primes_dvd` vs manual induction | Manual induction (committed, lines 80–120) works but reinvents a one-liner; **replace recommended** |
| Expansion $\prod(1-a_\ell)=\sum_{S}(-1)^{\lvert S\rvert}\prod_S a_\ell$ in ℤ | **PASS** — two compiled routes (`Finset.prod_sub` one-liner; `prod_one_add`+`prod_neg`) |
| Per-prime identity `finPass_indicator_eq` | **PASS** (hypotheses $3\le p\le X$ are load-bearing, keep them) |
| Summed identity `finPassCard_eq_sum_split` | **PASS** — Phase 41 shape reused correctly |
| `SectorSplitHypFour` convergence quantifiers $\forall M\,\forall\varepsilon\,\exists X_0$ | **PASS** — correct finite-uniform order; do not strengthen to $\exists X_0\forall M$ |
| `SectorSplitHypFour` clause $0<c_{m,n}$ | **OVERSTRONG / dead** — falsified at $k=0$, unused by the derivation; weaken to $0\le c_{m,n}$ or drop |
| $\delta$-clause $\forall y_1\ge y_{0s},\ \delta\le\sum$ | Sufficient, but stronger than needed; $\forall Y\,\exists y\ge Y$ suffices even for the package. Keep only if that is the intended analytic input |
| Package derivation `SectorDensityHypFour_of_SectorChebUBHypFour` | **PASS**, incl. the $\delta/8$ constant (see §7.4) |
| Warnings | Committed file compiles with deprecation warnings (`if_pos`/`if_neg`/`if_true`/`if_false`, lines 211–300) and one `ring_nf` info at line 275; mechanical cleanup recommended, not blocking |

No `sorry`/`admit`/`axiom`/`native_decide` in the committed file
(grep: no matches). Axiom audit (§9): every audited theorem depends
only on `[propext, Classical.choice, Quot.sound]`.

---

## 1. Exact Mathlib names (name hunt results)

All signatures verified by `#check` in scratch (Lean v4.36.0).

### 1.1 Product-of-primes divides — the coprime-product hunt

**Use this:**
```lean
Finset.prod_primes_dvd {s : Finset M₀} (n : M₀)
    (h : ∀ a ∈ s, Prime a) (div : ∀ a ∈ s, a ∣ n) : ∏ p ∈ s, p ∣ n
```
`Mathlib/Algebra/BigOperators/Associated.lean:144` (namespace `Finset`).
For $M_0=\mathbb N$ the instances `[IsCancelMulZero ℕ]`,
`[Subsingleton ℕˣ]` are automatic. **Trap:** the first explicit argument
is the target $n$, and `Prime a` is the general `_root_.Prime`, not
`Nat.Prime`. Convert with `Nat.Prime.prime`
(alias of `Nat.prime_iff.mp`, `Mathlib/Data/Nat/Prime/Defs.lean:430–433`):
```lean
Finset.prod_primes_dvd j (fun ℓ hℓ => (hS ℓ hℓ).prime)
  (fun ℓ hℓ => (hℓj ℓ hℓ).mp (hall ℓ hℓ))
```
An earlier draft iteration omitted `j` and passed the `Nat.Prime`
hypothesis directly; the elaborator errors are
"argument `hS` has type `∀ ℓ ∈ S, Nat.Prime ℓ` but is expected to have
type `ℕ`" and "`ℓ ∣ j` expected `Prime ℓ`" — exactly the two traps above.

**Not found / not applicable:**

- `Finset.prod_dvd_iff` — does not exist. Only
  `PrimeMultiset.prod_dvd_iff` (`Mathlib/Data/PNat/Factors.lean:336`,
  about `PrimeMultiset.prod`) and `prod_dvd_iff` for product types
  (`Mathlib/Algebra/Divisibility/Prod.lean:23`).
- `Nat.Coprime.prod_dvd_of_dvd` (and variants) — no such lemma in
  `Mathlib/Data/Nat/**`. There is the binary
  `Nat.Coprime.mul_dvd_of_dvd_of_dvd : Coprime a b → a ∣ z → b ∣ z → a * b ∣ z`
  (used in the committed manual induction, line 110) and
  `Nat.Coprime.prod_left`/`prod_right` (about coprimality of a product,
  `Mathlib/Data/Nat/GCD/BigOperators.lean:47,50`), neither of which
  directly gives $\prod\mid j$.
- `Finset.prod_dvd_of_coprime` exists
  (`Mathlib/RingTheory/Coprime/Lemmas.lean:101`):
  `(↑t).Pairwise (IsCoprime on s) → (∀ i ∈ t, s i ∣ z) → ∏ x ∈ t, s x ∣ z`.
  For $\mathbb N$ this is awkward: `IsCoprime a b` in a semiring and the
  bridge is `Nat.isCoprime_iff_coprime : IsCoprime (m : ℤ) n ↔ Nat.Coprime m n`
  (`Lemmas.lean:49`, note the cast to ℤ). Distinct primes are coprime via
  `Nat.coprime_primes : Coprime p q ↔ p ≠ q`
  (`Mathlib/Data/Nat/Prime/Basic.lean:208`). Strictly more work than
  `Finset.prod_primes_dvd`; avoid.

Reverse direction ($\prod\mid j \Rightarrow$ each $\ell\mid j$):
`Finset.dvd_prod_of_mem (f : ι → M) (h : a ∈ s) : f a ∣ ∏ i ∈ s, f i`,
then `dvd_trans`. No distinctness needed.

### 1.2 Powerset expansion

```lean
Finset.prod_add (f g : ι → R) (s : Finset ι) :
  ∏ i ∈ s, (f i + g i) = ∑ t ∈ s.powerset, (∏ i ∈ t, f i) * ∏ i ∈ s \ t, g i
```
`Mathlib/Algebra/BigOperators/Ring/Finset.lean:174`.

```lean
Finset.prod_one_add (s : Finset ι) : ∏ i ∈ s, (1 + f i) = ∑ t ∈ s.powerset, ∏ i ∈ t, f i  -- :199
Finset.prod_add_one (s : Finset ι) : ∏ i ∈ s, (f i + 1) = ∑ t ∈ s.powerset, ∏ i ∈ t, f i  -- :203
Finset.prod_sub [DecidableEq ι] (f g : ι → R) (s : Finset ι) :
  ∏ i ∈ s, (f i - g i) = ∑ t ∈ s.powerset, ((-1) ^ #t * ∏ i ∈ s \ t, f i) * ∏ i ∈ t, g i  -- :264
Finset.prod_neg (f : ι → M) : ∏ x ∈ s, -f x = (-1) ^ #s * ∏ x ∈ s, f x  -- :36
```
There is **no** ready-made `prod_one_sub` powerset form (only the
ordered telescoping `Finset.prod_one_sub_ordered`, :281). The expansion
lemma is a 2–5 line corollary (§3).

### 1.3 Cardinality of powerset; indicator products

```lean
Finset.card_powerset (s : Finset α) : #(s.powerset) = 2 ^ #s   -- @[simp], Data/Finset/Powerset.lean:102
Finset.prod_boole : (∏ i ∈ s, if p i then (1 : M₀) else 0) = if ∀ i ∈ s, p i then 1 else 0
  -- Algebra/BigOperators/GroupWithZero/Finset.lean:44
Finset.mem_powerset : s ∈ powerset t ↔ s ⊆ t                  -- Powerset.lean:36
Finset.abs_sum_le_sum_abs (f : ι → G) (s : Finset ι) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i|
  -- Algebra/Order/BigOperators/Group/Finset.lean:374
```
`Finset.prod_boole` is the cleanest way to turn
$\prod_{\ell\in S}[\![\mathrm{Bad}_\ell]\!]$ into
$[\![\forall\ell\in S,\ \mathrm{Bad}_\ell]\!]$ (§4.2); the committed file
instead proves this by `prod_eq_one`/`prod_eq_zero` case splits
(lines 247–270), which also works.

### 1.4 Arithmetic helpers used

```lean
orderOf_dvd_iff_pow_eq_one : orderOf x ∣ n ↔ x ^ n = 1
Nat.mul_div_cancel_left (m : ℕ) {n : ℕ} (h : 0 < n) : n * m / n = m
Nat.div_mul_cancel : n ∣ m → m / n * n = m
Finset.prod_pos : (∀ i ∈ s, 0 < f i) → 0 < ∏ i ∈ s, f i
Finset.prod_dvd_prod_of_subset : s ⊆ t → (∏ i ∈ s, f i) ∣ ∏ i ∈ t, f i  -- (committed line 393)
```

---

## 2. `radCondEquiv` — statement audit and compiled proof

Committed statement (`Phase43Split.lean:35–38`), equivalent to the lead
plan's $\forall$-form with hypothesis order permuted:
```lean
theorem radCondEquiv {p t : ℕ} (g : ZMod p) (ht : g ^ t = 1)
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ((∀ ℓ ∈ S, ℓ ∣ t ∧ g ^ (t / ℓ) = 1) ↔
      (∏ ℓ ∈ S, ℓ) ∣ t ∧ g ^ (t / (∏ ℓ ∈ S, ℓ)) = 1)
```

**Mathematical check.** For $t>0$: $g^t=1$ gives $d:=\mathrm{orderOf}\,g\mid t$,
$d>0$, $t=dj$. For prime $\ell$:
$(\ell\mid t\ \wedge\ g^{t/\ell}=1)\iff \ell\mid j$
($t=\ell u$, $d\mid u$ gives $j=\ell\cdot(u/d)$; conversely
$t/\ell=d\cdot(j/\ell)$). Then $\prod\mid j\iff\forall\ell\in S,\ell\mid j$
(forward: `prod_primes_dvd`; reverse: `dvd_prod_of_mem`), and
$\prod\mid j \iff (\prod\mid t\ \wedge\ g^{t/\prod}=1)$ by the same
$\ell$-argument with $\ell$ replaced by the (-positive) product — no
coprimality between $\prod$ and $d$ is needed. All steps check out;
no counterexample. (Brute-force sanity is unnecessary given the
compiled proof, but the $t=0$ and $S=\varnothing$ cases below were the
only plausible failure points.)

**Edge cases.**

- **$t=0$.** Both sides are true (any prime/product divides $0$;
  $0/\ell=0/\prod=0$, $g^0=1$), but the $d$-argument breaks:
  `orderOf g` may be $0$ (e.g. $g=0$ in `ZMod p`, $p>1$, or infinite
  order in `ZMod 0`). The proof must split $t=0$ first — committed
  proof does (`by_cases ht0 : t = 0 · subst; simp`). In the $t=0$ branch
  `ht` is not even needed. **Trap:** `Nat.pos_of_dvd_of_pos hdvd htpos`
  requires $0<t$; do not try to get $d>0$ from `isOfFinOrder` alone.
- **$S=\varnothing$.** $\prod=1$; LHS vacuous; RHS is
  $1\mid t\ \wedge\ g^{t/1}=1$, which is exactly `ht`. The general proof
  covers it (`Finset.prod_pos` gives $\prod>0$ also for $\varnothing$,
  value $1$; `prod_primes_dvd` on $\varnothing$ gives $1\mid j$), but
  note the manual-induction replacement in the committed file needs its
  $\varnothing$ case (`simp`, line 88) — another reason to prefer
  `prod_primes_dvd`.
- **$\ell\mid t$ is essential in the $\ell$-step.** From $g^{t/\ell}=1$
  alone (with truncated division) one cannot conclude $\ell\mid j$;
  the proof correctly pairs it with $\ell\mid t$ to write $t=\ell v$
  and identify $t/\ell=v$ via `Nat.mul_div_cancel_left`.
- **Orientation traps** (all hit during scratch iteration):
  `rw [orderOf_dvd_iff_pow_eq_one]` on goal `g ^ (t/ℓ) = 1` fails —
  rewrite with `←`, or `apply orderOf_dvd_iff_pow_eq_one.mp`.
  `Nat.div_mul_cancel h : t / P * P = t` has the factors in the opposite
  order to `P * (t / P)`; bridge with `mul_comm`/`ring` in an equation
  proof, not by `rw`. Dvd witnesses: `⟨c, hc⟩` for `a ∣ b` means
  `b = a * c` (committed line 152 `⟨c, h3.symm⟩` is correct).

**Compiled replacement proof** (scratch-verified, exact committed
signature; only difference from committed file is the one-line
`prod_primes_dvd` step replacing lines 80–120, and no dead `hjpos`):

```lean
theorem radCondEquiv {p t : ℕ} (g : ZMod p) (ht : g ^ t = 1)
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ((∀ ℓ ∈ S, ℓ ∣ t ∧ g ^ (t / ℓ) = 1) ↔
      (∏ ℓ ∈ S, ℓ) ∣ t ∧ g ^ (t / (∏ ℓ ∈ S, ℓ)) = 1) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp
  · have hdvd : orderOf g ∣ t := orderOf_dvd_iff_pow_eq_one.mpr ht
    have hdpos : 0 < orderOf g := Nat.pos_of_dvd_of_pos hdvd (by omega)
    obtain ⟨j, hj⟩ := hdvd
    have hℓj : ∀ ℓ ∈ S, (ℓ ∣ t ∧ g ^ (t / ℓ) = 1) ↔ ℓ ∣ j := by
      intro ℓ hℓS
      have hℓprime : ℓ.Prime := hS ℓ hℓS
      constructor
      · rintro ⟨hℓt, hℓpow⟩
        have hdu : orderOf g ∣ t / ℓ :=
          orderOf_dvd_iff_pow_eq_one.mpr hℓpow
        obtain ⟨v, hv⟩ := hℓt
        obtain ⟨w, hw⟩ := hdu
        have hdiv : t / ℓ = v := by
          rw [hv]
          exact Nat.mul_div_cancel_left v hℓprime.pos
        have hEq : orderOf g * j = orderOf g * (ℓ * w) := by
          have hvd : v = orderOf g * w := by rw [← hdiv]; exact hw
          rw [← hj, hv, hvd]
          ring
        exact ⟨w, Nat.eq_of_mul_eq_mul_left hdpos hEq⟩
      · intro hℓj
        obtain ⟨w, hw⟩ := hℓj
        refine ⟨?_, ?_⟩
        · exact ⟨orderOf g * w, by rw [hj, hw]; ring⟩
        · apply orderOf_dvd_iff_pow_eq_one.mp
          have hdiv : t / ℓ = orderOf g * w := by
            rw [hj, hw, show orderOf g * (ℓ * w) = ℓ * (orderOf g * w) from by ring]
            exact Nat.mul_div_cancel_left _ hℓprime.pos
          rw [hdiv]
          exact dvd_mul_right _ _
    constructor
    · intro hall
      have hRj : (∏ ℓ ∈ S, ℓ) ∣ j :=
        Finset.prod_primes_dvd j (fun ℓ hℓS => (hS ℓ hℓS).prime)
          (fun ℓ hℓS => (hℓj ℓ hℓS).mp (hall ℓ hℓS))
      have hRt : (∏ ℓ ∈ S, ℓ) ∣ t := by
        rw [hj]
        exact dvd_trans hRj ⟨orderOf g, by ring⟩
      refine ⟨hRt, ?_⟩
      apply orderOf_dvd_iff_pow_eq_one.mp
      obtain ⟨c, hc⟩ := hRj
      have h1 : t / (∏ ℓ ∈ S, ℓ) = orderOf g * c := by
        rw [hj, hc, show orderOf g * ((∏ ℓ ∈ S, ℓ) * c) =
          (∏ ℓ ∈ S, ℓ) * (orderOf g * c) from by ring,
          Nat.mul_div_cancel_left _
            (Finset.prod_pos (fun ℓ hℓS => (hS ℓ hℓS).pos))]
      rw [h1]
      exact dvd_mul_right _ _
    · rintro ⟨hRt, hpow⟩
      have hdvdR : orderOf g ∣ t / (∏ ℓ ∈ S, ℓ) :=
        orderOf_dvd_iff_pow_eq_one.mpr hpow
      obtain ⟨c, hc⟩ := hdvdR
      have hRj : (∏ ℓ ∈ S, ℓ) ∣ j := by
        obtain ⟨u, hu⟩ := hRt
        have hdiv : t / (∏ ℓ ∈ S, ℓ) = u := by
          rw [hu]
          exact Nat.mul_div_cancel_left u
            (Finset.prod_pos (fun ℓ hℓS => (hS ℓ hℓS).pos))
        have hud : u = orderOf g * c := by rw [← hdiv]; exact hc
        have hEq : orderOf g * j = orderOf g * ((∏ ℓ ∈ S, ℓ) * c) := by
          rw [← hj, hu, hud]
          ring
        exact ⟨c, Nat.eq_of_mul_eq_mul_left hdpos hEq⟩
      intro ℓ hℓS
      exact (hℓj ℓ hℓS).mpr (dvd_trans (Finset.dvd_prod_of_mem _ hℓS) hRj)
```

Minor: committed `hjpos` (lines 45–50) is unused downstream — delete
with the manual induction. Also note `Nat.mul_left_cancel hdpos` is
used in the committed proof where present in Mathlib as
`Nat.mul_left_cancel : 0 < n → n * m = n * k → m = k`; the scratch uses
`Nat.eq_of_mul_eq_mul_left`. Either is fine.

---

## 3. Expansion lemma in ℤ — compiled snippets

Statement needed (ℕ-indexed specialization suffices everywhere below):
$$\prod_{\ell\in P}(1-a_\ell)=\sum_{S\in\mathcal P(P)}(-1)^{\lvert S\rvert}\prod_{\ell\in S}a_\ell
\qquad(a:P\to\mathbb Z).$$

**Route A (shortest; compiled).** Via `Finset.prod_sub` with $f\equiv1$;
`simpa` discharges $\prod_{P\setminus S}1=1$:
```lean
theorem prod_one_sub_eq_sum_powerset_nat {P : Finset ℕ} (a : ℕ → ℤ) :
    (∏ ℓ ∈ P, (1 - a ℓ)) =
      ∑ S ∈ P.powerset, (-1 : ℤ) ^ S.card * ∏ ℓ ∈ S, a ℓ := by
  have h := Finset.prod_sub (fun _ : ℕ => (1 : ℤ)) a P
  simpa using h
```

**Route B (compiled).** Via `Finset.prod_add_one` + `Finset.prod_neg`:
```lean
theorem prod_one_sub_eq_sum_powerset' {P : Finset ℕ} (a : ℕ → ℤ) :
    (∏ ℓ ∈ P, (1 - a ℓ)) =
      ∑ S ∈ P.powerset, (-1 : ℤ) ^ S.card * ∏ ℓ ∈ S, a ℓ := by
  have hodd : (∏ ℓ ∈ P, (1 - a ℓ)) = ∏ ℓ ∈ P, (-a ℓ + 1) := by
    apply Finset.prod_congr rfl
    intro ℓ _
    ring
  rw [hodd, Finset.prod_add_one]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.prod_neg]
```
(`Finset.prod_one_add` with $f:=-a$ also works after `add_comm`.)

The committed generic-$\iota$ version (lines 157–172, via
`Finset.prod_add` then `∏(-f ℓ)=∏((-1)*f ℓ)`, `prod_mul_distrib`,
`prod_const`) compiles as-is; Route A is shorter and stays in the
`DecidableEq ℕ` instance that is always available. If the generic form
is kept, note it secretly uses a `DecidableEq ι` instance
(`Classical.decEq` under `open Classical`); specializing to $\mathbb N$
removes that fragility.

---

## 4. Per-prime identity — audit

Committed statement (`Phase43Split.lean:175–182`): for $3\le p\le X$,
$[\![p\in\mathrm{finPassFour}\ k\ X\ y_0]\!] =
\sum_{S_4,S_k\subseteq P}(-1)^{|S_4|+|S_k|}[\![\mathrm{level}(\mathrm{rad}\,S_4,\mathrm{rad}\,S_k)]\!]$
with $P=(\mathrm{Icc}\ 2\ y_0).\mathrm{filter}\ \mathrm{Prime}$ and the
level predicate spelled out (matching `levelCountFour`'s filter
predicate at `Phase41UB.lean:136–138` — checked symbol-for-symbol,
including division grouping $((p-1)/2)/m$).

### 4.1 Traps found (all avoided in committed proof; keep avoiding)

1. **$\neg\forall\ell,\ A_\ell\wedge B_\ell$ does not `push_neg` to a
   disjunction.** `push Not at hall` (committed line 218) produces an
   implication-shaped component (`A → ¬B`); the committed proof then
   case-splits by_cases on `hA : A` and derives `B` from
   `hbad (fun hℓt h4eq => hA ⟨hℓt, h4eq⟩)` (line 231). Correct but
   opaque. The `prod_boole` helpers in §4.2 avoid it entirely.
2. **Rewriting an iff inside `ite` fails** ("motive is not type correct:
   the `Decidable` instance depends on the rewritten proposition") for
   `rw [← radCondEquiv …]` on an `if` goal. Committed proof correctly
   by_cases on the radical condition and uses
   `Finset.prod_eq_one`/`prod_eq_zero` (lines 249–270). Alternative:
   `Finset.prod_boole` + `ite_eq_left/right` (§4.2, compiled).
3. **`simp [htdef]` unfolds `t := (p-1)/2` in only some places**,
   leaving `hA`/`hB` (stated about `t`) unused and nested-`ite` goals
   that `ring` cannot close (one branch still emits a `ring_nf`
   suggestion info at committed line 275). Committed fallback
   (`simp only […] <;> try ring <;> rw [if_neg …tauto] <;> ring`,
   lines 272–278) compiles but is the most brittle spot in the file.
   Cleaner compiled alternative: after `rw [hprod4, hprodk, pow_add]`,
   `split_ifs with h1 h2 h3 h3 h3 h3 <;> simp_all` closes every branch
   (scratch-verified; the trailing `ring` is unreachable — remove it).
4. **`¬base` case needs the key lemma for *arbitrary* $m$** (committed
   lines 288–290): $m\mid t\wedge g^{t/m}=1\Rightarrow g^t=1$ for all $m$,
   via `Nat.div_mul_cancel hm : t/m*m = t`, then `pow_mul`. This is
   what kills every summand when $4^t\ne1$ or $k^t\ne1$ — including
   $S=\varnothing$ (rad $=1$, condition is exactly $g^t=1$). Note the
   lemma even survives $m=0$ formally (`0∣t` forces $t=0$), but in the
   actual sums $m=\mathrm{rad}\ge1$ always (§6).
5. **Deprecated names:** `if_pos`/`if_neg`/`if_true`/`if_false`
   throughout lines 211–300 emit deprecation warnings in Lean 4.36.
   Mechanical replacements `ite_eq_left`/`ite_eq_right`/`ite_true`/
   `ite_false` are scratch-verified in §4.2 and in the ¬base/¬prime
   branches. Also: unused simp arg `false_and` (line 274), unused-tactic
   linters (line 275), flexible `simp at hj` + info (lines 49–50, in the
   dead `hjpos` block), long lines 207–209 (under `lake build` linter set).

### 4.2 Compiled helper lemmas (recommended replacements)

```lean
/-- ∏ bad-indicators = radical indicator, via prod_boole. -/
theorem prod_bad_indicator_eq {p t : ℕ} (g : ZMod p) (ht : g ^ t = 1)
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    (∏ ℓ ∈ S, (if ℓ ∣ t ∧ g ^ (t / ℓ) = 1 then (1 : ℤ) else 0)) =
      if (∏ ℓ ∈ S, ℓ) ∣ t ∧ g ^ (t / (∏ ℓ ∈ S, ℓ)) = 1 then (1 : ℤ) else 0 := by
  rw [Finset.prod_boole]
  have heq := radCondEquiv g ht hS
  by_cases h : ∀ ℓ ∈ S, ℓ ∣ t ∧ g ^ (t / ℓ) = 1
  · rw [ite_eq_left h, ite_eq_left (heq.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun hr => h (heq.mpr hr))]

/-- ∏ (1 - indicator Q) = indicator (∀ℓ, ¬Q ℓ). -/
theorem prod_one_sub_indicator_eq {P : Finset ℕ} (Q : ℕ → Prop)
    [DecidablePred Q] :
    (∏ ℓ ∈ P, (1 - (if Q ℓ then (1 : ℤ) else 0))) =
      if ∀ ℓ ∈ P, ¬ Q ℓ then (1 : ℤ) else 0 := by
  have hfac : ∀ ℓ ∈ P, (1 - (if Q ℓ then (1 : ℤ) else 0)) =
      (if ¬ Q ℓ then (1 : ℤ) else 0) := by
    intro ℓ _
    by_cases h : Q ℓ <;> simp [h]
  rw [Finset.prod_congr rfl hfac, Finset.prod_boole]
```
With these, `hprod_eq` becomes: rewrite both products by
`prod_one_sub_indicator_eq`, then 4-case `by_cases` on
$\forall\ell\in P,\neg\mathrm{Bad}_4$ / $\neg\mathrm{Bad}_k$ closing by
`ite_eq_left/right` against `hmem` (scratch-verified as part of the
full fixed `finPass_indicator_eq`, §9 scratch3). Warning: do **not**
close those 4 cases with plain `simp [hmem, h4, hk]` — default simp
pushes $\neg(A\wedge B)$ to $A\to\neg B$ inside `hmem`'s statement and
mismatches `h4`/`hk`, leaving unsolved `ite` goals (hit in scratch).

The membership equivalence itself (`hmem`, committed lines 189–204) is
correct and is the right place where the quantifier-form trap is
settled (§6): `finPassFour` quantifies `∀ ℓ ≤ y₀, ℓ.Prime → …`
(`Phase41UB.lean:357`), and $\ell\in P\iff 2\le\ell\le y_0\wedge\ell.\mathrm{Prime}$
with $2\le\ell$ from `Nat.Prime.two_le` (`hℓprime.two_le`, line 204).

---

## 5. Summed identity — audit

Committed `finPassCard_eq_sum_split` (lines 309–363) **PASS**.
It reuses the Phase 41 shape (`sectorCard_eq_moebius`,
`Phase41UB.lean:283–330`): card = sum of indicators over `Icc 3 X`
(`Finset.card_filter` + cast), per-prime expansion, two `Finset.sum_comm`,
and `Finset.mul_sum` against the `levelCountFour` unfolding. The
`hlevel` block (lines 349–363) is the Phase 41 block verbatim — checked.

**Trap in the card step (hit in scratch, avoided in committed proof).**
If one first proves
`finPassFour k X y₀ = (Icc 3 X).filter (· ∈ finPassFour k X y₀)` and then
`rw`s it in the goal `card = ∑ p ∈ Icc 3 X, if p ∈ finPassFour …`,
`rw` also rewrites the occurrence inside the sum predicate, producing a
mismatched goal. Fixes: `nth_rewrite 1 […]`, or the committed approach
(lines 318–330): `unfold finPassFour` in the goal only, apply
`card_filter` with the unfolded predicate spelled out, then
`sum_congr` + `simp only [mem_filter, hpIcc, true_and]`. Both compile;
the `nth_rewrite` variant with the helper below is shorter:
```lean
theorem finPassFour_eq_filter_mem (k : ℤ) (X y₀ : ℕ) :
    finPassFour k X y₀ =
      (Finset.Icc 3 X).filter (fun p => p ∈ finPassFour k X y₀) := by
  ext p
  simp only [finPassFour, Finset.mem_filter, Finset.mem_Icc]
  tauto
-- then: nth_rewrite 1 [finPassFour_eq_filter_mem k X y₀]
--       have h := congrArg (Nat.cast (R := ℤ)) (Finset.card_filter …); push_cast at h; exact h
```
(scratch-verified). Cast step $\mathbb Z\to\mathbb R$ in the derivation
(committed lines 402–404): `congrArg (Int.cast (R := ℝ))` + `push_cast`
correctly turns $(-1:\mathbb Z)^e\cdot(\mathrm{level}:\mathbb Z)$ into
$(-1:\mathbb R)^e\cdot(\mathrm{level}:\mathbb R)$.

---

## 6. Edge-case audit (requested traps)

| Case | Verdict |
|---|---|
| $S=\varnothing$, rad $=1$ | ✓ Both sides of `radCondEquiv` reduce to $g^t=1$ (`ht`); in per-prime ¬base case the level condition at $(\varnothing,\varnothing)$ is exactly $4^t=k^t=1$, killed by `hkey`. In expansion, empty product $=1$, $(-1)^0=1$. |
| $t=0$ in `radCondEquiv` | ✓ Split first, `simp` closes; $d=\mathrm{orderOf}\,g$ may be $0$ and is never used. Per-prime identity never sees $t=0$ ($p\ge3\Rightarrow t\ge1$, `ht1`). |
| $\ell=2\in P$ | ✓ Included (`Icc 2 y₀`, prime). Proofs use only `ℓ.Prime.pos`/`two_le`; no oddness of $\ell$ is assumed anywhere (oddness of $p$ is used only via $3\le p$). $\mathrm{Bad}_2$ is a genuine inclusion–exclusion factor. |
| $\ell=0,1$ | ✓ Excluded by `Nat.Prime` filter on both sides (`finPassFour`'s `∀ℓ≤y₀, ℓ.Prime →`). $\ell=0$ would break `Nat.mul_div_cancel_left _ hℓpos`; $\ell=1$ is not prime. The `hmem` equivalence (§4.2) is exactly where this is discharged. |
| `finPassFour` quantifier form | ✓ `∀ ℓ, ℓ≤y₀ → ℓ.Prime → ¬Bad4 ∧ ¬Badk` (`Phase41UB.lean:357–359`) $\iff$ `∀ ℓ∈P, ¬Bad4 ∧ ¬Badk` via `mem_filter`/`mem_Icc`/`Prime.two_le`. No non-prime $\ell$ is silently dropped or added. |
| rad $=0$ / `levelCountFour … 0 n` | **Never arises in the identity.** For $S\subseteq P$, $\prod_{\ell\in S}\ell\ge1$: empty $\Rightarrow1$; else a product of primes $\ge2$. Proof: `Finset.prod_pos (fun ℓ hℓ => (hP ℓ (hS hℓ)).pos)` (scratch `rad_pos_of_subset`). Do not generalize sums to arbitrary $S\ni0$: in Lean $t/0=0$, $g^0=1$, and $0\mid t\iff t=0$ — a junk level that the current statements correctly never touch. (In `SectorSplitHypFour`'s convergence clause $m=0$ *does* appear; see §7.2 — harmless but pointless.) |
| $p<3$ ($p=2$, `ZMod 1`) | ✓ Excluded by `hp3 : 3 ≤ p` in per-prime and by `Icc 3 X` filter in `finPassFour`/`levelCountFour`. Keep these hypotheses; the identity is only claimed where it is used. |
| $y_0<2$ ($P=\varnothing$) | ✓ Powerset $=\{\varnothing\}$, both FinPass conditions and level-$(1,1)$ conditions coincide. Derivation: $N=(2^{\lvert P\rvert})^2=1$. |
| $X<3$ | ✓ Both finsets filter over `Icc 3 X = ∅`; identity is $0=0$ via the same card_filter route. |
| $p\nmid$ anything / $g=0$ in `ZMod p` | ✓ `radCondEquiv` allows $g=0$ ($t>0$: `ht` false unless… $0^t=0\ne1$ for $p>1$, so vacuous; $t=0$ branch handles it). Per-prime ¬base `hkey` covers $(k:\mathrm{ZMod}\,p)=0$ primes without special-casing. |

---

## 7. `SectorSplitHypFour` and the $\varepsilon$-derivation — audit

Committed definition (lines 368–376):
```lean
def SectorSplitHypFour (k : ℤ) : Prop :=
  ∃ c : ℕ → ℕ → ℝ, (∀ m n, 1 ≤ m → 1 ≤ n → 0 < c m n) ∧
  (∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ m ≤ M, ∀ n ≤ M,
    |(levelCountFour k X m n : ℝ) - c m n * (Nat.primeCounting X : ℝ)| ≤
      ε * (Nat.primeCounting X : ℝ)) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∃ y₀s : ℕ, 1 ≤ y₀s ∧ ∀ y₁ ≥ y₀s, δ ≤
    ∑ S4 ∈ ((Finset.Icc 2 y₁).filter Nat.Prime).powerset,
    ∑ Sk ∈ ((Finset.Icc 2 y₁).filter Nat.Prime).powerset,
      (-1 : ℝ) ^ (S4.card + Sk.card) * c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ))
```

### 7.1 Quantifier order — correct, do not "simplify"

`∀ M, ∀ ε, ∃ X₀, ∀ X ≥ X₀, ∀ m ≤ M, ∀ n ≤ M` is uniform convergence on
each finite square $[1,M]^2$. This is exactly what the derivation needs
(finite pairs, $X_0$ may depend on $M,\varepsilon$). **Trap:** the
seemingly stronger `∃ X₀, ∀ M, …` (one threshold for all levels) is a
different, almost certainly false statement (levels $m,n\asymp X$ have
counts $0$ or $1$, not $\approx c_{m,n}\pi(X)$ uniformly). Equally, a
pointwise-in-$(m,n)$ hypothesis would force a finite-max extraction of
$X_0$ over the powerset pairs in Lean; the $\forall M$ form avoids it.
The finite-set variant `∀ ε>0, ∀ T : Finset (ℕ×ℕ), ∃ X₀ … ∀ mn ∈ T …`
is equivalent in strength and also scratch-verified (§7.5) — either form
is fine; keep one.

### 7.2 The clause $0<c_{m,n}$ — overstrong, falsified at $k=0$, unused

- The derivation `finPass_lower_bound_of_SectorSplitHypFour`
  (lines 379–479) never uses `hcpos` (obtain it at line 385, never
  referenced again). Only convergence + $\delta$-positivity matter.
- It is **false for the hypothesis at $k=0$**: for $m=n=1$,
  `levelCountFour 0 X 1 1` counts primes $p\in[3,X]$ with
  $(0:\mathrm{ZMod}\,p)^{t}=1$, $t=(p-1)/2\ge1$; but $0^t=0\ne1$ in
  `ZMod p` ($p\ge3$), so the count is $0$ for every $X$, forcing
  $c_{1,1}=0$ under the convergence clause, contradicting $0<c_{1,1}$.
  (Downstream the package assumes $k\ne\pm1$ anyway, so this does not
  break soundness — the hypothesis is simply unsatisfiable at $k=0$,
  and strict positivity at *every* $(m,n)$ is an unneeded analytic
  burden at other special $k$.)
- **Recommendation:** replace `(∀ m n, 1 ≤ m → 1 ≤ n → 0 < c m n)` by
  `(∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ c m n)` or delete it. One-line change;
  derivation untouched.

Related hygiene: the convergence clause quantifies $m,n\le M$ including
$m=0$ or $n=0$. Harmless (forces $c_{0,\cdot}=c_{\cdot,0}=0$, satisfiable;
never applied at $0$ since rad $\ge1$), but cleaner with guards
`∀ m, 1 ≤ m → m ≤ M → ∀ n, 1 ≤ n → n ≤ M → …`. If added, the derivation
needs `1 ≤ rad` from `Finset.prod_pos` (`0 < rad` in ℕ is `1 ≤ rad`).

### 7.3 The $\delta$-clause — uniform-in-$y_1$ is stronger than needed

Committed: $\exists\delta>0\,\exists y_{0s}\ge1\,\forall y_1\ge y_{0s},\
\delta\le S(y_1)$ where $S(y)$ is the alternating sum
$\sum_{S_4,S_k\subseteq P(y)}(-1)^{|S_4|+|S_k|}c(\mathrm{rad}\,S_4,\mathrm{rad}\,S_k)$.
For `FinPassHypFour` alone, a single good cutoff suffices; for the
package (§7.4) one good cutoff *above an arbitrary bound* suffices.
So both
$$\text{(weak)}\quad \forall Y,\ \exists y\ge Y,\ \delta\le S(y)
\qquad\text{and}\qquad
\text{(committed, strong)}\quad \exists y_{0s},\ \forall y\ge y_{0s},\ \delta\le S(y)$$
work downstream with identical constants. The strong form is the
natural analytic statement if $S(y)\downarrow S(\infty)>0$ (decreasing
events, positive limiting density = sector density), in which case
$\inf_y S(y)=S(\infty)\ge\delta$ is available. **Recommendation:** keep
the committed form only if the intended Chebotarev input is stated
that way; otherwise weaken to (weak) to minimize the analytic burden.
Either way, the positivity must be uniform over *arbitrarily large*
cutoffs — a single fixed $y_0$ would break §7.4.

### 7.4 Package alignment ($C/y_0<\delta/4$) — correct, constant checked

`SectorUBHypFour'` (`Phase42LargeTail.lean:389–395`) needs **one** $y_0$
serving three roles: FinPass lower bound, per-prime UB threshold, and
$C/y_0<\delta_{\mathrm{pkg}}/4$. Committed derivation (lines 496–520):
$y_0=\max(y_{0s},\,y_{0u},\,\lceil 8C/\delta\rceil+1)$. With
$\delta_{\mathrm{pkg}}=\delta/2$ (from the $\varepsilon$-loss,
line 383 `(δ/2) * π(X) ≤ card`), the requirement is
$C/y_0<(\delta/2)/4=\delta/8$, i.e. $y_0>8C/\delta$ — exactly the
ceiling term (`Nat.le_ceil`, lines 502–515, verified). Increasing $y_0$
past $y_{0u}$ is safe for the UB clause ($\ell>y_0\Rightarrow\ell>y_{0u}$,
line 520). **Trap avoided:** FinPass is *decreasing* in $y_0$, so a lower
bound at a small cutoff does not transfer to larger cutoffs — this is
why §7.3 needs arbitrarily large good cutoffs, not just one $y_0$.

### 7.5 $\varepsilon$-management constants — checked

Committed derivation fixes $y_1$, $M=\prod_{\ell\in P}\ell$
($\mathrm{rad}\,S\le M$ via `Finset.prod_dvd_prod_of_subset` +
`Nat.le_of_dvd hMpos`, lines 390–394; $M\ge1$ also for $P=\varnothing$),
and $\varepsilon=\delta/\bigl(2\cdot2^{2\lvert P\rvert}\bigr)$ (line 395).
Pair count: $\lvert\mathcal P(P)\rvert^2=(2^{\lvert P\rvert})^2=2^{2\lvert P\rvert}$
via `Finset.card_powerset` (line 467) — the square is essential
(forgetting it undercounts by $2^{\lvert P\rvert}$). Error bound:
triangle inequality twice (`Finset.abs_sum_le_sum_abs`, lines 438, 447),
$|(-1)^e\cdot x|=|x|$ (line 457), double `sum_const` gives
$2^{2\lvert P\rvert}\cdot\varepsilon\pi(X)=\frac\delta2\pi(X)$
(lines 460–470, `hpow2` merges the two $2^{\lvert P\rvert}$ factors).
Main term $\ge\delta\pi(X)$ from `hδsum` (line 471). Hence
$\mathrm{card}\ge\delta\pi-\frac\delta2\pi=\frac\delta2\pi$. `X₀`
correctly depends on $y_1$ (through $M,\varepsilon$); theorem statement
`∀ y₁ ≥ y₀s, ∃ X₀` (line 381) has the right order. `π(X) ≥ 0` (`Nat.cast_nonneg`)
is the only sign fact needed. **PASS.**

An independent finite-$T$ formulation + derivation (weaker $\delta$-clause,
$N=(2^{\lvert P\rvert})^2$ kept symbolic, $\varepsilon=\delta/(2N)$) was
also scratch-compiled end-to-end (definitions `splitFinPassDensityFour`,
`SectorSplitHypFour`, theorem
`FinPassHypFour_of_SectorSplitHypFour : SectorSplitHypFour k → FinPassHypFour k`);
key calc steps there: cast ℤ-identity to ℝ (`push_cast`), expand
$S(y_0)\pi=\sum\sum(-1)^e(c\cdot\pi)$ (`Finset.sum_mul`), error
$=|\sum\sum(-1)^e(\mathrm{level}-c\pi)|\le N\varepsilon\pi=\frac\delta2\pi$,
conclude by `abs_le.mp` + `linarith`. Either formulation may be kept;
do not mix the two $\delta$-clauses.

### 7.6 Recommended exact statement (minimal change to committed)

```lean
/-- **Complete-splitting density hypothesis** (S3-recommended weakening). -/
def SectorSplitHypFour' (k : ℤ) : Prop :=
  ∃ c : ℕ → ℕ → ℝ, (∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ c m n) ∧
  (∀ M : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
    ∀ m, 1 ≤ m → m ≤ M → ∀ n, 1 ≤ n → n ≤ M,
    |(levelCountFour k X m n : ℝ) - c m n * (Nat.primeCounting X : ℝ)| ≤
      ε * (Nat.primeCounting X : ℝ)) ∧
  (∃ δ : ℝ, 0 < δ ∧ ∀ Y : ℕ, ∃ y ≥ Y,
    δ ≤ ∑ S4 ∈ ((Finset.Icc 2 y).filter Nat.Prime).powerset,
    ∑ Sk ∈ ((Finset.Icc 2 y).filter Nat.Prime).powerset,
      (-1 : ℝ) ^ (S4.card + Sk.card) * c (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ))
```
Adaptations if adopted: in `finPass_lower_bound…` replace
`∀ y₁ ≥ y₀s` by choosing `y` from the weak clause at the needed bound;
in the package choose $Y=\max(y_{0u},\lceil 8C/\delta\rceil+1)$ and take
$y\ge Y$ (drop $y_{0s}$ from the max). Constants $\varepsilon$,
$\delta/2$, $\delta/8$ unchanged. If the strong $\delta$-clause is the
intended analytic input, keep the committed def and only make the
$c_{m,n}$ weakening (and optionally the $1\le m,n$ guards).

---

## 8. Recommended statements (summary for the lead file)

```lean
-- §2: radCondEquiv — committed statement, proof with prod_primes_dvd one-liner.
-- §3: prod_one_sub_eq_sum_powerset_nat {P : Finset ℕ} (a : ℕ → ℤ) :
--       (∏ ℓ ∈ P, (1 - a ℓ)) = ∑ S ∈ P.powerset, (-1:ℤ)^S.card * ∏ ℓ ∈ S, a ℓ
-- §4.2: prod_bad_indicator_eq, prod_one_sub_indicator_eq (helpers above).
theorem finPass_indicator_eq {k : ℤ} {X y₀ p : ℕ} (hp3 : 3 ≤ p) (hpX : p ≤ X) :
    (if p ∈ finPassFour k X y₀ then (1 : ℤ) else 0) =
    ∑ S4 ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
    ∑ Sk ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
      (-1 : ℤ) ^ (S4.card + Sk.card) *
      (if p.Prime ∧ (∏ ℓ ∈ S4, ℓ) ∣ (p - 1) / 2 ∧ (∏ ℓ ∈ Sk, ℓ) ∣ (p - 1) / 2 ∧
        (4 : ZMod p) ^ (((p - 1) / 2) / (∏ ℓ ∈ S4, ℓ)) = 1 ∧
        (k : ZMod p) ^ (((p - 1) / 2) / (∏ ℓ ∈ Sk, ℓ)) = 1 then (1 : ℤ) else 0)
theorem finPassCard_eq_sum_split {k : ℤ} (X y₀ : ℕ) :
    ((finPassFour k X y₀).card : ℤ) =
    ∑ S4 ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
    ∑ Sk ∈ ((Finset.Icc 2 y₀).filter Nat.Prime).powerset,
      (-1 : ℤ) ^ (S4.card + Sk.card) *
      (levelCountFour k X (∏ ℓ ∈ S4, ℓ) (∏ ℓ ∈ Sk, ℓ) : ℤ)
```
Both statements are exactly the committed ones (verified compiling);
the per-prime hypotheses `hp3`, `hpX` should not be dropped (§6).

---

## 9. Verification log (exact commands and outcomes)

Scratch files (temp, importing only `ProofGen.Erdos479.Phase42LargeTail`,
in namespace `ProofGen.Erdos479`):

- `phase43_s3_scratch.lean` — `radCondEquiv` (explicit-arg variant) +
  expansion Routes A and B + `#check`s of all names in §1.
  First run: `EXIT:1` (anonymous-constructor `⟨…⟩ |>.trans` parse error
  at the final `exact` — fixed with explicit `constructor` bullets;
  worth remembering: `⟨iff1, iff2⟩ |>.trans iff3` does not elaborate).
  Final: `lake env lean …scratch.lean` → **EXIT:0**.
- `phase43_s3_scratch2.lean` — exact committed signature for
  `radCondEquiv`, `prod_one_sub_eq_sum_powerset_nat`,
  `prod_bad_indicator_eq`, `prod_one_sub_indicator_eq`,
  `finPassFour_eq_filter_mem`, fixed `finPass_indicator_eq`,
  `finPassCard_eq_sum_split`. Errors hit and fixed en route:
  `simp [h, heq.mp h]` normalizing $\neg(\wedge)$ (→ `ite_eq_left/right`);
  `simp [hmem, h4, hk]` same issue (→ explicit 4-case `ite_eq_left/right`);
  `rw [finPassFour_eq_filter_mem]` rewriting the sum predicate too
  (→ `nth_rewrite 1`). Final: **EXIT:0** (only unreachable-`ring` linter,
  removed in scratch3).
- `phase43_s3_scratch3.lean` — scratch2 + `splitFinPassDensityFour`,
  finite-$T$ `SectorSplitHypFour`, `rad_pos_of_subset`,
  `FinPassHypFour_of_SectorSplitHypFour` (full $\varepsilon$-derivation).
  Final: `lake env lean …scratch3.lean` → **EXIT:0, no warnings/errors**.

Committed file:
- `lake env lean ProofGen/Erdos479/Phase43Split.lean` → **EXIT:0**,
  warnings: `if_pos`/`if_neg`/`if_true`/`if_false` deprecations
  (lines 211–300), unused simp arg `false_and` (274), unused-tactic
  linters (275), `ring_nf` info (275), flexible `simp at hj` (49).
- `lake build ProofGen.Erdos479.Phase43Split` → **EXIT:0**,
  `Build completed successfully (7823 jobs)` (mostly replayed cache;
  replay warnings from dependency files are pre-existing, plus the
  Phase43Split warnings above under the build linter set, incl.
  long-line 207–209). This is the module build, not a bare `lake build`.
- Axiom audit (temp copy + `#print axioms`, `lake env lean` EXIT:0):
  `radCondEquiv`, `prod_one_sub_eq_sum_powerset`, `finPass_indicator_eq`,
  `finPassCard_eq_sum_split`, `finPass_lower_bound_of_SectorSplitHypFour`,
  `SectorDensityHypFour_of_SectorChebUBHypFour` (committed file) and
  `finPassCard_eq_sum_split`, `FinPassHypFour_of_SectorSplitHypFour`
  (scratch3) each depend only on `[propext, Classical.choice, Quot.sound]`.
  No `sorryAx` or custom axioms anywhere.
- Grep of committed file for `sorry|admit|axiom|native_decide|ofReduceBool`:
  **no matches**.

S3 made no Lean edits; the only repository file created is this report.
