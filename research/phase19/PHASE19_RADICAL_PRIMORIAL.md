# Phase 19 (S2) — Radical / Primorial Lemma Builder

**Scope.** Deliverable is this report only. No repo `.lean` files were written.
All Lean code below was verified by piping it to `lake env lean --stdin`
(Lean 4.36.0, see §5). This is **not** a project `lake build` and no project
theorem is claimed proved; the snippets are paste-ready helpers for the
conditional-$abc$ argument (smooth $N$ $\Rightarrow$ $\operatorname{rad}N\mid\prod_{q\le p}q$,
$\operatorname{rad}(4^p)=2$, $\operatorname{rad}(ab)\le\operatorname{rad}a\cdot\operatorname{rad}b$,
and $\log(\text{primorial }p)\le\frac65p$ eventually).

Audited against `.lake/packages/mathlib` (paths below are relative to it),
following the names audited in `research/phase18/PHASE18_ABC_FEASIBILITY.md`
§1–§2, independently re-checked here.

## 0. Verdict

| Piece needed | Status today |
|---|---|
| $\operatorname{rad} n \mid \text{primorial }p$ under $p$-smoothness | **compiles** (wrapper, §3 `radical_dvd_primorial_of_smooth`) |
| $\operatorname{rad} n \le \text{primorial }p$ under $p$-smoothness | **compiles** (§3 `radical_le_primorial_of_primeFactors_le`) |
| $\operatorname{rad}(4^p)=2$ ($p\ne0$), $\operatorname{rad}(2^m)\le2$ | **compiles** (§3) |
| $\operatorname{rad}(ab)\le\operatorname{rad}a\,\operatorname{rad}b$; $\operatorname{rad}(abc)\le\operatorname{rad}a\,\operatorname{rad}b\,\operatorname{rad}c$ | **compiles** (§3) |
| equality under coprimality | **compiles** (§3 `radical_mul_of_coprime`) |
| $\exists P_0,\forall p\ge P_0,\ \log(\text{primorial }p)\le\frac65p$ | **compiles** (§3 `eventually_log_primorial_le`) |
| $\exists P_0,\forall p\ge P_0,\ (\text{primorial }p:\mathbb R)\le e^{(6/5)p}$ | **compiles** (§3 `eventually_primorial_cast_le_exp`) |
| combined: smooth $n$ $\Rightarrow$ $(\operatorname{rad} n:\mathbb R)\le e^{(6/5)p}$ eventually | **compiles** (§3 `eventually_radical_cast_le_exp_of_smooth`) |

Missing *direct* Mathlib lemmas are listed precisely in §4; every one is
supplied by a short wrapper in §3, so none of them blocks the $abc$ argument.

## 1. Radical API — exact names

**Name trap.** There is no `Nat.radical` definition (`#check @Nat.radical`
fails with `Unknown constant Nat.radical`, §5). The radical is
`UniqueFactorizationMonoid.radical`, and the $\mathbb N$ lemmas named
`Nat.radical_*` are statements about it. Write it fully qualified.

| Name | Exact statement | Location |
|---|---|---|
| `UniqueFactorizationMonoid.radical` | `(primeFactors a).prod id`, in a UFM (`namespace` at :44) | `Mathlib/RingTheory/Radical/Basic.lean:141-144` |
| `Nat.radical_eq_prod_primeFactors` | `radical n = ∏ p ∈ n.primeFactors, p` | `Mathlib/RingTheory/Radical/NatInt.lean:50` |
| `Nat.radical_pos` | `0 < radical n` (all $n$) | `NatInt.lean:53` |
| `Nat.radical_le_self_iff` | `radical n ≤ n ↔ n ≠ 0` | `NatInt.lean:69` |
| `Nat.radical_dvd_iff` | `k ≠ 0 → (radical n ∣ k ↔ n.primeFactors ⊆ k.primeFactors)` | `NatInt.lean:78-80` |
| `UniqueFactorizationMonoid.radical_mul` | `IsRelPrime a b → radical (a*b) = radical a * radical b` | `Radical/Basic.lean:317-320` |
| `UniqueFactorizationMonoid.radical_mul_dvd` | `radical (a*b) ∣ radical a * radical b` (unconditional) | `Radical/Basic.lean:333` |
| `UniqueFactorizationMonoid.radical_pow` | `n ≠ 0 → radical (a^n) = radical a` | `Radical/Basic.lean:169` |
| `Nat.coprime_iff_isRelPrime` | `m.Coprime n ↔ IsRelPrime m n` | `Mathlib/Data/Nat/GCD/Basic.lean:235` |
| `Nat.mem_primeFactors` | `p ∈ n.primeFactors ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0` | `Mathlib/Data/Nat/PrimeFin.lean:42` |
| `Nat.prime_of_mem_primeFactors` / `Nat.dvd_of_mem_primeFactors` | projections of the above | `PrimeFin.lean:65` / `:66` |
| `Nat.primeFactors_prime_pow` | `k ≠ 0 → Nat.Prime p → (p^k).primeFactors = {p}` (argument is `Nat.Prime`, confirmed by `#check`) | `PrimeFin.lean:133-134` |
| `Nat.mem_primesLE` | `p ∈ primesLE n ↔ p ≤ n ∧ p.Prime` | `Mathlib/NumberTheory/PrimeCounting.lean:162` |

## 2. Primorial / PNT API — exact names

| Name | Exact statement | Location |
|---|---|---|
| `primorial` | `∏ p ∈ range (n+1) with p.Prime, p` — **root namespace**, not `Nat.primorial` | `Mathlib/NumberTheory/Primorial.lean:37-40` |
| `primeFactors_primorial` | `(primorial n).primeFactors = primesLE n` | `Primorial.lean:46` |
| `primorial_pos` / `primorial_ne_zero` | `0 < primorial n` / `primorial n ≠ 0` | `Primorial.lean:56` / `:59` |
| `primorial_le_four_pow` | `primorial n ≤ 4^n` (elementary; gives only $\log\text{primorial}\,p\le(\log4)p$, no margin) | `Primorial.lean:142` |
| `Chebyshev.theta_eq_log_primorial` | `θ x = log (primorial ⌊x⌋₊)` (optional route) | `Mathlib/NumberTheory/Chebyshev.lean:183` |
| `Chebyshev.tendsto_theta_div_atTop` | `Tendsto (fun x ↦ θ x / x) atTop (𝓝 1)` | `Mathlib/NumberTheory/LSeries/WeakPNT.lean:96` |
| `Nat.tendsto_log_primorial_div_atTop` | `Tendsto (fun n ↦ Real.log (primorial n) / n) atTop (𝓝 1)` | `WeakPNT.lean:236-240` (`namespace Nat` :140) |
| `Nat.isEquivalent_log_primorial_id` | `(fun n ↦ Real.log (primorial n)) ~[atTop] (↑·)` | `WeakPNT.lean:242-246` |
| `Filter.Tendsto.eventually_lt_const` | `v < u → Tendsto f l (𝓝 v) → ∀ᶠ a in l, f a < u` | `Mathlib/Topology/Order/OrderClosed.lean:236` (`@[to_dual]`, `#check`-verified) |

The $\mathbb N$-form `Nat.tendsto_log_primorial_div_atTop` is the right route:
it avoids the floor in `theta_eq_log_primorial`. Extraction to
$\log(\text{primorial }p)\le\frac65p$ uses `eventually_lt_const` at $6/5$ plus
`Filter.eventually_atTop`, `Filter.eventually_gt_atTop`, `div_lt_iff₀` (§3).

## 3. Compiling Lean snippet (stdin-verified, paste-ready)

Exactly the code piped to `lake env lean --stdin` in §5 (the trailing
`#print axioms` lines are audit commands and can be dropped downstream).
It is one self-contained block: if pasted into a project file, keep the
three imports together (the `WeakPNT` import is the heavy one).

```lean
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.NumberTheory.Primorial

theorem radical_two_pow_eq_two {m : ℕ} (hm : m ≠ 0) :
    UniqueFactorizationMonoid.radical ((2 : ℕ) ^ m) = 2 := by
  rw [Nat.radical_eq_prod_primeFactors,
    Nat.primeFactors_prime_pow hm Nat.prime_two]
  simp

theorem radical_two_pow_le_two {m : ℕ} :
    UniqueFactorizationMonoid.radical ((2 : ℕ) ^ m) ≤ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · rw [radical_two_pow_eq_two hm]

theorem radical_four_pow_eq_two {p : ℕ} (hp : p ≠ 0) :
    UniqueFactorizationMonoid.radical ((4 : ℕ) ^ p) = 2 := by
  have h4 : (4 : ℕ) ^ p = 2 ^ (2 * p) := by
    rw [pow_mul]
    norm_num
  rw [h4]
  exact radical_two_pow_eq_two (by simp [hp])

theorem radical_le_self {n : ℕ} (hn : n ≠ 0) :
    UniqueFactorizationMonoid.radical n ≤ n :=
  Nat.radical_le_self_iff.mpr hn

theorem radical_dvd_primorial_of_primeFactors_le {n p : ℕ}
    (h : ∀ q ∈ n.primeFactors, q ≤ p) :
    UniqueFactorizationMonoid.radical n ∣ primorial p := by
  rw [Nat.radical_dvd_iff (primorial_ne_zero p), primeFactors_primorial]
  intro q hq
  rw [Nat.mem_primesLE]
  exact ⟨h q hq, Nat.prime_of_mem_primeFactors hq⟩

theorem radical_le_primorial_of_primeFactors_le {n p : ℕ}
    (h : ∀ q ∈ n.primeFactors, q ≤ p) :
    UniqueFactorizationMonoid.radical n ≤ primorial p :=
  Nat.le_of_dvd (primorial_pos p) (radical_dvd_primorial_of_primeFactors_le h)

theorem radical_dvd_primorial_of_subset {n p : ℕ}
    (h : n.primeFactors ⊆ Nat.primesLE p) :
    UniqueFactorizationMonoid.radical n ∣ primorial p := by
  rw [Nat.radical_dvd_iff (primorial_ne_zero p), primeFactors_primorial]
  exact h

theorem radical_dvd_primorial_of_smooth {n p : ℕ}
    (h : ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) :
    UniqueFactorizationMonoid.radical n ∣ primorial p := by
  apply radical_dvd_primorial_of_primeFactors_le
  intro q hq
  exact h q (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)

theorem radical_mul_le {a b : ℕ} :
    UniqueFactorizationMonoid.radical (a * b) ≤
      UniqueFactorizationMonoid.radical a * UniqueFactorizationMonoid.radical b :=
  Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos a) (Nat.radical_pos b))
    UniqueFactorizationMonoid.radical_mul_dvd

theorem radical_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    UniqueFactorizationMonoid.radical (a * b) =
      UniqueFactorizationMonoid.radical a * UniqueFactorizationMonoid.radical b :=
  UniqueFactorizationMonoid.radical_mul (Nat.coprime_iff_isRelPrime.mp h)

theorem radical_mul_mul_le {a b c : ℕ} :
    UniqueFactorizationMonoid.radical (a * b * c) ≤
      UniqueFactorizationMonoid.radical a * UniqueFactorizationMonoid.radical b *
        UniqueFactorizationMonoid.radical c := by
  calc UniqueFactorizationMonoid.radical (a * b * c)
      ≤ UniqueFactorizationMonoid.radical (a * b) * UniqueFactorizationMonoid.radical c :=
        radical_mul_le
    _ ≤ (UniqueFactorizationMonoid.radical a * UniqueFactorizationMonoid.radical b) *
          UniqueFactorizationMonoid.radical c :=
        Nat.mul_le_mul_right _ radical_mul_le

theorem eventually_log_primorial_le :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → Real.log (primorial p) ≤ (6 / 5) * (p : ℝ) := by
  have h := Nat.tendsto_log_primorial_div_atTop.eventually_lt_const
    (show (1 : ℝ) < 6 / 5 by norm_num)
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp (h.and (Filter.eventually_gt_atTop 0))
  refine ⟨max P 1, fun p hp => ?_⟩
  obtain ⟨hdiv, hp0⟩ := hP p (le_trans (le_max_left P 1) hp)
  have hp0R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  exact ((div_lt_iff₀ hp0R).mp hdiv).le

theorem primorial_cast_le_exp_of_log_le {p : ℕ}
    (hlog : Real.log (primorial p) ≤ (6 / 5) * (p : ℝ)) :
    ((primorial p : ℕ) : ℝ) ≤ Real.exp ((6 / 5) * (p : ℝ)) := by
  have hpos : (0 : ℝ) < ((primorial p : ℕ) : ℝ) := by
    exact_mod_cast primorial_pos p
  calc ((primorial p : ℕ) : ℝ) = Real.exp (Real.log ((primorial p : ℕ) : ℝ)) :=
        (Real.exp_log hpos).symm
    _ ≤ Real.exp ((6 / 5) * (p : ℝ)) := Real.exp_monotone hlog

theorem eventually_primorial_cast_le_exp :
    ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
      ((primorial p : ℕ) : ℝ) ≤ Real.exp ((6 / 5) * (p : ℝ)) := by
  obtain ⟨P₀, hP₀⟩ := eventually_log_primorial_le
  exact ⟨P₀, fun p hp => primorial_cast_le_exp_of_log_le (hP₀ p hp)⟩

theorem eventually_radical_cast_le_exp_of_smooth :
    ∃ P₀ : ℕ, ∀ p n : ℕ, P₀ ≤ p →
      (∀ q : ℕ, q.Prime → q ∣ n → q ≤ p) →
      ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) ≤
        Real.exp ((6 / 5) * (p : ℝ)) := by
  obtain ⟨P₀, hP₀⟩ := eventually_log_primorial_le
  refine ⟨P₀, fun p n hp hsmooth => ?_⟩
  have hdvd := radical_dvd_primorial_of_smooth hsmooth
  have hle : UniqueFactorizationMonoid.radical n ≤ primorial p :=
    Nat.le_of_dvd (primorial_pos p) hdvd
  calc ((UniqueFactorizationMonoid.radical n : ℕ) : ℝ) ≤ ((primorial p : ℕ) : ℝ) := by
        exact_mod_cast hle
    _ ≤ Real.exp ((6 / 5) * (p : ℝ)) :=
        primorial_cast_le_exp_of_log_le (hP₀ p hp)

#print axioms radical_dvd_primorial_of_smooth
#print axioms radical_four_pow_eq_two
#print axioms eventually_log_primorial_le
#print axioms eventually_radical_cast_le_exp_of_smooth
```

Interface notes for the $abc$ step:

- `radical_dvd_primorial_of_smooth` takes smoothness in the form
  `∀ q, q.Prime → q ∣ n → q ≤ p`. No `n ≠ 0` hypothesis is needed: membership
  in `n.primeFactors` already encodes primality/divisibility
  (`Nat.mem_primeFactors`, `PrimeFin.lean:42`), and for $n=0$ the statement is
  vacuous-true since $\operatorname{rad}0=1$. (Supplying an extra `hn : n ≠ 0`
  downstream is harmless; it is simply not an argument of this lemma.)
- `radical_four_pow_eq_two` needs `p ≠ 0` (at $p=0$, $\operatorname{rad}1=1$);
  `radical_two_pow_le_two` is the unconditional $\le2$ variant.
- `radical_mul_mul_le` needs **no** coprimality for the bound (it is the
  $\le$-form of `radical_mul_dvd`); use `radical_mul_of_coprime` only where
  exact equality is required.
- `radical_le_self` is the $K$-term bound $\operatorname{rad}K\le K$ ($K\ne0$).

## 4. Missing direct lemmas (precise)

None of the following exists in the audited Mathlib (grep/read as in §5);
each is supplied by a compiling wrapper in §3, so each is a naming gap, not
a mathematical gap:

1. **`Nat.radical` as a definition** — does not exist (`Unknown constant`).
   Use `UniqueFactorizationMonoid.radical` (`Radical/Basic.lean:143`).
2. **$\mathbb N$ inequality `radical (a*b) ≤ radical a * radical b`** — Mathlib
   has only the divisibility form `UniqueFactorizationMonoid.radical_mul_dvd`
   (`Radical/Basic.lean:333`). Wrapper: `radical_mul_le` (via `Nat.le_of_dvd`
   + `Nat.radical_pos`).
3. **$\mathbb N$ coprime equality `radical (a*b) = …` under `Nat.Coprime`** —
   Mathlib has only the general `IsRelPrime` form
   `UniqueFactorizationMonoid.radical_mul` (`Radical/Basic.lean:317`).
   Wrapper: `radical_mul_of_coprime` via `Nat.coprime_iff_isRelPrime`
   (`Data/Nat/GCD/Basic.lean:235`).
4. **Specialized `radical (2^m) = 2` / `radical (4^p) = 2`** — no such named
   lemmas; they follow from `Nat.primeFactors_prime_pow`
   (`PrimeFin.lean:133`, `Nat.Prime` argument) + `Nat.radical_eq_prod_primeFactors`
   (`NatInt.lean:50`). Wrappers: `radical_two_pow_eq_two`,
   `radical_four_pow_eq_two`, `radical_two_pow_le_two` (all §3). Note the
   $p\ne0$ side condition is essential for the equalities.
5. **`radical n ≤ primorial p` under smoothness** — no Mathlib lemma
   (`primorial` does not occur in `Mathlib/RingTheory/Radical/` at all).
   Wrapper: `radical_dvd_primorial_of_smooth` /
   `radical_le_primorial_of_primeFactors_le`, via `Nat.radical_dvd_iff`
   (`NatInt.lean:78`) + `primeFactors_primorial` (`Primorial.lean:46`) +
   `Nat.mem_primesLE` (`PrimeCounting.lean:162`).
6. **Explicit eventual bound $\log(\text{primorial }p)\le\frac65p$ (or any
   constant $<\log4$)** — absent; Mathlib gives only the asymptotic
   `Nat.tendsto_log_primorial_div_atTop` / `Nat.isEquivalent_log_primorial_id`
   (`WeakPNT.lean:237` / `:243`). The elementary `primorial_le_four_pow`
   (`Primorial.lean:142`) has constant $\log4$ itself and leaves no margin.
   Wrapper: `eventually_log_primorial_le` (§3); any constant in
   $(1,\log4)$ works by the same proof.
7. **$\mathbb N$-valued `primorial p ≤ exp ((6/5) p)`** — there is no $\mathbb N$
   exponential here; the statement must be cast to $\mathbb R$
   (`eventually_primorial_cast_le_exp`, §3, via `Real.exp_log` +
   `Real.exp_monotone`). Downstream, prefer consuming the log form and
   taking logs of the integer $abc$ inequality, as in Phase 18 §4 step 8.

## 5. Verification log

All runs: PowerShell, code in a here-string piped to `lake env lean --stdin`
from the repo root; Lean `4.36.0` (`lake env lean --version`, exit 0).
Windows encoding note: the default PowerShell pipe mangles `ℕ`/`≠`/`≤`
(parse errors at `}`); prefixing
`$OutputEncoding = New-Object System.Text.UTF8Encoding $false` (no BOM;
`[System.Text.Encoding]::UTF8` emits a BOM that Lean rejects at 1:0) fixes
the pipe. No `.lean` file was created in the repo.

- `#check` audit of `UniqueFactorizationMonoid.radical`, `Nat.radical_dvd_iff`,
  `Nat.radical_pos`, `Nat.radical_le_self_iff`,
  `UniqueFactorizationMonoid.radical_mul`, `.radical_mul_dvd`, `.radical_pow`,
  `Nat.primeFactors_prime_pow` (output: `k ≠ 0 → Nat.Prime p → …`),
  `Nat.mem_primesLE`, `Nat.mem_primeFactors`, `primeFactors_primorial`,
  `primorial_pos/ne_zero`: **exit 0**.
- `#check @Nat.radical`: **exit 1**, `Unknown constant Nat.radical` (evidence
  for §4.1).
- Radical helpers only (imports `Radical.NatInt` + `Primorial`): **exit 0**,
  no errors/warnings. (One intermediate failure, since fixed and *not* in
  §3: `mul_le_mul_right'` is unknown in this Mathlib; `Nat.mul_le_mul_right`
  is the correct name.)
- Primorial helpers only (imports `WeakPNT` + `Primorial`):
  `eventually_log_primorial_le`, `primorial_cast_le_exp_of_log_le`,
  `eventually_primorial_cast_le_exp`: **exit 0**.
- **Final combined block exactly as in §3** (all three imports, all theorems,
  plus the four `#print axioms`): **exit 0**, output only:
  `'radical_dvd_primorial_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]`,
  and identically for `radical_four_pow_eq_two`,
  `eventually_log_primorial_le`, `eventually_radical_cast_le_exp_of_smooth`.
  No `sorryAx` or nonstandard axioms.
- Greps/reads: `radical` in `Mathlib/RingTheory/Radical/` (whole `Basic.lean`
  ranges 38–52, 135–364; `NatInt.lean` whole), `primorial` in
  `Mathlib/RingTheory/Radical/` (no matches), `tendsto_log_primorial` /
  `isEquivalent_log_primorial` / `primorial` in `Mathlib/NumberTheory/`
  (`WeakPNT.lean:80-248` namespaces, `:236-246` statements; `Primorial.lean`
  whole; `PrimeCounting.lean:155-189`; `PrimeFin.lean:35-136`;
  `Data/Nat/GCD/Basic.lean:225-249`; `Topology/Order/OrderClosed.lean:236`).
- `research/phase18/PHASE18_ABC_FEASIBILITY.md` was read first (§1–§2 names
  re-verified independently above; §1.3/§2.3 snippets superseded by §3 here,
  which adds the `exp` forms, the combined smooth$\Rightarrow$exp corollary,
  the triple-product bound, and the coprime-equality wrapper).
