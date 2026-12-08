# Phase 19 (S1) — ABC Statement Design

**Scope.** Design only. No project Lean files were edited by S1. All Lean
below was compile-checked by piping it to `lake env lean --stdin`
(Lean/Mathlib v4.36.0, local checkout `.lake/packages/mathlib/`) on scratch
input with no repo writes; §7 is the exact verification log. This is **not**
a project `lake build`, and no project theorem is claimed proved here
(project rules, AGENTS §3). `$abc$` itself is assumed as an explicit `Prop`,
never proved or weakened.

**Inputs read first.** `research/phase18/PHASE18_ABC_FEASIBILITY.md` (S4,
in full), project `omegaFour`/`bigPrimeDivsFour`
(`ProofGen/Erdos479/Phase15HDBridge.lean:57-61`),
`omegaFour_eq_zero_iff_smooth` (`Phase15HDBridge.lean:457-474`),
`not_dvd_ordFour_of_gt` (`Phase15HDBridge.lean:444-452`),
`admissibleFourPrimes` (`ProofGen/Erdos479/Phase9PrimePairConstruction.lean:40-41`).

**Concurrent-work warning (read before adopting names).** At the time of
writing, an untracked sibling file `ProofGen/Erdos479/Phase19ABC.lean`
exists in the working tree (14502 bytes, mtime 2026-12-08 23:43), together
with sibling reports `PHASE19_THETA_API.md` (S4),
`PHASE19_RADICAL_PRIMORIAL.md` (S2), `PHASE19_ABC_PROOF.md` (S3),
`PHASE19_REDTEAM_ABC.md`. S1 did **not** build or audit that file; nothing
below asserts that it compiles. Its `AbcPow10` (lines 40–43, with
`open UniqueFactorizationMonoid` at line 36 so `radical` is unqualified) is
the same statement as §2.2 below modulo that notation, and it already
defines `radical_four_pow` (line 46) and `exists_primorial_le_exp`
(line 66, no primality hypothesis). **Dedupe decision for the lead:**
exactly one home for each name — see §2.4. S1's scratch names
`radical_four_pow` / `eventually_*` would collide with that file if pasted
into the same namespace.

## 0. Verdict up front

- **Chosen definitions (§2):** faithful full `AbcConjecture` (ℕ triples,
  real `rpow`, ∀ε>0) for fidelity, **and** integer-power `AbcPow10`
  (ε=1/10, ∃C₀:ℕ positive uniform in the triple) as the hypothesis of the
  main conditional theorem. This is exactly S4's recommendation
  (`PHASE18_ABC_FEASIBILITY.md:208-242`), now compile-checked (§3).
- **Radical (one choice):** `UniqueFactorizationMonoid.radical`
  (fully qualified). `Nat.radical` is not a definition — scratch probe
  `#check Nat.radical` fails with `Unknown constant Nat.radical`,
  exit 1 (§7); the `Nat.radical_*` lemmas are statements *about*
  `UniqueFactorizationMonoid.radical`. Justification and rejected
  alternatives: §2.3.
- **θ-bound extraction (task 3b): COMPILES.** From
  `Nat.tendsto_log_primorial_div_atTop` I extracted both the log form
  `∃ P₀, ∀ p ≥ P₀, Real.log (primorial p) ≤ (6/5)·p` and the requested
  prime-hypothesis exp form
  `∃ P₀, ∀ p, P₀ ≤ p → p.Prime → (primorial p : ℝ) ≤ Real.exp ((6/5)·p)`
  (primality is unused; the sibling `exists_primorial_le_exp` in
  `Phase19ABC.lean:66-87` states the same bound without it — adopt one).
  Nothing is missing from the API (§3.3).
- **Family bridges (task 3a): COMPILE, both signs.** A generic
  gcd-divided-triple lemma `abcPow10_div_gcd_bound` plus its
  positive/negative ℕ-family corollaries and ℤ corollaries
  (`exists_abcPow10_family_bound_int_pos/_neg`) are proved in scratch
  (§3.2–3.3): under the smoothness radical bound they yield the exact
  ℕ inequality the log contradiction consumes,
  `(4^p)^10 ≤ K^10 * (C₀ * (2 * K * primorial p)^11)` with `K = k.natAbs`.
  Evenness of `k` is never used (cf. S3 verdict,
  `PHASE19_ABC_PROOF.md:45-53`): the compiled lemmas assume only
  `0 < K` (and `K < 4^p` in the positive case, which holds eventually).
- **Riskiest remaining gap:** if the main theorem keeps hypothesis
  `AbcPow10` (recommended), the smoothness⇒radical-bound conversion in ℤ
  (S4 §4 step 2: `omegaFour_eq_zero_iff_smooth` output →
  `primeFactors ⊆ primesLE` → `rad ≤ primorial`) is the top remaining
  risk — all API names are located (§5, G1) but S1 did not compile that
  conversion (S2/S5 siblings compiled equivalents under other names;
  lead must pick one). If the lead instead requires hypothesizing the
  full `AbcConjecture`, the `rpow` bridge `AbcConjecture → AbcPow10`
  (S4 §3.4, uncompiled) overtakes it as riskiest (§5, G4).

## 1. What S4 recommended (extracted exactly)

Source: `research/phase18/PHASE18_ABC_FEASIBILITY.md`. S4's verdict
(lines 29–42): every non-$abc$ ingredient is in Mathlib; new work is
(a) stating $abc$, (b) the gcd-divided triple, (c) ℤ↔ℕ plumbing. Its
two recommended statements, verbatim:

**Full form (§3.1, lines 214–220)** — S4 noted the `def` itself was not
compiled there ("a plain `Prop` with no proof obligations", line 231):

```lean
/-- The abc conjecture, ℕ form. `^` with real exponent is `Real.rpow`. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)
```

**Specialized form (§3.2, lines 237–242)** — S4's recommended working
hypothesis (ε = 1/10, integer powers, margin
`10·log 4 − 66/5 ≈ 0.663` against the 6/5 θ-constant, S4 lines 244–252):

```lean
/-- The ε = 1/10 instance of abc in integer-power form. -/
def AbcPow10 : Prop :=
  ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ 10 ≤ C₀ * (UniqueFactorizationMonoid.radical (a * b * c)) ^ 11
```

S4's θ-extraction (§1.3, lines 95–104, `[COMPILED-SCRATCH]` there) is
reproduced and extended to the exp form in §3.3 below. S4 also located
(§1.4) that no Mathlib lemma gives `θ(x) ≤ c·x` with fixed
`c < log 4` elementarily (`theta_le_log4_mul_x` is borderline) — the PNT
route via `Nat.tendsto_log_primorial_div_atTop`
(`Mathlib/NumberTheory/LSeries/WeakPNT.lean:237-238`) is required.

## 2. Final proposed definitions

Namespace: `ProofGen.Erdos479` (project convention,
`Phase15HDBridge.lean:34`). Both definitions below are in the compiled
block (§3.1); the only edits from S4's text are docstring wording.

### 2.1 `AbcConjecture` (fidelity statement; not the working hypothesis)

```lean
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)
```

- Triples in `ℕ`, `0 < a`, `0 < b`, `a + b = c` (so `c > 0` is derived,
  not assumed), single coprimality `Nat.Coprime a b` (equivalent to
  pairwise coprime given `a + b = c`, and exactly what
  `Nat.coprime_div_gcd_div_gcd` supplies after gcd-division).
- `^ (1 + ε)` at `ℝ × ℝ` elaborates to `Real.rpow` (compiled, §3.1).
- `C : ℝ` quantified after `ε`, before the triples (uniform in the
  triple). No positivity side-condition on `C` is stated (as in S4);
  any use must first replace `C` by `max C 1` (bridge, §5 G4).

### 2.2 `AbcPow10` (working hypothesis of the main theorem)

```lean
def AbcPow10 : Prop :=
  ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ 10 ≤ C₀ * (UniqueFactorizationMonoid.radical (a * b * c)) ^ 11
```

Precisely: **ε = 1/10** (`(1+ε)·10 = 11` after raising the $abc$
inequality to the 10th power); **C quantified as `∃ C₀ : ℕ, 0 < C₀`
before ∀ triples** — one positive natural constant, uniform over all
coprime triples, no dependence on `a, b, c` or on `ε`. `ℕ` (not `ℝ`)
so the definition and its use need no `rpow` at all; downstream only
`Real.log_pow`/`Real.log_mul` on an integer inequality. `AbcPow10` is
strictly weaker than `AbcConjecture` (one ε-instance), so a theorem
conditional on `AbcPow10` assumes strictly less — the stronger
formalization result (S4 §3.3).

### 2.3 Radical: the one choice and why

**Chosen:** `UniqueFactorizationMonoid.radical` (fully qualified), the
definition at `Mathlib/RingTheory/Radical/Basic.lean:141-144`
(`(primeFactors a).prod id` in a normalization UFM); `#check` in scratch
gives `{M} [CommMonoidWithZero M] [NormalizationMonoid M]
[UniqueFactorizationMonoid M] → M → M`, instantiated at `ℕ`.

Rejected alternatives, with evidence:

- `Nat.radical` — **does not exist as a constant.** Probe:
  `#check Nat.radical` → error `Unknown constant Nat.radical`, exit 1
  (§7). The names `Nat.radical_eq_prod_primeFactors`,
  `Nat.radical_pos`, `Nat.radical_le_self_iff`, `Nat.radical_dvd_iff`
  (`Mathlib/RingTheory/Radical/NatInt.lean:50,53,69,78`) are lemmas
  *about* `UniqueFactorizationMonoid.radical` (file opens
  `UniqueFactorizationMonoid`); writing `Nat.radical` in a definition
  does not elaborate.
- A home-grown `radProd n := ∏ p ∈ n.primeFactors, p` — elaborates, but
  duplicates `Nat.radical_eq_prod_primeFactors` and forces unfolding
  at every use; every needed lemma (`radical_mul_dvd`,
  `radical_dvd_radical`, `radical_pos`, `radical_le_self_iff`) is
  stated for `UniqueFactorizationMonoid.radical`. Pure cost.
- `Int.radical` (codomain `ℤ`, `NatInt.lean:133`) — would force ℤ
  triples/inequalities into the $abc$ statement; the application is ℕ
  after the sign split. Rejected by S4 (§3.1) and concurred here.

Note on the sibling file: `Phase19ABC.lean:36` uses
`open UniqueFactorizationMonoid` and unqualified `radical`, which
denotes the same constant. Semantically identical; S1 recommends the
fully qualified form in the two definitions above so the statements
are robust to `open` scope and to clashes with e.g. `Ideal.radical`.

### 2.4 Naming / dedupe against the sibling file (lead decision)

| Name | S1 scratch (§3) | Sibling `Phase19ABC.lean` | Recommendation |
|---|---|---|---|
| `AbcPow10` | §2.2 | lines 40–43 (same stmt, unqualified `radical`) | Keep **one**; prefer FQ form (§2.3) |
| `AbcConjecture` | §2.1 (new) | absent | Add to whichever file survives |
| `radical_four_pow` | §3.2 (identical proof) | line 46 | **Collides** — keep only one copy |
| primorial exp bound | `eventually_primorial_le_exp` (with `p.Prime`) | `exists_primorial_le_exp` (line 66, no prime hyp) | Keep sibling's stronger form/name if that file is adopted |
| generic gcd bound | `abcPow10_div_gcd_bound` (new) | inline in main proof (lines 199–247) | Optional refactor; no collision |
| cast/family corollaries | `natAbs_four_pow_*`, `exists_abcPow10_family_bound_*` (new) | inline sign cases (lines 159–198) | Optional; no collision |

## 3. Compiled scratch Lean (verbatim)

**How to read this:** the block in §3.1 was piped to
`lake env lean --stdin` exactly as printed (PowerShell,
UTF-8-no-BOM encoding set explicitly — a plain pipe mangles `ε`/`₀`
to `?`) and exited 0 with no output and no `sorry` warning (§7).
Plain `import` lines are for standalone scratch only: project modules
use the `module` / `public import` header style
(`Phase15HDBridge.lean:1-9`), which the adopting file must use instead.
A second, whitespace-compacted run of the same block with ten
`#print axioms` lines appended produced only standard axioms (§7).

### 3.1 Definitions + θ-extraction (task 3b) + radical helper

```lean
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.RingTheory.Radical.NatInt

namespace ProofGen.Erdos479

/-- Full abc, ℕ-rpow form (fidelity statement). -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    (c : ℝ) ≤ C * ((UniqueFactorizationMonoid.radical (a * b * c) : ℕ) : ℝ) ^ (1 + ε)

/-- ε = 1/10 in integer-power form. -/
def AbcPow10 : Prop :=
  ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ a b c : ℕ,
    0 < a → 0 < b → a + b = c → Nat.Coprime a b →
    c ^ 10 ≤ C₀ * (UniqueFactorizationMonoid.radical (a * b * c)) ^ 11

theorem eventually_log_primorial_le : ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p →
    Real.log (primorial p) ≤ (6 / 5) * (p : ℝ) := by
  have h := Nat.tendsto_log_primorial_div_atTop.eventually_lt_const
    (show (1 : ℝ) < 6 / 5 by norm_num)
  obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp (h.and (Filter.eventually_gt_atTop 0))
  refine ⟨max P 1, fun p hp => ?_⟩
  obtain ⟨hdiv, hp0⟩ := hP p (le_trans (le_max_left P 1) hp)
  have hp0R : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp0
  exact ((div_lt_iff₀ hp0R).mp hdiv).le

theorem eventually_primorial_le_exp : ∃ P₀ : ℕ, ∀ p : ℕ, P₀ ≤ p → p.Prime →
    (primorial p : ℝ) ≤ Real.exp ((6 / 5) * (p : ℝ)) := by
  obtain ⟨P, hP⟩ := eventually_log_primorial_le
  refine ⟨P, fun p hp _ => ?_⟩
  have hpos : (0 : ℝ) < (primorial p : ℝ) := by exact_mod_cast primorial_pos p
  have hexp := Real.exp_le_exp.mpr (hP p hp)
  rwa [Real.exp_log hpos] at hexp

theorem radical_four_pow {p : ℕ} (hp : p ≠ 0) :
    UniqueFactorizationMonoid.radical ((4 : ℕ) ^ p) = 2 := by
  have h4 : (4 : ℕ) ^ p = 2 ^ (2 * p) := by
    rw [pow_mul]; norm_num
  rw [Nat.radical_eq_prod_primeFactors, h4,
    Nat.primeFactors_prime_pow (by omega) Nat.prime_two]
  simp
```

Notes: `primorial` is root-namespace (`Primorial.lean:37-40`), not
`Nat.primorial`. In `eventually_primorial_le_exp` the `p.Prime`
hypothesis is **unused** (bound holds for all large `p`) — included
only because task 3b asked for that shape; downstream the log form is
the one to consume (avoids an exp/log round-trip). `radical_four_pow`
needs `p ≠ 0` (at `p = 0`, `rad 1 = 1 ≠ 2`).

### 3.2 Generic gcd-divided bound (the engine of task 3a)

```lean
theorem abcPow10_div_gcd_bound {C₀ X Y : ℕ} (hX : 0 < X) (hY : 0 < Y)
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → Nat.Coprime a b →
      c ^ 10 ≤ C₀ * (UniqueFactorizationMonoid.radical (a * b * c)) ^ 11) :
    (X + Y) ^ 10 ≤ (Nat.gcd X Y) ^ 10 *
      (C₀ * (UniqueFactorizationMonoid.radical X * UniqueFactorizationMonoid.radical Y *
        UniqueFactorizationMonoid.radical (X + Y)) ^ 11) := by
  have hgpos : 0 < Nat.gcd X Y := Nat.gcd_pos_of_pos_left Y hX
  have hgX : Nat.gcd X Y ∣ X := Nat.gcd_dvd_left X Y
  have hgY : Nat.gcd X Y ∣ Y := Nat.gcd_dvd_right X Y
  have hgZ : Nat.gcd X Y ∣ (X + Y) := dvd_add hgX hgY
  have hX'pos : 0 < X / Nat.gcd X Y := Nat.div_pos (Nat.gcd_le_left Y hX) hgpos
  have hY'pos : 0 < Y / Nat.gcd X Y := Nat.div_pos (Nat.gcd_le_right X hY) hgpos
  have hcop : Nat.Coprime (X / Nat.gcd X Y) (Y / Nat.gcd X Y) :=
    Nat.coprime_div_gcd_div_gcd hgpos
  have hsum : X / Nat.gcd X Y + Y / Nat.gcd X Y = (X + Y) / Nat.gcd X Y :=
    (Nat.add_div_of_dvd_right hgX).symm
  have habcapp := habc (X / Nat.gcd X Y) (Y / Nat.gcd X Y) ((X + Y) / Nat.gcd X Y)
    hX'pos hY'pos hsum hcop
  have hxdiv : X / Nat.gcd X Y ∣ X :=
    ⟨Nat.gcd X Y, by rw [mul_comm]; exact (Nat.mul_div_cancel' hgX).symm⟩
  have hydiv : Y / Nat.gcd X Y ∣ Y :=
    ⟨Nat.gcd X Y, by rw [mul_comm]; exact (Nat.mul_div_cancel' hgY).symm⟩
  have hzdiv : (X + Y) / Nat.gcd X Y ∣ (X + Y) :=
    ⟨Nat.gcd X Y, by rw [mul_comm]; exact (Nat.mul_div_cancel' hgZ).symm⟩
  have hdvdX : UniqueFactorizationMonoid.radical (X / Nat.gcd X Y) ∣
      UniqueFactorizationMonoid.radical X :=
    UniqueFactorizationMonoid.radical_dvd_radical hxdiv (ne_of_gt hX)
  have hdvdY : UniqueFactorizationMonoid.radical (Y / Nat.gcd X Y) ∣
      UniqueFactorizationMonoid.radical Y :=
    UniqueFactorizationMonoid.radical_dvd_radical hydiv (ne_of_gt hY)
  have hdvdZ : UniqueFactorizationMonoid.radical ((X + Y) / Nat.gcd X Y) ∣
      UniqueFactorizationMonoid.radical (X + Y) :=
    UniqueFactorizationMonoid.radical_dvd_radical hzdiv (by positivity)
  have hrad_dvd : UniqueFactorizationMonoid.radical
        ((X / Nat.gcd X Y) * (Y / Nat.gcd X Y) * ((X + Y) / Nat.gcd X Y)) ∣
      UniqueFactorizationMonoid.radical X * UniqueFactorizationMonoid.radical Y *
        UniqueFactorizationMonoid.radical (X + Y) := by
    have hmul1 := UniqueFactorizationMonoid.radical_mul_dvd (a := X / Nat.gcd X Y)
      (b := Y / Nat.gcd X Y)
    have hmul2 := UniqueFactorizationMonoid.radical_mul_dvd
      (a := (X / Nat.gcd X Y) * (Y / Nat.gcd X Y)) (b := (X + Y) / Nat.gcd X Y)
    have hprod1 : UniqueFactorizationMonoid.radical
          ((X / Nat.gcd X Y) * (Y / Nat.gcd X Y)) *
          UniqueFactorizationMonoid.radical ((X + Y) / Nat.gcd X Y) ∣
        (UniqueFactorizationMonoid.radical (X / Nat.gcd X Y) *
          UniqueFactorizationMonoid.radical (Y / Nat.gcd X Y)) *
          UniqueFactorizationMonoid.radical ((X + Y) / Nat.gcd X Y) :=
      mul_dvd_mul hmul1 (dvd_refl _)
    have hprod2 : (UniqueFactorizationMonoid.radical (X / Nat.gcd X Y) *
          UniqueFactorizationMonoid.radical (Y / Nat.gcd X Y)) *
          UniqueFactorizationMonoid.radical ((X + Y) / Nat.gcd X Y) ∣
        (UniqueFactorizationMonoid.radical X * UniqueFactorizationMonoid.radical Y) *
          UniqueFactorizationMonoid.radical (X + Y) :=
      mul_dvd_mul (mul_dvd_mul hdvdX hdvdY) hdvdZ
    exact dvd_trans (dvd_trans hmul2 hprod1) hprod2
  have hrad_le : UniqueFactorizationMonoid.radical
        ((X / Nat.gcd X Y) * (Y / Nat.gcd X Y) * ((X + Y) / Nat.gcd X Y)) ≤
      UniqueFactorizationMonoid.radical X * UniqueFactorizationMonoid.radical Y *
        UniqueFactorizationMonoid.radical (X + Y) :=
    Nat.le_of_dvd (by positivity) hrad_dvd
  have hZeq : X + Y = Nat.gcd X Y * ((X + Y) / Nat.gcd X Y) :=
    (Nat.mul_div_cancel' hgZ).symm
  calc (X + Y) ^ 10 = (Nat.gcd X Y) ^ 10 * (((X + Y) / Nat.gcd X Y) ^ 10) := by
        conv_lhs => rw [hZeq]
        rw [mul_pow]
    _ ≤ (Nat.gcd X Y) ^ 10 * (C₀ * (UniqueFactorizationMonoid.radical
          ((X / Nat.gcd X Y) * (Y / Nat.gcd X Y) * ((X + Y) / Nat.gcd X Y))) ^ 11) :=
        Nat.mul_le_mul_left _ habcapp
    _ ≤ (Nat.gcd X Y) ^ 10 * (C₀ * (UniqueFactorizationMonoid.radical X *
          UniqueFactorizationMonoid.radical Y *
          UniqueFactorizationMonoid.radical (X + Y)) ^ 11) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad_le 11))
```

This packages S4 §4 steps 4–7 (`PHASE18_ABC_FEASIBILITY.md:340-376`) as
one reusable lemma for **any** unreduced triple: divide by
`g = gcd X Y`, apply the integer-power hypothesis to the coprime
divided triple, and bound the divided radical by
`rad X · rad Y · rad (X+Y)` via `radical_mul_dvd` (twice, unconditional
— no `IsRelPrime` needed) and `radical_dvd_radical`. The RHS
parenthesization `g^10 * (C₀ * (…)^11)` is chosen to match the calc
exactly; downstream log steps reassociate by `ring`/`linarith`.

### 3.3 Family bridges (task 3a): positive `k`, negative `k`, ℤ forms

```lean
theorem exists_abcPow10_family_bound_pos {K : ℕ} (hK : 0 < K) (habc : AbcPow10) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ p : ℕ, p ≠ 0 → K < 4 ^ p →
      UniqueFactorizationMonoid.radical (4 ^ p - K) ≤ primorial p →
      (4 ^ p) ^ 10 ≤ K ^ 10 * (C₀ * (2 * K * primorial p) ^ 11) := by
  obtain ⟨C₀, hC₀pos, habc'⟩ := habc
  refine ⟨C₀, hC₀pos, fun p hp hKlt hsmooth => ?_⟩
  have hXpos : 0 < 4 ^ p - K := by omega
  have hgen := abcPow10_div_gcd_bound (X := 4 ^ p - K) (Y := K) hXpos hK habc'
  rw [Nat.sub_add_cancel hKlt.le] at hgen
  have hradK : UniqueFactorizationMonoid.radical K ≤ K :=
    Nat.radical_le_self_iff.mpr (ne_of_gt hK)
  have hprodle : UniqueFactorizationMonoid.radical (4 ^ p - K) *
        UniqueFactorizationMonoid.radical K *
        UniqueFactorizationMonoid.radical (4 ^ p) ≤ 2 * K * primorial p := by
    calc UniqueFactorizationMonoid.radical (4 ^ p - K) *
          UniqueFactorizationMonoid.radical K *
          UniqueFactorizationMonoid.radical (4 ^ p)
        = UniqueFactorizationMonoid.radical (4 ^ p - K) *
          UniqueFactorizationMonoid.radical K * 2 := by rw [radical_four_pow hp]
      _ ≤ primorial p * K * 2 :=
          Nat.mul_le_mul (Nat.mul_le_mul hsmooth hradK) (le_refl 2)
      _ = 2 * K * primorial p := by ring
  have hgcdle : (Nat.gcd (4 ^ p - K) K) ^ 10 ≤ K ^ 10 :=
    Nat.pow_le_pow_left (Nat.gcd_le_right _ hK) 10
  exact le_trans hgen (Nat.mul_le_mul hgcdle
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprodle 11)))

theorem exists_abcPow10_family_bound_neg {K : ℕ} (hK : 0 < K) (habc : AbcPow10) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ p : ℕ, p ≠ 0 →
      UniqueFactorizationMonoid.radical (4 ^ p + K) ≤ primorial p →
      (4 ^ p) ^ 10 ≤ K ^ 10 * (C₀ * (2 * K * primorial p) ^ 11) := by
  obtain ⟨C₀, hC₀pos, habc'⟩ := habc
  refine ⟨C₀, hC₀pos, fun p hp hsmooth => ?_⟩
  have hXpos : 0 < 4 ^ p := by positivity
  have hgen := abcPow10_div_gcd_bound (X := 4 ^ p) (Y := K) hXpos hK habc'
  have hradK : UniqueFactorizationMonoid.radical K ≤ K :=
    Nat.radical_le_self_iff.mpr (ne_of_gt hK)
  have hprodle : UniqueFactorizationMonoid.radical (4 ^ p) *
        UniqueFactorizationMonoid.radical K *
        UniqueFactorizationMonoid.radical (4 ^ p + K) ≤ 2 * K * primorial p := by
    calc UniqueFactorizationMonoid.radical (4 ^ p) *
          UniqueFactorizationMonoid.radical K *
          UniqueFactorizationMonoid.radical (4 ^ p + K)
        = 2 * UniqueFactorizationMonoid.radical K *
          UniqueFactorizationMonoid.radical (4 ^ p + K) := by
          rw [radical_four_pow hp]
      _ ≤ 2 * K * primorial p :=
          Nat.mul_le_mul (Nat.mul_le_mul (le_refl 2) hradK) hsmooth
  have hgcdle : (Nat.gcd (4 ^ p) K) ^ 10 ≤ K ^ 10 :=
    Nat.pow_le_pow_left (Nat.gcd_le_right _ hK) 10
  have hle1 : (4 ^ p) ^ 10 ≤ (4 ^ p + K) ^ 10 :=
    Nat.pow_le_pow_left (Nat.le_add_right _ _) 10
  have hle2 : (4 ^ p + K) ^ 10 ≤ K ^ 10 * (C₀ * (2 * K * primorial p) ^ 11) :=
    le_trans hgen (Nat.mul_le_mul hgcdle
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hprodle 11)))
  exact le_trans hle1 hle2

theorem natAbs_four_pow_sub_of_nat {K p : ℕ} (h : K ≤ 4 ^ p) :
    ((4 : ℤ) ^ p - (K : ℤ)).natAbs = 4 ^ p - K := by
  have hcast : (4 : ℤ) ^ p - (K : ℤ) = ((4 ^ p - K : ℕ) : ℤ) := by
    rw [Nat.cast_sub h]
    push_cast
    ring
  rw [hcast, Int.natAbs_natCast]

theorem natAbs_four_pow_add_nat {K p : ℕ} :
    ((4 : ℤ) ^ p - (-(K : ℤ))).natAbs = 4 ^ p + K := by
  have hcast : (4 : ℤ) ^ p - (-(K : ℤ)) = ((4 ^ p + K : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hcast, Int.natAbs_natCast]

theorem exists_abcPow10_family_bound_int_pos {k : ℤ} (hk : 0 < k) (habc : AbcPow10) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ p : ℕ, p ≠ 0 → k.natAbs < 4 ^ p →
      UniqueFactorizationMonoid.radical (((4 : ℤ) ^ p - k).natAbs) ≤ primorial p →
      (4 ^ p) ^ 10 ≤ k.natAbs ^ 10 * (C₀ * (2 * k.natAbs * primorial p) ^ 11) := by
  have hK : 0 < k.natAbs := Int.natAbs_pos.mpr (ne_of_gt hk)
  obtain ⟨C₀, hC₀pos, hb⟩ := exists_abcPow10_family_bound_pos hK habc
  refine ⟨C₀, hC₀pos, fun p hp hlt hsmooth => ?_⟩
  have hkcast : ((k.natAbs : ℕ) : ℤ) = k := by rw [Int.natCast_natAbs, abs_of_pos hk]
  have hnat := natAbs_four_pow_sub_of_nat (K := k.natAbs) (p := p) hlt.le
  rw [hkcast] at hnat
  rw [hnat] at hsmooth
  exact hb p hp hlt hsmooth

theorem exists_abcPow10_family_bound_int_neg {k : ℤ} (hk : k < 0) (habc : AbcPow10) :
    ∃ C₀ : ℕ, 0 < C₀ ∧ ∀ p : ℕ, p ≠ 0 →
      UniqueFactorizationMonoid.radical (((4 : ℤ) ^ p - k).natAbs) ≤ primorial p →
      (4 ^ p) ^ 10 ≤ k.natAbs ^ 10 * (C₀ * (2 * k.natAbs * primorial p) ^ 11) := by
  have hK : 0 < k.natAbs := Int.natAbs_pos.mpr (ne_of_lt hk)
  obtain ⟨C₀, hC₀pos, hb⟩ := exists_abcPow10_family_bound_neg hK habc
  refine ⟨C₀, hC₀pos, fun p hp hsmooth => ?_⟩
  have hkcast : (-((k.natAbs : ℕ) : ℤ)) = k := by
    rw [Int.natCast_natAbs, abs_of_neg hk]
    simp
  have hnat := natAbs_four_pow_add_nat (K := k.natAbs) (p := p)
  rw [hkcast] at hnat
  rw [hnat] at hsmooth
  exact hb p hp hsmooth

end ProofGen.Erdos479
```

Design notes on the sign handling (task 3a's bracket):

- **Positive `k` (task's `(k, 4^p−k, 4^p)` triple):** with
  `K := k.natAbs`, instantiate the generic lemma at
  `(X, Y) = (4^p − K, K)` — the task's order permuted, harmless since
  `X + Y = Y + X` and the radical product is commutative. `X + Y = 4^p`
  is `Nat.sub_add_cancel` (needs `K ≤ 4^p`; strict `K < 4^p` is carried
  because `X > 0` is required — at `K = 4^p`, `X = 0` and $abc$ does not
  apply; downstream `p ≥ K + 1` excludes this, §5 G3). The smooth
  quantity is `rad (4^p − K)`, which the ℤ corollary identifies with
  `rad (((4:ℤ)^p − k).natAbs)` via `natAbs_four_pow_sub_of_nat`.
- **Negative `k` (flagged separately, as tasked):** instantiate at
  `(X, Y) = (4^p, K)`, `Z = 4^p + K` — no ℕ subtraction anywhere. The
  smooth quantity is `rad (4^p + K) = rad (((4:ℤ)^p − k).natAbs)` via
  `natAbs_four_pow_add_nat`. The conclusion is stated with `(4^p)^10`
  on the left (weakened from `(4^p + K)^10`) so both signs feed one
  downstream log argument with identical RHS shape.
- **"Even `k`":** no parity hypothesis appears. The compiled lemmas
  quantify over all `0 < K` (positive case: `0 < K < 4^p`). Parity never
  enters the gcd-division argument (S3 paper verdict concurs:
  `PHASE19_ABC_PROOF.md:45-53` — `g`'s only used properties are
  `g ∣ X`, `g ∣ Y`, `0 < g ≤ K`). If a downstream consumer has
  `Even K` available it instantiates directly; adding `Even` would
  weaken the lemmas for no reason.
- Both family lemmas return `∃ C₀, 0 < C₀ ∧ ∀ p …` with `C₀` obtained
  **once** from `AbcPow10`: downstream must destruct it once, before
  choosing `P₀` (which depends on `log C₀`), exactly as the
  `∃ C₀ ∧ ∀ p` shape enforces.

## 4. How the bridges plug into the target implication

Target (S4 §4, proposed theorem statement): from `AbcPow10`, fixed
`k ≠ 0`, `∃ P₀, ∀ p ≥ P₀, p ∈ admissibleFourPrimes k → 0 < omegaFour k p`.
Consumption map for the compiled pieces:

1. Destruct the ℤ family lemma (§3.3) once → uniform `C₀`.
2. `eventually_log_primorial_le` (§3.1) → `Pθ` with
   `log (primorial p) ≤ (6/5)·p` for `p ≥ Pθ` (the exp form is the same
   fact through `Real.exp_log`/`Real.exp_le_exp`; log form is consumed
   directly).
3. Assume `omegaFour k p = 0`; `omegaFour_eq_zero_iff_smooth`
   (`Phase15HDBridge.lean:457-459`, needs `p` admissible and
   `(4:ℤ)^p − k ≠ 0`) → every prime divisor `q` of `(4:ℤ)^p − k` has
   `q ≤ p` → (step 2 of S4 §4, §5 G1) `rad (((4:ℤ)^p−k).natAbs) ≤ primorial p`.
   This discharges the `hsmooth` hypothesis of the §3.3 corollaries.
   (Equivalently, direct route: a prime `q > p` dividing `4^p − k`
   lies in `bigPrimeDivsFour` since `q ∤ ordFour p` by the project
   lemma `not_dvd_ordFour_of_gt`, `Phase15HDBridge.lean:444-452` —
   the Phase 17 redundancy noted in the tasking. `omegaFour_eq_zero_iff_smooth`
   already packages this; S1 recommends consuming that lemma rather
   than reproving the membership argument.)
4. §3.3 gives `(4^p)^10 ≤ K^10 * (C₀ * (2·K·primorial p)^11)` in `ℕ`;
   take `Real.log` both sides (`Real.log_pow`, `Real.log_mul`,
   `Real.log_le_log`), insert `log (primorial p) ≤ (6/5)p`, get
   `p·δ ≤ A` with `δ = 10·log 4 − 66/5 > 0` and
   `A = log C₀ + 11·log 2 + 21·log K`; choose
   `P₀ > A/δ` (`exists_nat_gt`) for the contradiction (S4 §4 step 8).
   **Not compiled by S1** — see §5 G2. (The sibling
   `Phase19ABC.lean:248-294` contains an inline version; unverified by S1.)
5. Hence `omegaFour k p ≠ 0`, i.e. `0 < omegaFour k p`
   (`Nat.pos_of_ne_zero`).

Edge cases enforced by hypotheses (all downstream-dischargeable):
`k = 0` excluded (`hK : 0 < K` fails; statement is false at `k = 0`);
`K = 4^p` excluded in the positive case by `K < 4^p`;
`p = 0` excluded by `hp : p ≠ 0` (only `radical_four_pow` needs it;
admissible `p` are odd primes `> 2` anyway).

## 5. Remaining gaps (exact names searched)

Grep pools run by S1 on `.lake/packages/mathlib/Mathlib`:
`radical` (in `RingTheory/Radical/NatInt.lean`, `Basic.lean`);
`primorial_le|primorial_pos|primeFactors_primorial|theta_eq_log_primorial`
(in `NumberTheory/`); `tendsto_log_primorial|isEquivalent_log_primorial|theta_le|tendsto_theta|isEquivalent_theta`
(in all Mathlib); plus `#check` probes listed in §7. S4's §7 log
(`PHASE18_ABC_FEASIBILITY.md:463-494`) is incorporated where noted.

- **G1 — Smoothness ⇒ `rad ≤ primorial p` in ℤ (riskiest if
  `AbcPow10` is retained).** Names located: `Nat.mem_primeFactors`
  (`Data/Nat/PrimeFin.lean:42`), `Nat.mem_primesLE`
  (`NumberTheory/PrimeCounting.lean:162`), `primeFactors_primorial`
  (`Primorial.lean:46`), `Nat.radical_dvd_iff` (`NatInt.lean:78-80`),
  `Int.natAbs_dvd_natAbs` (S4 §4 step 2), `Nat.prime_of_mem_primeFactors`
  (S2 §1). No single Mathlib/project lemma packages
  "`omegaFour = 0` ⇒ `primeFactors (((4:ℤ)^p−k).natAbs) ⊆ primesLE p`";
  ~25 lines must be written (S4 estimate). S2 compiled a helper under
  the hypothesis `∀ q ∈ n.primeFactors, q ≤ p`
  (`PHASE19_RADICAL_PRIMORIAL.md` §3) and the sibling file has
  `radical_le_primorial_of_smooth` (`Phase19ABC.lean:55-62`); S1 did
  not compile either route. The ℤ-divisibility ↔ ℕ-`primeFactors`
  cast is the friction point.
- **G2 — Log contradiction + thresholds assembly (S4 §4 step 8).**
  Names located by S4: `Real.log_le_log`, `Real.log_pow`,
  `Real.log_mul`, `Real.log_div`, `Real.log_four_eq`
  (`Analysis/Complex/ExponentialBounds.lean:110`),
  `Real.log_two_gt_d9` (line 86), `exists_nat_gt`
  (`Algebra/Order/Archimedean/Defs.lean:76`; `#check`-verified by S1).
  `δ > 0` by `linarith` from `log_two_gt_d9` was located by S4 but
  **not** re-checked/compiled by S1. ~45–65 lines (S4 estimate).
- **G3 — Threshold facts.** `K < 4^p` eventually (`Nat.lt_two_pow_self`,
  `Nat.pow_le_pow_left` — latter `#check`-verified by S1; former
  S4-verified) and `(4:ℤ)^p − k ≠ 0` for `p ≥ K+1` (S4 §4 step 1).
  S1's cast lemmas (§3.3) make the latter a one-line corollary
  downstream (`natAbs > 0`), but S1 did not compile that corollary.
- **G4 — Bridge `AbcConjecture → AbcPow10` (optional; avoidable).**
  S4 §3.4 sketch (25–40 lines). Names `#check`-verified by S1:
  `Real.rpow_natCast : x^(↑n) = x^n`, `Real.rpow_mul : 0 ≤ x →
  x^(y*z) = (x^y)^z`, `exists_nat_gt`. Not compiled. Only needed if a
  downstream consumer insists on the full-strength hypothesis;
  recommendation stands: hypothesize `AbcPow10` (§2.2).
- **G5 — `WeakPNT` import weight.** `Nat.tendsto_log_primorial_div_atTop`
  lives in `Mathlib.NumberTheory.LSeries.WeakPNT` with a heavy
  transitive closure (S4 §1.4). S1's stdin runs importing it succeeded
  repeatedly (§7); residual risk is project `lake build` wall time.
  Mitigation: isolate the import in the one adopting module (the
  sibling file already imports it at `Phase19ABC.lean:4`).
- **G6 — Adoption mechanics.** Converting scratch `import`s to the
  project `module`/`public import` style, and resolving the §2.4 name
  collisions. Also: S1's block was verified in the `ProofGen.Erdos479`
  namespace but does not import project modules, so name resolution
  against `Phase15HDBridge` (e.g. `omegaFour`) was not tested in scratch.

Non-gaps (explicitly checked off): both definitions elaborate (§3.1);
θ/exp extraction compiles with prime hypothesis dropped or kept
(§3.1); `rad (4^p) = 2` compiles (§3.1); gcd-division +
radical-monotonicity + both sign families + ℤ casts compile (§3.2–3.3);
all ten scratch theorems depend only on standard axioms (§7).

## 6. Recommendation to the lead

Adopt §2.1/§2.2 as the canonical statements (fully qualified radical),
hypothesize `AbcPow10` in the main theorem, and write the `rpow`
bridge (G4) only if a consumer needs full `AbcConjecture`. Before
landing anything, resolve §2.4: if `Phase19ABC.lean` is the chosen
home, keep its `exists_primorial_le_exp`/`radical_four_pow` and treat
§3.2–3.3 as an optional refactor library (no name collisions there);
if it is discarded, §3 is paste-ready modulo the `module` header.
Either way the remaining uncompiled work is G1+G2+G3 (~100–150 lines);
S1's §3.2–3.3 removes S4's R1 (sign-case translation) from the critical
path — the cast identities and both ℤ family corollaries now compile.

## 7. Verification log (this design)

All runs: PowerShell, `$OutputEncoding` set to UTF-8-no-BOM (a default
pipe mangles `ε`/`₀`/`∀` to `?` and fails; with BOM the leading bytes
break `import`), command shape
`… | lake env lean --stdin`. No repo files written by these runs.

- **#check probes** (exit 0): `@UniqueFactorizationMonoid.radical`,
  `@Nat.radical_eq_prod_primeFactors`, `@Nat.radical_pos`,
  `@Nat.radical_le_self_iff`, `@Nat.tendsto_log_primorial_div_atTop`,
  `@primorial`, `@Nat.gcd_pos_of_pos_left`,
  `@Nat.coprime_div_gcd_div_gcd`, `@Nat.add_div_of_dvd_right`,
  `@Nat.gcd_le_left`, `@Nat.gcd_le_right`, `@Nat.gcd_dvd_left`,
  `@Nat.gcd_dvd_right`, `@Nat.div_pos`, `@...radical_mul_dvd`,
  `@...radical_dvd_radical`, `@Nat.primeFactors_prime_pow`,
  `@Real.exp_log`, `@Filter.Tendsto.eventually_lt_const`,
  `@Real.rpow_natCast`, `@Real.rpow_mul`, `@Nat.pow_le_pow_left`,
  `@Nat.mul_le_mul_left`, `@Real.exp_le_exp`, `@Nat.mul_div_cancel'`,
  `@mul_dvd_mul`, `@exists_nat_gt`, `@Int.natAbs_natCast`,
  `@Int.natCast_natAbs`, `@Nat.cast_sub`, `@Int.natAbs_pos`,
  `@abs_of_pos`, `@abs_of_neg`. Outputs matched the statements quoted
  in §§2–5 (e.g. `Nat.mul_le_mul_left (k) (h : n ≤ m) : k*n ≤ k*m`;
  `Real.exp_le_exp : exp x ≤ exp y ↔ x ≤ y`).
- **Main block (§3.1–3.3 as printed): exit 0, no output, no errors, no
  `sorry` warning.** (First attempt without the UTF-8-no-BOM setting
  failed only on mangled `ε`/`₀` characters.)
- **Axiom audit run** (same block, whitespace-compacted, docstrings
  stripped, ten `#print axioms` appended): exit 0. Results:
  `eventually_log_primorial_le`, `eventually_primorial_le_exp`,
  `radical_four_pow`, `abcPow10_div_gcd_bound`,
  `exists_abcPow10_family_bound_pos`, `exists_abcPow10_family_bound_neg`,
  `exists_abcPow10_family_bound_int_pos`,
  `exists_abcPow10_family_bound_int_neg` each depend only on
  `[propext, Classical.choice, Quot.sound]`;
  `natAbs_four_pow_sub_of_nat`, `natAbs_four_pow_add_nat` only on
  `[propext]`. No `sorryAx`, no custom axioms.
- **`Nat.radical` probe: exit 1 as expected** —
  `error(lean.unknownIdentifier): Unknown constant Nat.radical`
  (evidence for §2.3).
- **Cast-lemma precursor run** (`natAbs_four_pow_sub_of_nat`,
  `natAbs_four_pow_add_nat` standalone): exit 0; superseded by the
  combined runs above.
- **Discarded attempt (honesty note):** one intermediate axiom-audit
  run was botched by S1 (truncated statement containing a stray
  `sorry`, no `#print` output captured). It was discarded in full and
  rerun cleanly (the audit run above); no claim in this report rests
  on it, and the printed §3 block contains no `sorry`.
- **Greps:** §5 pools on `.lake/packages/mathlib/Mathlib`; project-wide
  grep for `AbcConjecture|AbcPow10|radical_four_pow|eventually_log_primorial|eventually_primorial_le_exp|abcPow10_div_gcd|natAbs_four_pow`
  in `ProofGen/` (hits only in the sibling `Phase19ABC.lean`, §2.4).
- **Not run:** `lake build` (design-only task; no project files
  edited). The sibling `Phase19ABC.lean` was read but **not** compiled
  by S1.
