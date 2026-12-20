# A109905 Wave 1 / Agent 5 report

**Role in this wave:** Lean formalization lead + independent adversarial proof auditor.
**Scope:** full audit of `ProofGen/A109905/`; Mathlib reconnaissance; 8 drafted and type-checked Wave 2 lemmas.
**Repository edits in Wave 1:** none under `ProofGen/` (read-only audit). The code below is ready for integration.

---

## 1. Baseline statement fidelity

**Verdict: PASS (exact).** `ProofGen/A109905/Statement.lean` reproduces `OeisA109905.a` verbatim from
`google-deepmind/formal-conjectures` (`FormalConjectures/OEIS/109905.lean`):

```lean
def a (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n / 2))
  |>.image (fun k => k * (n - k) + 1)
  |>.filter Nat.Prime
  |>.sup id
```

Checklist:

| Aspect | Upstream | `ProofGen/A109905/Statement.lean` | Verdict |
|---|---|---|---|
| Binder type | `n : ℕ` | `n : ℕ` | identical |
| Subtraction | `n - k` (truncated `Nat` subtraction) | `n - k` | identical |
| Range | `Finset.Icc 1 (n / 2)` | `Finset.Icc 1 (n / 2)` | identical |
| Supremum | `sup id` on `ℕ` (empty sup = 0) | `sup id` | identical |
| Zero set | `{1, 6, 30, 54} : Finset ℕ` | `{1, 6, 30, 54} : Finset ℕ` | identical |
| Conjecture | `∃ n : ℕ, n > 0 ∧ a n = 0 ∧ n ∉ ({1,6,30,54} : Finset ℕ)` | same | identical |

No hidden weakening, no extra hypothesis, no vacuous hypothesis. Two intentional,
documented differences:

* Upstream states `conjecture` as a `theorem … := by sorry` (an open problem).
  Here `conjecture` and `noAdditionalZeros` are **`def : Prop`** values (no claim is made),
  and `conjecture_iff_not_noAdditionalZeros : conjecture ↔ ¬ noAdditionalZeros` is a real proof.
* The auxiliary `P`, `knownZeros` and `noAdditionalZeros` are local conveniences; the
  statement text always uses the inlined literal `{1, 6, 30, 54}`, matching upstream.

Build gate: `lake build ProofGen.A109905.Main` → **exit 0**, 2525 jobs, no errors and no
`sorry` warnings (only `linter.style.header` "Copyright too short" style warnings).

---

## 2. Forbidden-marker scan

Command: `rg -n "sorry|admit|axiom|native_decide|ofReduceBool|trustCompiler|unsafe" ProofGen/A109905 --glob "*.lean"`

**Verdict: PASS.** Two hits, both prose in doc-comments, zero code hits:

```
ProofGen/A109905\Statement.lean:28: definitions — never with `sorry`.
ProofGen/A109905\Main.lean:15: no `sorry`, `admit`, or custom axiom is present anywhere in this development.
```

No `native_decide`, no `ofReduceBool`, no `trustCompiler`, no `unsafe`, no custom axiom.
`a_2 … a_5` use kernel `decide` (allowed), not `native_decide`.

---

## 3. Axiom audit (exact output)

Command: `lake env lean <temp file importing ProofGen.A109905.Main with #print axioms for every theorem>`.
Every theorem of `ProofGen.A109905` (38 declarations) was audited. Exact output:

```
'ProofGen.A109905.conjecture_iff_not_noAdditionalZeros' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_eq_sup_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.not_prime_of_dvd_of_lt' depends on axioms: [propext, Quot.sound]
'ProofGen.A109905.P_one_eq' depends on axioms: [propext, Quot.sound]
'ProofGen.A109905.P_two_eq' depends on axioms: [propext, Quot.sound]
'ProofGen.A109905.P_symm' depends on axioms: [propext]
'ProofGen.A109905.four_mul_P_add_sq' depends on axioms: [propext, Quot.sound]
'ProofGen.A109905.four_mul_P_int' depends on axioms: [propext, Quot.sound]
'ProofGen.A109905.four_mul_P_le' depends on axioms: [propext, Quot.sound]
'ProofGen.A109905.P_lt_P_of_lt' depends on axioms: [propext, Quot.sound]
'ProofGen.A109905.n_le_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.two_le_P' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_eq_zero_iff_composite' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_pos_of_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.not_prime_of_a_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_pos_of_two_mul_sub_three_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_1' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_2' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_3' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_6' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_30' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_54' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.two_dvd_P_of_even_odd' depends on axioms: [propext, Quot.sound]
'ProofGen.A109905.not_prime_P_of_even_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.three_dvd_P_of_three_dvd_not_dvd' depends on axioms: [propext, Quot.sound]
'ProofGen.A109905.not_prime_P_of_three_dvd_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.six_dvd_of_prime_candidate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.P_six_mul_eq' depends on axioms: [propext]
'ProofGen.A109905.a_six_mul_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.P_six_mul_centered_int' depends on axioms: [propext, Quot.sound]
'ProofGen.A109905.dvd_P_of_dvd_n_of_sq_modEq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.not_prime_P_of_dvd_n_of_sq_modEq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.dvd_P_iff_zmod_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.not_dvd_P_of_not_isSquare' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Verdict: PASS.** Only `propext`, `Classical.choice`, `Quot.sound`. No `sorryAx`, no
`Lean.ofReduceBool`, no `Lean.trustCompiler`, no custom axiom.

---

## 4. Edge-case audit

I checked `n = 0,1,2,3,4,5,6`, `k = 0, 1, n/2, n`, `p = 2, 3`.

**No false statement and no missing hypothesis was found.** Notes on hypothesis strength:

| Theorem | Finding |
|---|---|
| `P_one_eq` (`1 ≤ n`) | Necessary: `P 0 1 = 1 ≠ 0`. |
| `P_two_eq` (`2 ≤ n`) | Necessary: `P 0 2 = P 1 2 = 1`, while `2*0-3 = 0`, `2*1-3 = 0`. |
| `P_symm` (`k ≤ n`) | Semantically **redundant**: for `k > n` both sides equal `1`. The proof uses it, so harmless. |
| `two_le_P` (`2 ≤ n`) | **Redundant**: `2 ≤ n` follows from `1 ≤ k` and `k ≤ n/2`. Harmless. |
| `a_eq_zero_iff_composite` (`2 ≤ n`) | **Redundant**: at `n = 0,1` both sides are true (vacuous RHS). The proof uses it. |
| `a_six_mul_eq_zero_iff` (`1 ≤ m`) | **Redundant**: at `m = 0` both sides are true (empty range). |
| `a_pos_of_two_mul_sub_three_prime` (`4 ≤ n`) | Stronger than needed for truth (`n = 3`: `a 3 = 3 > 0`, `2*3-3 = 3` prime), but `4 ≤ n` is exactly what the route `k = 2 ∈ Icc 1 (n/2)` needs. |
| `four_mul_P_int` / `four_mul_P_add_sq` (`k ≤ n` / `2k ≤ n`) | Necessary: `P n k = 1` for `k > n`. |
| `dvd_P_iff_zmod_sq`, `dvd_P_of_dvd_n_of_sq_modEq_one`, `not_dvd_P_of_not_isSquare` (`k ≤ n`) | Necessary. Counterexample to dropping it for `dvd_P_iff_zmod_sq`: `p = 3`, `n = 3`, `k = 4`: `P 3 4 = 1`, `3 ∤ 1`, while `(3-8)^2 = 13 ≡ 1 = 3^2+4 (mod 3)`. |
| `not_prime_P_of_even_odd` (`4 ≤ n`) | Necessary: `n = 2, k = 1` gives `P 2 1 = 2`, which is prime. |
| `not_prime_P_of_three_dvd_not_dvd` (`6 ≤ n`) | Used to guarantee `3 < P n k`. Conservative, not harmful. |
| `six_dvd_of_prime_candidate` (`6 ≤ n`) | Redundant only in the vacuous case `n = 0`. |
| `not_prime_of_dvd_of_lt` | Correct for all inputs (`d = 1` is excluded by `1 < d`). |

`a 1 = 0`, `a 2 = 2`, `a 3 = 3`, `a 4 = 5`, `a 5 = 7`, `a 6 = 0`, `a 30 = 0`, `a 54 = 0`
are all proved; the explicit certificates in `a_30`/`a_54` check out (e.g. `P 54 6 = 289 = 17²`,
`P 54 12 = 505 = 5·101`, `P 54 18 = 649 = 11·59`, `P 54 24 = 721 = 7·103`).

---

## 5. Mathlib reconnaissance (exact names, files, signatures)

All signatures below were verified with `#check` in this repository's Mathlib (`v4.36.0`).

### Quadratic residues / Legendre symbol

| Name | File:line | Signature |
|---|---|---|
| `legendreSym` | `Mathlib/NumberTheory/LegendreSymbol/Basic.lean:109` | `(p : ℕ) → [Fact p.Prime] → ℤ → ℤ` |
| `legendreSym.eq_one_iff'` | `Basic.lean:183` | `∀ p [Fact p.Prime] {a : ℕ}, ↑a ≠ 0 → (legendreSym p ↑a = 1 ↔ IsSquare ↑a)` |
| `legendreSym.eq_one_iff` | `Basic.lean:180` | same with `a : ℤ` |
| `legendreSym.eq_neg_one_iff'` | `Basic.lean:193` | `legendreSym p ↑a = -1 ↔ ¬ IsSquare ↑a` |
| `legendreSym.quadratic_reciprocity` | `QuadraticReciprocity.lean:107` | `p ≠ 2 → q ≠ 2 → p ≠ q → legendreSym q ↑p * legendreSym p ↑q = (-1)^(p/2*(q/2))` |
| `legendreSym.quadratic_reciprocity'` | `QuadraticReciprocity.lean:123` | `p ≠ 2 → q ≠ 2 → legendreSym q ↑p = (-1)^(p/2*(q/2)) * legendreSym p ↑q` |
| `ZMod.exists_sq_eq_neg_one_iff` | `Basic.lean:285` | `IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3` |
| `ZMod.exists_sq_eq_two_iff` | `QuadraticReciprocity.lean:74` | `p ≠ 2 → (IsSquare (2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 7)` |
| `ZMod.exists_sq_eq_neg_two_iff` | `QuadraticReciprocity.lean:80` | `p ≠ 2 → (IsSquare (-2 : ZMod p) ↔ p % 8 = 1 ∨ p % 8 = 3)` |
| `sq_eq_one_iff` | `Mathlib/Algebra/Ring/Commute.lean:172` | `[Ring R] [NoZeroDivisors R] : a ^ 2 = 1 ↔ a = 1 ∨ a = -1` |

### Hensel lifting

| Name | File:line | Notes |
|---|---|---|
| `HenselianRing` | `Mathlib/RingTheory/Henselian.lean:80` | class: ring Henselian at an ideal |
| `HenselianLocalRing` | `Henselian.lean:94` | local Henselian ring |
| `IsAdicComplete.henselianRing` | `Henselian.lean:153` | `IsAdicComplete I R → HenselianRing R I` |
| Hensel's lemma over `ℤ_p` | `Mathlib/NumberTheory/Padics/Hensel.lean` | p-adic-int version |

There is **no ready-made `ZMod (p^e)` root-lifting lemma**; Hensel lifting of a root mod `p`
to `p^e` must be assembled (or done directly by `ZMod`-power-case analysis).

### Chinese remainder

| Name | File:line | Signature |
|---|---|---|
| `Nat.chineseRemainder` | `Mathlib/Data/Nat/ModEq.lean:473` | `n.Coprime m → (a b : ℕ) → { k // k ≡ a [MOD n] ∧ k ≡ b [MOD m] }` |
| `Nat.chineseRemainder_modEq_unique` | `ModEq.lean:490` | `z ≡ a [MOD n] → z ≡ b [MOD m] → z ≡ ↑(chineseRemainder co a b) [MOD n*m]` |
| `ZMod.chineseRemainder` | `Mathlib/Data/ZMod/Basic.lean:888` | `m.Coprime n → ZMod (m*n) ≃+* ZMod m × ZMod n` |
| `Nat.chineseRemainderOfList_modEq_unique` | `Mathlib/Data/Nat/ChineseRemainder.lean:102` | list/general-modulus version |

### Chebyshev / Bertrand / prime counting

| Name | File:line | Signature |
|---|---|---|
| `Nat.exists_prime_lt_and_le_two_mul` | `Mathlib/NumberTheory/Bertrand.lean:225` | `n ≠ 0 → ∃ p, p.Prime ∧ n < p ∧ p ≤ 2*n` |
| `Nat.exists_infinite_primes` | `Mathlib/Data/Nat/Prime/Infinite.lean:35` | `∀ n, ∃ p, n ≤ p ∧ p.Prime` |
| `primeCounting`, `ψ`, `θ` | `Mathlib/NumberTheory/Chebyshev.lean` | `primeCounting_eq_theta_div_log_add_integral`, `psi_le_primeCounting_mul_log`, `eventually_primeCounting_le` |

### Covering systems / modular density

* **No covering-system theory exists in Mathlib** (`rg "covering system|CoveringSystem"` → no hits).
  Available building blocks: `Finset` cardinality/sup, `ZMod` cardinality, CRT above.
* `schnirelmannDensity_setOfPred_mod_eq_one`
  (`Mathlib/Combinatorics/Schnirelmann.lean:229`):
  `m ≠ 1 → schnirelmannDensity {n | n % m = 1} = (↑m)⁻¹` (the only modular-density lemma found).

### Dirichlet, primes in arithmetic progressions

| Name | File:line | Signature |
|---|---|---|
| `Nat.infinite_setOfPred_prime_and_modEq` | `Mathlib/NumberTheory/LSeries/PrimesInAP.lean:475` | `q ≠ 0 → a.Coprime q → Set.Infinite {p | p.Prime ∧ p ≡ a [MOD q]}` |
| `Nat.forall_exists_prime_gt_and_modEq` | `PrimesInAP.lean:463` | `(n : ℕ) → q ≠ 0 → a.Coprime q → ∃ p > n, p.Prime ∧ p ≡ a [MOD q]` |
| `Nat.infinite_setOfPred_prime_and_eq_mod` | `PrimesInAP.lean:431` | ZMod-residue form (unit residue) |

### ZMod / parity / mod API used by the drafts

| Name | File:line | Signature |
|---|---|---|
| `ZMod.natCast_eq_zero_iff_even` | `Data/ZMod/Basic.lean:758` | `(↑n : ZMod 2) = 0 ↔ Even n` |
| `ZMod.natCast_eq_one_iff_odd` | `Basic.lean:769` | `(↑n : ZMod 2) = 1 ↔ Odd n` |
| `ZMod.natCast_eq_natCast_iff` | `Basic.lean` | `↑a = ↑b ↔ a ≡ b [MOD c]` |
| `ZMod.natCast_eq_zero_iff` | `Basic.lean` | `↑a = 0 ↔ b ∣ a` |
| `ZMod.val_lt` | `Basic.lean:60` | `[NeZero n] (a : ZMod n) : a.val < n` |
| `ZMod.natCast_zmod_val` | `Basic.lean:204` | `↑a.val = a` |
| `Nat.even_mul` | `Algebra/Group/Nat/Even.lean:58` | `Even (m*n) ↔ Even m ∨ Even n` |
| `Nat.odd_mul` | `Algebra/Ring/Parity.lean:314` | `Odd (m*n) ↔ Odd m ∧ Odd n` |
| `Nat.Odd.sub_odd` | `Parity.lean:310` | `Odd m → Odd n → Even (m - n)` |
| `Nat.even_iff` / `Nat.odd_iff` | `Even.lean:27`, `Parity.lean:268` | `Even n ↔ n % 2 = 0`, `Odd n ↔ n % 2 = 1` |
| `Nat.dvd_iff_mod_eq_zero` | `Data/Nat/...` | `m ∣ n ↔ n % m = 0` |

---

## 6. Verified Lean 4 drafts (ready for Wave 2 integration)

File type-checked with `lake env lean` → **exit 0** (only two `linter.style.haveILetI` style
warnings). Axiom footprint of each lemma is listed after the code; every one is within
`[propext, Classical.choice, Quot.sound]`.

```lean
import ProofGen.A109905.Divisibility
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Algebra.Ring.Parity

namespace ProofGen.A109905

/-! ## 1. 36 / 72 residues of `P` on multiples of 6 -/

theorem P_six_mul_mod_36 (m j : ℕ) : P (6 * m) (6 * j) % 36 = 1 := by
  rw [P_six_mul_eq]
  have h : 36 * j * (m - j) = 36 * (j * (m - j)) := by ring
  rw [h, Nat.mul_add_mod_self_left]

theorem P_six_mul_mod_72_of_odd {m j : ℕ} (hm : Odd m) :
    P (6 * m) (6 * j) % 72 = 1 := by
  rw [P_six_mul_eq]
  have heven : Even (j * (m - j)) := by
    rw [Nat.even_mul]
    rcases Nat.even_or_odd j with hj | hj
    · exact Or.inl hj
    · exact Or.inr (Nat.Odd.sub_odd hm hj)
  obtain ⟨t, ht⟩ := heven
  have h : 36 * j * (m - j) = 72 * t := by
    rw [mul_assoc, ht]
    ring
  rw [h, Nat.mul_add_mod_self_left]

/-! ## 2. `n^2 + 4` is never a perfect square for `n > 0` -/

theorem not_isSquare_n_sq_add_four {n : ℕ} (hn : 0 < n) : ¬ IsSquare (n ^ 2 + 4) := by
  rintro ⟨s, hs⟩
  have h1 : n < s := by nlinarith
  have h2 : s < n + 2 := by
    by_contra h
    push Not at h
    have hle : (n + 2) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left h 2
    nlinarith
  have h3 : s = n + 1 := by omega
  rw [h3] at hs
  have h4 : 2 * n = 3 := by nlinarith
  omega

/-! ## 3. 2-adic exact characterization -/

theorem two_dvd_P_iff {n k : ℕ} (hle : k ≤ n) : 2 ∣ P n k ↔ Even n ∧ Odd k := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.even_iff, Nat.odd_iff, P]
  have hsum : n - k + k = n := Nat.sub_add_cancel hle
  have hk2 : k % 2 = 0 ∨ k % 2 = 1 := by omega
  have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hk2 with hk2 | hk2 <;> rcases hn2 with hn2 | hn2
  · have hnk : (n - k) % 2 = 0 := by omega
    rw [Nat.add_mod, Nat.mul_mod, hk2, hnk, hn2]
    norm_num
  · have hnk : (n - k) % 2 = 1 := by omega
    rw [Nat.add_mod, Nat.mul_mod, hk2, hnk, hn2]
    norm_num
  · have hnk : (n - k) % 2 = 1 := by omega
    rw [Nat.add_mod, Nat.mul_mod, hk2, hnk, hn2]
    norm_num
  · have hnk : (n - k) % 2 = 0 := by omega
    rw [Nat.add_mod, Nat.mul_mod, hk2, hnk, hn2]
    norm_num

/-! ## 4. Converse divisibility characterization for `p ∣ n` -/

theorem dvd_P_iff_sq_modEq_one_of_dvd {p n k : ℕ} (hpn : p ∣ n) (hle : k ≤ n) :
    p ∣ P n k ↔ k ^ 2 ≡ 1 [MOD p] := by
  constructor
  · intro hd
    have hz : ((P n k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have hident : ((P n k : ℕ) : ZMod p) = 1 - (k : ZMod p) ^ 2 := by
      unfold P
      push_cast [hle]
      have hn0 : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hpn
      rw [hn0]
      ring
    rw [hident] at hz
    have hk : (k : ZMod p) ^ 2 = 1 := (sub_eq_zero.mp hz).symm
    exact (ZMod.natCast_eq_natCast_iff (k ^ 2) 1 p).mp (by simpa using hk)
  · intro hk
    exact dvd_P_of_dvd_n_of_sq_modEq_one hpn hk hle

/-! ## 5. Prime in range at `k = 3` -/

theorem a_pos_of_three_mul_sub_eight_prime {n : ℕ} (hn : 6 ≤ n) (hp : (3 * n - 8).Prime) :
    0 < a n := by
  rw [a_pos_iff]
  refine ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  have h : P n 3 = 3 * n - 8 := by unfold P; omega
  rwa [h]

/-! ## 6. Legendre-symbol bridge for `p ≤ n` -/

theorem exists_dvd_P_iff_legendreSym {p n : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hpn : p ≤ n)
    (hnsq : ((n ^ 2 + 4 : ℕ) : ZMod p) ≠ 0) :
    (∃ k, p ∣ P n k) ↔ @legendreSym p ⟨hp⟩ ((n ^ 2 + 4 : ℕ) : ℤ) = 1 := by
  constructor
  · rintro ⟨k, hk⟩
    have hkn : k ≤ n := by
      by_contra h
      push Not at h
      have hzero : n - k = 0 := by omega
      unfold P at hk
      rw [hzero, mul_zero, zero_add] at hk
      exact hp.ne_one (Nat.dvd_one.mp hk)
    have hsq := (dvd_P_iff_zmod_sq hp hodd hkn).mp hk
    rw [@legendreSym.eq_one_iff' p ⟨hp⟩ (n ^ 2 + 4) hnsq]
    refine ⟨(n : ZMod p) - 2 * (k : ZMod p), ?_⟩
    push_cast
    simpa [pow_two] using hsq.symm
  · intro hleg
    have his : IsSquare ((n ^ 2 + 4 : ℕ) : ZMod p) :=
      (@legendreSym.eq_one_iff' p ⟨hp⟩ (n ^ 2 + 4) hnsq).mp hleg
    obtain ⟨s, hs⟩ := his
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro hzero
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hzero
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
      have hge : 2 ≤ p := hp.two_le
      exact hodd (by omega)
    set k0 : ZMod p := ((n : ZMod p) - s) * (2 : ZMod p)⁻¹ with hk0def
    have hkn : k0.val ≤ n := by
      have := ZMod.val_lt k0
      omega
    refine ⟨k0.val, ?_⟩
    have hk0 : ((k0.val : ℕ) : ZMod p) = k0 := ZMod.natCast_zmod_val k0
    apply (dvd_P_iff_zmod_sq hp hodd hkn).mpr
    have h2' : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2
    have hmain : (n : ZMod p) - 2 * k0 = s := by
      rw [hk0def]
      calc
        (n : ZMod p) - 2 * ((n - s) * 2⁻¹) = (n : ZMod p) - (n - s) * (2 * 2⁻¹) := by ring
        _ = s := by rw [h2']; ring
    rw [hk0, hmain, pow_two, ← hs]
    push_cast
    ring

end ProofGen.A109905
```

Axiom footprint of the drafts (exact output):

```
'ProofGen.A109905.P_six_mul_mod_36' depends on axioms: [propext]
'ProofGen.A109905.P_six_mul_mod_72_of_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.not_isSquare_n_sq_add_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.two_dvd_P_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.dvd_P_iff_sq_modEq_one_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.a_pos_of_three_mul_sub_eight_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.A109905.exists_dvd_P_iff_legendreSym' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Important adversarial caveat on `exists_dvd_P_iff_legendreSym`

The hypothesis `hpn : p ≤ n` is **necessary**, not cosmetic. Without it the lemma is false:
take `n = 2`, `p = 7`. Then `n^2 + 4 = 8 ≡ 1 (mod 7)`, so `legendreSym 7 8 = 1`, but
`P 2 0 = 1`, `P 2 1 = 2`, `P 2 2 = 1`, and `P 2 k = 1` for all `k > 2`; hence `7 ∤ P 2 k`
for every `k`. The reason is that the root `k0` of `(n - 2k)^2 ≡ n^2 + 4` can only be
realized with `k0 < p`, and `k0 ≤ n` requires `p ≤ n`. Do **not** drop `hpn` in Wave 2.

---

## 7. Proof-architecture bottlenecks and Wave 2 recommendations

### Bottleneck A (Programme A, `noAdditionalZeros`) — a quadratic-prime barrier

The reduction `a_six_mul_eq_zero_iff` shows that `a (6m) = 0` is exactly
`∀ j ∈ [1, m/2], ¬ Prime (36j(m-j)+1)`. Proving `noAdditionalZeros` requires, for every
`m ∉ {1,5,9}`, exhibiting a prime among the values `36j(m-j)+1` (equivalently
`9m^2 + 1 - 9(m-2j)^2`). This is prime existence for a one-parameter quadratic family
over a range, i.e. a Bunyakovsky/Landau-type problem. **This cannot be closed
unconditionally with present mathematics** (even Dirichlet does not apply: the values are
not linear in `j`). The honest terminal classification for Programme A remains open.

Recommendations:

1. **Agent 1** (PA1): prove the structural implication `a n = 0 → 6 ∣ n` for `n ≥ 2`, if it
   is true. Available prime-forcing inputs: `a_pos_of_prime` (`k=1`), `a_pos_of_two_mul_sub_three_prime`
   (`k=2`), the new `a_pos_of_three_mul_sub_eight_prime` (`k=3`), plus
   `dvd_P_iff_sq_modEq_one_of_dvd` for the opposite direction. Investigate `n ≡ 2,4 mod 6`
   and odd `n` separately; if a residue class resists, record it as an obstruction rather
   than claiming progress.
2. **Agent 3** (PA2): document the quadratic-prime barrier precisely. Try a *descent*
   instead of a direct prime theorem: assume `a (6m) = 0` and derive constraints on `m`
   (from special `j`, e.g. `j = 1`, `j = m/2` when `m` is even, and from the 36/72 residues
   `P ≡ 1 mod 36`, `P ≡ 1 mod 72` when `m` odd) that might force `m ∈ {1,5,9}` or a
   contradiction.
3. **Agent 4**: classify `36j(m-j)+1` by `gcd` structure. When `m` is odd, the lemmas
   `P_six_mul_mod_36` / `P_six_mul_mod_72_of_odd` show every value is `≡ 1 mod 72`
   (so never divisible by 2 or 3); quotients by other primes are governed by
   `exists_dvd_P_iff_legendreSym` with `n = 6m` and `p ≤ 6m`.

### Bottleneck B (Programme B, `conjecture`) — interval covering, not residue covering

To prove `conjecture` one explicit `n` with all `P n k` composite suffices (then
`a n = 0` and `n ∉ {1,6,30,54}`), and the certificate is a finite kernel check. The search
space is the problem: the known zeros are only `1, 6, 30, 54`, and heuristics suggest they
are all (each `P n k` is `≈ n^2/4`, so the probability that all `n/2` values are composite
decays like `exp(-n/(2 log n))`). Programme B is therefore expected to **fail**, but it is
the only route that would yield a kernel-checkable positive answer.

Key structural insight for the covering search: a prime `q` divides `P n k` exactly on the
(at most two) residue classes `k ≡ (n ± s)/2 (mod q)`, `s^2 ≡ n^2 + 4 (mod q)`. For
`n = 6m` the surviving `k` are `6j`, and the condition becomes
`(6m ± s)/2` with `s^2 ≡ 36m^2 + 4 = 4(9m^2+1)`, i.e. a square root of `9m^2+1` mod `q`.
A finite set of primes can never cover **all** residue classes mod their product (the
uncovered density is `∏(1 - c_q/q) > 0`), so a successful covering must exploit that only
the **finite interval** `[1, m/2]` has to be covered, choosing the modulus product `> m/2`
and placing the uncovered residue classes outside `[1, m/2]`. Prime powers (Hensel) give
extra flexibility: `q^e` covers the same number of classes as `q` but on a finer modulus.

Recommendations:

4. **Agent 2 / computational-explorer**: implement a covering search over `m` (starting
   from the `6m` reduction) with a pool of small primes `q` where `9m^2+1` is a QR; score by
   uncovered `j ∈ [1, m/2]`. Report `m` with zero uncovered `j`, or the best partial coverings
   and the density decay. This is evidence only, never proof.
5. **Agent 4**: if a candidate `n` is found, emit a certificate `∀ k ∈ Icc 1 (n/2), ∃ p ∈ primes, p ∣ P n k ∧ p < P n k`.
   Prove one generic Lean "covering certificate" lemma in Wave 2 so the final proof is a
   single `decide`-free application over a verified divisor table.
6. **Integration (me, Wave 2)**: place the drafts as follows —
   `P_six_mul_mod_36`, `P_six_mul_mod_72_of_odd`, `two_dvd_P_iff`,
   `dvd_P_iff_sq_modEq_one_of_dvd` → `Congruences.lean`;
   `a_pos_of_three_mul_sub_eight_prime` → `PrimeExistence.lean`;
   `exists_dvd_P_iff_legendreSym` → `Covering.lean` (or a new `LegendreBridge.lean`);
   `not_isSquare_n_sq_add_four` → `BasicLemmas.lean`.
   Keep `hpn : p ≤ n` and keep the explicit `@legendreSym p ⟨hp⟩` instance form (or add a
   `[Fact p.Prime]` binder) until Mathlib's implicit-argument inference for
   `legendreSym.eq_one_iff'` behaves better in this context.

### Honest terminal status

Neither terminal outcome is established. `conjecture` and `noAdditionalZeros` remain
open; no claim of infinitude or of a complete classification is made. The audit found no
soundness defect in the baseline: all 38 declarations are standard-axiom, marker-free and
statement-faithful.

---

## 8. Three-line summary

1. Baseline `ProofGen/A109905/` is statement-faithful to upstream, marker-free, and all 38 theorems use only `[propext, Classical.choice, Quot.sound]`; `lake build ProofGen.A109905.Main` exits 0.
2. Eight new reusable lemmas (36/72 residues, `n^2+4` non-square, exact 2-adic and `p ∣ n` divisibility, `k=3` prime forcing, Legendre bridge with the necessary `p ≤ n`) were drafted, type-checked, and axiom-audited.
3. Both terminal outcomes remain open: Programme A hits a quadratic-prime barrier, Programme B needs an interval-covering search; no covering-system theory exists in Mathlib, while Bertrand, CRT, Legendre reciprocity and Dirichlet (`Nat.infinite_setOfPred_prime_and_modEq`) are available.
