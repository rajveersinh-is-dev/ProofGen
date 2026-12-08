# Phase 38 — DivEquid Formalization Red Team (S3)

**Scope.** Audit of the lead's planned divisor-equidistribution skeleton
(base 4), against `ProofGen.Erdos479.Phase36Comp` and its transitive imports:

- `allSqfreeDivsFour k p` — squarefree divisors of `4^p − k` in the disc-log
  class `a_p (MOD d_p)`, where `d_p = ordFour p`, `a_p = discLogFour k p`;
- `nuAllFour k p` — its cardinal;
- `omegaCoprimeFour k p` (`ω'_p`) — the count that must feed the main term
  `2^{ω'_p} / φ(d_p)`, **not** `omegaFour k p` (`ω_p`, which counts only
  `q > p`);
- `divMainFour k X` — the summed main term over `admLeFour k X`;
- `DivEquidHypFour k` — the analogue of `SignedEquidHypFour`
  (`Phase22SignedEquid.lean:36-37`).

The three mandated checks: (1) skeleton + the `Odd` question + the
`2^{ω'}` count; (2) `divMainFour → ∞` from eventual `ω ≥ 1` and
`Σ_{P_k} 1/p = ∞`; (3) `nuAllSum → ∞ ⟹ ∃ p > B` admissible with
`ν^{all}_p > 0` by the bounded-countermodel pattern.

**Method.** No repo Lean was edited by S3. All checks are scratch files in
`C:\Users\davea\AppData\Local\Temp\opencode\` (`Phase38Scratch.lean` —
merged skeleton + all lemmas; `Phase38Counting.lean` — standalone counting
identity; `Phase38Ex.lean` — admissibility examples; `Phase38Axioms.lean` —
scratch copy with `#print axioms`; `phase38_check.py` — independent Python
enumeration), compiled with `lake env lean <file>` from the repo root
against the built oleans. Evidence (§7): every scratch file exits `0`;
the merged scratch produces no output (no errors, no warnings).
S3 did **not** run `lake build`; that remains the integrator's sign-off
after integration. At audit time no `Phase38` module and no
`allSqfreeDivsFour`/`DivEquid`/`omegaCoprimeFour`/`divMainFour`/`nuAllFour`
identifier exists anywhere under `ProofGen/Erdos479/` (grep-clean), so
there are no name collisions for the recommended definitions.

## Verdict summary

| Item | Verdict |
|---|---|
| `Odd M` in `allSqfreeDivsFour` | **REJECT — remove.** When `d_p` is odd and `2 ∣ 4^p − k` (even `k`), the `Odd` filter halves the eligible count and breaks the `2^{ω'}/φ` main term (§1, counterexample `k=4, p=7`: ν_all = 8 vs ν_odd = 4, main = 8) |
| `allSqfreeDivsFour` (no `Odd`, no `1 < M`, no `Coprime p`, no Korselt) | **PASS** — compiles verbatim (§1, §6) |
| `omegaCoprimeFour` via `primeFactors.filter (¬ · ∣ d_p)` | **PASS** — this is `ω'`, distinct from `omegaFour`; `ω_p ≤ ω'_p` compiled (§2) |
| Main term `2^{ω'}/φ(d_p)` | **PASS, conditional on `N_p ≠ 0`** — identity `#{M sqfree, gcd(M,d)=1} = 2^{ω'}` compiled as a standalone abstract lemma; **fails at `N_p = 0`** (admissible `k=64, p=3`, Lean-checked) (§2) |
| "Class hit ⟹ `gcd(M, d_p) = 1`" | **PASS** — compiled from `discLogFour_coprime` via `ZMod.isUnit_iff_coprime`; every prime divisor of a hit satisfies `q ∤ d_p` (§1) |
| Lower-bound chain `2^{ω'}/φ ≥ 2/φ ≥ 2/p` under `ω ≥ 1` | **PASS** — all inequality names checked and compiled (§3) |
| `divMainFour → ∞` | **PASS, stronger than tasked** — `Σ_{P_k} 1/p = ∞` alone suffices (unconditional `1/p` bound); eventual-`ω` and abc inputs are redundant for this convergence (§3) |
| `nuAllSum → ∞ ⟹ ∃ p > B` adm, `ν^{all}_p > 0` | **PASS** — copy-adapt of `nuSumFour_eq_of_forall_zero_gt` (Phase15) + bounded-countermodel extraction; signatures match (§4) |
| `DivEquidHypFour` shape | **PASS as a hypothesis definition** — mirrors `SignedEquidHypFour`; it is assumed, not proved, and its analytic truth is not audited here |
| `ν^{all}_p > 0` ⟹ solution supply | **FAIL — do not chain directly.** The hit `M` may be `1`, even, divisible by `p`, or non-Korselt; Phase 36 supply needs all four excluded (§5) |

**Bottom line:** with `Odd` removed and `ω'` (not `ω`) in the main term,
the skeleton is exactly the formalization of the intended counting-object:
`ν^{all}_p` counts squarefree divisors in one unit class mod `d_p` out of
an eligible set of size `2^{ω'_p}`, giving expected main term
`2^{ω'_p}/φ(d_p)`. Both divergence inputs are the already-named open
hypotheses (`Σ_{P_k} 1/p = ∞` and `DivEquidHypFour`); nothing here proves
either. Two conditions must be carried into the implementation phase:
`N_p ≠ 0` for per-prime identities, and a refinement step before any
solution-supply conclusion.

---

## 1. The `Odd` question: remove it

### 1.1 Why the class condition already handles parity — conditionally

For admissible `p`, `a_p` is a unit mod `d_p`:
`discLogFour_coprime` (`Phase15HDBridge.lean:143-147`).
A class hit `M ≡ a_p [MOD d_p]` has the same cast in `ZMod (d_p)`, hence
is a unit, hence `gcd(M, d_p) = 1`. Both facts compiled in scratch:

```lean
theorem coprime_of_mem_allSqfreeDivsFour {k : ℤ} {p M : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hM : M ∈ allSqfreeDivsFour k p) :
    Nat.Coprime M (ordFour p) := by
  obtain ⟨-, -, -, hclass⟩ := mem_allSqfreeDivsFour_iff.mp hM
  have hcop : Nat.Coprime (discLogFour k p) (ordFour p) := discLogFour_coprime hp
  have hunit_a : IsUnit ((discLogFour k p : ℕ) : ZMod (ordFour p)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have hcast : ((M : ℕ) : ZMod (ordFour p)) =
      ((discLogFour k p : ℕ) : ZMod (ordFour p)) :=
    (ZMod.natCast_eq_natCast_iff M _ _).mpr hclass
  have hunit_M : IsUnit ((M : ℕ) : ZMod (ordFour p)) := by
    rw [hcast]
    exact hunit_a
  exact (ZMod.isUnit_iff_coprime M _).mp hunit_M

theorem not_dvd_ordFour_of_prime_dvd_of_mem_allSqfree {k : ℤ} {p M q : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hM : M ∈ allSqfreeDivsFour k p)
    (hqprime : q.Prime) (hqdvd : q ∣ M) : ¬ q ∣ ordFour p := by
  intro hqd
  have hcop : Nat.Coprime M (ordFour p) := coprime_of_mem_allSqfreeDivsFour hp hM
  have hg : q ∣ Nat.gcd M (ordFour p) := Nat.dvd_gcd hqdvd hqd
  rw [hcop] at hg
  exact hqprime.ne_one (Nat.dvd_one.mp hg)
```

Consequences for parity. `d_p ∣ (p−1)/2` (`orderOf_four_dvd_half`,
`Phase12SupplyEquivalence.lean:42-54`) can be odd or even (e.g. `d_7 = 3`,
`d_3 = 1`, `d_5 = 2`).

- If `2 ∣ d_p`: every hit is coprime to `d_p`, so `2 ∤ M` — the `Odd`
  filter would be redundant on hits.
- If `d_p` is odd and `2 ∣ N_p = 4^p − k` (the even-`k` case of interest):
  `2 ∈` the ω′-set, even squarefree `M` are eligible, are counted in
  `2^{ω'}`, and can be hits. An `Odd` filter restricts eligible `M` to
  subsets of the ω′-set avoiding `2`, i.e. `2^{ω'−1}` eligible divisors
  and expected main term `2^{ω'−1}/φ` — a spurious factor `1/2` exactly
  when passage through `2` is genuine.

So `Odd` is either redundant or wrong. It must not appear in the
counting definition. (It *does* belong downstream, in the supply
filter `compHitDivsFour`, `Phase36Comp.lean:38-41`, where
`carmichael_divisor_mem_A` needs it — see §5.)

### 1.2 Concrete counterexamples (admissibility Lean-checked, enumeration by independent Python recomputation)

**`k = 4, p = 7`** (`7 ∈ admissibleFourPrimes 4` — Lean example in §7):
`N = 4^7 − 4 = 16380 = 2²·3²·5·7·13`, `d = ord_7(4) = 3` (odd), `a = 1`,
`φ(3) = 2`. Coprime-to-`d` prime divisors: `{2, 5, 7, 13}`, so
`ω' = 4`, eligible count `2^4 = 16`, main term `8`.

- `ν^{all} = 8`: `M ∈ {1, 7, 10, 13, 70, 91, 130, 910}` — including the
  even hits `10, 70, 130, 910`.
- `ν^{odd} = 4`: `M ∈ {1, 7, 13, 91}`.

The `Odd` version would report half the main term at this prime. Note
also `ω_7 = #{q > 7} = 1` (only `13`), so the *prime* main term is
`1/2` vs the divisor main term `8` — using `omegaFour` in `divMainFour`
undercounts the numerator by `2^{ω'−ω} = 8` here (§2).

**`k = 4, p = 5`** (`5 ∈ admissibleFourPrimes 4`): `N = 1020`,
`d = ord_5(4) = 2` (even), `a = 1`, `φ(2) = 1`, ω′-set `{3, 5, 17}`,
`ω' = 3`, main `8`, and `ν^{all} = ν^{odd} = 8`
(`{1,3,5,15,17,51,85,255}`): even `M` are excluded by the class
condition itself (`M ≡ 1 [MOD 2]`). This confirms the conditional
analysis of §1.1.

### 1.3 No other supply filters belong in the count

- **No `1 < M`.** `M = 1` (empty product) is a legitimate member of the
  eligible set and is counted by the principal character in the future
  orthogonality argument; excluding it would shift the exact identity
  `|E_p| = 2^{ω'}` by one element. It is a hit iff `a_p ≡ 1 [MOD d_p]`
  (as in both examples above). Nontriviality for supply is a downstream
  refinement (§5), not part of the equidistribution count.
- **No `Nat.Coprime p M`.** `p` itself may divide `N_p` (then
  `p ∈` ω′-set, since `0 < d_p ≤ (p−1)/2 < p` for admissible `p`), and
  subsets containing `p` are part of the `2^{ω'}` eligible set.
  Excluding them changes the count to `2^{ω'−1}` whenever `p ∣ N_p`.
- **No `p < q` restriction and no Korselt condition.** Those belong to
  the prime-supply and Carmichael-supply filters respectively
  (`hitPrimeDivsFour`, Phase15:64-65; `compHitDivsFour`, Phase36:38-41);
  either one breaks the clean eligible-count identity.

### 1.4 Elaboration requirements

The skeleton needs `open Classical` and `noncomputable` (the filter
predicate mentions `discLogFour`, which is defined by `Classical.choose`,
Phase15:52-54), exactly as in `Phase36Comp.lean:30-37`. Importing only
`ProofGen.Erdos479.Phase36Comp` supplies everything reused below
(`discLogFour_spec`, `discLogFour_coprime`, `admLeFour`,
`mem_admLeFour_iff`, `sumInvPrimeFour`, `inv_le_invTotientFour`,
`omegaFour_pos_eventually_of_abcConjecture`, … — all `#check`-verified);
`Phase38Counting` additionally imports
`Mathlib.Data.Nat.Squarefree` and `Mathlib.Data.Nat.GCD.BigOperators`,
which the implementation module should list explicitly.

---

## 2. `ω'` vs `ω`, and the `2^{ω'}` count

Definitions (scratch; full block in §6):

```lean
noncomputable def omegaCoprimeFour (k : ℤ) (p : ℕ) : ℕ :=
  ((((4 : ℤ) ^ p - k).natAbs.primeFactors).filter fun q => ¬ q ∣ ordFour p).card
```

`bigPrimeDivsFour` (Phase15:57-58) is the same filter plus `p < q`, so
`ω_p ≤ ω'_p` unconditionally, and `ω_p ≥ 1 ⟹ ω'_p ≥ 1` (the implication
the tasked chain needs). For `q > p` the `¬ q ∣ d_p` conjunct is
automatic (`not_dvd_ordFour_of_gt`, Phase15:444-452); the genuine
difference `ω' − ω` is the count of prime divisors `q ≤ p` of `N_p`
with `q ∤ d_p` — including `q = p` and, for even `k`, `q = 2` when
`d_p` is odd. Compiled:

```lean
theorem bigPrimeDivsFour_subset_coprimePrimeDivs {k : ℤ} {p : ℕ} :
    bigPrimeDivsFour k p ⊆
      ((4 : ℤ) ^ p - k).natAbs.primeFactors.filter (fun q => ¬ q ∣ ordFour p) := by
  intro q hq
  obtain ⟨hqpf, -, hndvd⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_filter.mpr ⟨hqpf, hndvd⟩

theorem omegaFour_le_omegaCoprimeFour {k : ℤ} {p : ℕ} :
    omegaFour k p ≤ omegaCoprimeFour k p := by
  unfold omegaFour omegaCoprimeFour
  exact Finset.card_le_card bigPrimeDivsFour_subset_coprimePrimeDivs

theorem omegaCoprimeFour_pos_of_omegaFour_pos {k : ℤ} {p : ℕ}
    (hω : 0 < omegaFour k p) : 0 < omegaCoprimeFour k p :=
  lt_of_lt_of_le hω omegaFour_le_omegaCoprimeFour
```

### 2.1 The eligible count is exactly `2^{ω'}` — if `N_p ≠ 0`

The following abstract identity was proved in scratch (bijection
`M ↦ M.primeFactors` between squarefree coprime divisors and subsets of
the coprime prime divisors; key names: `Finset.card_bij`,
`Finset.card_powerset`, `Nat.prod_primeFactors_of_squarefree`,
`Nat.primeFactors_prod`, `Finset.prod_dvd_prod_of_subset`,
`Nat.prod_primeFactors_dvd`,
`Finset.squarefree_prod_of_pairwise_isCoprime`,
`Nat.Prime.prime.squarefree`, `Nat.coprime_prod_left_iff`):

```lean
theorem card_filter_squarefree_coprime_eq_two_pow {N d : ℕ} (hN : N ≠ 0) :
    ((N.divisors.filter fun M => Squarefree M ∧ Nat.Coprime M d).card) =
      2 ^ ((N.primeFactors.filter fun q => ¬ q ∣ d).card) := by
  rw [← Finset.card_powerset]
  apply Finset.card_bij (fun M _ => M.primeFactors)
  · intro M hM
    have hMdiv : M ∈ N.divisors := (Finset.mem_filter.mp hM).1
    have hMcop : Nat.Coprime M d := (Finset.mem_filter.mp hM).2.2
    obtain ⟨hMdvd, -⟩ := Nat.mem_divisors.mp hMdiv
    rw [Finset.mem_powerset]
    intro q hq
    obtain ⟨hqprime, hqMdvd, -⟩ := Nat.mem_primeFactors.mp hq
    have hqNdvd : q ∣ N := hqMdvd.trans hMdvd
    have hqdvd_not : ¬ q ∣ d := by
      intro hqd
      have hg : q ∣ Nat.gcd M d := Nat.dvd_gcd hqMdvd hqd
      have hg1 : Nat.gcd M d = 1 := hMcop
      rw [hg1] at hg
      exact hqprime.ne_one (Nat.dvd_one.mp hg)
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hqprime, hqNdvd, hN⟩, hqdvd_not⟩
  · intro M₁ hM₁ M₂ hM₂ hEq
    have hsq₁ : Squarefree M₁ := (Finset.mem_filter.mp hM₁).2.1
    have hsq₂ : Squarefree M₂ := (Finset.mem_filter.mp hM₂).2.1
    calc M₁ = ∏ q ∈ M₁.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hsq₁).symm
      _ = ∏ q ∈ M₂.primeFactors, q := by rw [hEq]
      _ = M₂ := Nat.prod_primeFactors_of_squarefree hsq₂
  · intro T hT
    rw [Finset.mem_powerset] at hT
    have hTprime : ∀ q ∈ T, q.Prime := by
      intro q hq
      exact (Nat.mem_primeFactors.mp (Finset.mem_filter.mp (hT hq)).1).1
    have hTndvd : ∀ q ∈ T, ¬ q ∣ d := by
      intro q hq
      exact (Finset.mem_filter.mp (hT hq)).2
    have hTPF : T ⊆ N.primeFactors := fun q hq => (Finset.mem_filter.mp (hT hq)).1
    refine ⟨∏ q ∈ T, q, ?_, Nat.primeFactors_prod hTprime⟩
    rw [Finset.mem_filter]
    refine ⟨?_, ?_, ?_⟩
    · rw [Nat.mem_divisors]
      refine ⟨?_, hN⟩
      exact (Finset.prod_dvd_prod_of_subset T N.primeFactors id hTPF).trans
        (Nat.prod_primeFactors_dvd N)
    · apply Finset.squarefree_prod_of_pairwise_isCoprime
      · intro q hq r hr hqr
        apply Nat.coprime_iff_isRelPrime.mp
        exact (Nat.coprime_primes (hTprime q (Finset.mem_coe.mp hq))
          (hTprime r (Finset.mem_coe.mp hr))).mpr hqr
      · intro q hq
        exact (hTprime q hq).prime.squarefree
    · rw [Nat.coprime_prod_left_iff]
      intro q hq
      exact ((hTprime q hq).coprime_iff_not_dvd).mpr (hTndvd q hq)
```

(the specialization `card_eligibleSqfreeDivsFour` and the inclusion
`allSqfreeDivsFour_subset_eligible` are one-line corollaries; §6.)
Two integrator notes from the scratch iteration: destructuring
`Nat.Coprime` (a `gcd = 1` equality) with an `obtain ⟨…⟩` pattern fails
by dependent elimination — extract `.2.2` with a typed `have` instead;
and `Nat.Prime.squarefree` does not exist — use
`(hTprime q hq).prime.squarefree`.

This verifies the tasked main term: eligible `M` are exactly the
`2^{ω'_p}` subset-products, all of whose residues mod `d_p` are units;
equidistribution over the `φ(d_p)` unit residues puts expected mass
`2^{ω'_p}/φ(d_p)` on the class of `a_p`. For the future orthogonality
proof (not part of this skeleton), the ambient eligible finset — the
analogue of `bigPrimeDivsFour` in `mainTermFour_sub_errFour_le`
(Phase15:194-324) — should be named explicitly (e.g.
`eligibleSqfreeDivsFour := divisors.filter (Squarefree · ∧ Coprime · d_p)`);
summing characters over `allSqfreeDivsFour` directly would make the
principal term `ν^{all}` itself, a tautology. This is the one
structural addition beyond the tasked five definitions that the
implementation phase will need.

### 2.2 The `N_p = 0` exception (load-bearing for per-prime statements)

The identity needs `N ≠ 0`: `Nat.divisors 0 = ∅`, while `2^0 = 1` would
count a phantom empty product. This case is not vacuous for admissible
primes: for `k = 64 = 4^3` and `p = 3`, `p` *is* admissible
(`ord_3(64) = ord_3(4) = 1`, `3 ∤ 64` — Lean example, §7), yet
`4^3 − 64 = 0`, `ω' = 0`, `divMainTerm = 1/φ(1) = 1`, and
`allSqfreeDivsFour 64 3 = ∅`, `ν^{all} = 0` (both Lean-checked by
`norm_num` after unfolding). For fixed `k` this happens for at most the
single `p` with `k = 4^p`, so every eventual/divergence statement is
unaffected — but any *per-prime* identity or orthogonality lemma must
carry the hypothesis `((4:ℤ)^p − k).natAbs ≠ 0` (as
`omegaFour_eq_zero_iff_smooth`, Phase15:457-458, already does).

---

## 3. Lower bound: `divMainFour → ∞`

Tasked chain, verified name-by-name and compiled. For admissible `p`
with `ω_p ≥ 1` (hence `ω'_p ≥ 1`, §2):

`2^{ω'_p}/φ(d_p) ≥ 2/φ(d_p) ≥ 2/p`, using `φ(d_p) ≤ d_p ≤ p`.

The middle inequality `φ(d_p) ≤ p` is not currently a standalone lemma
(it lives inside `inv_le_invTotientFour`, `Phase20AbcBridge.lean:157-158`);
scratch isolates it:

```lean
theorem totient_ordFour_le {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    Nat.totient (ordFour p) ≤ p := by
  obtain ⟨hprime, hpgt, -, -⟩ := hp
  have hdvd : ordFour p ∣ (p - 1) / 2 := orderOf_four_dvd_half hprime (by omega)
  have hhalf_pos : 0 < (p - 1) / 2 := by omega
  have hd_le : ordFour p ≤ p := by
    have h1 : ordFour p ≤ (p - 1) / 2 := Nat.le_of_dvd hhalf_pos hdvd
    omega
  exact le_trans (Nat.totient_le _) hd_le

theorem invTotientFour_le_divMainTermFour {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) :
    invTotientFour k p ≤ divMainTermFour k p := by
  have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    have h := Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hp)
    exact_mod_cast h
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ omegaCoprimeFour k p :=
    one_le_pow₀ (by norm_num)
  unfold invTotientFour divMainTermFour
  rw [le_div_iff₀ hφposR]
  rw [inv_mul_cancel₀ hφposR.ne']
  exact h2

theorem inv_le_divMainTermFour {k : ℤ} {p : ℕ} (hp : p ∈ admissibleFourPrimes k) :
    ((p : ℝ))⁻¹ ≤ divMainTermFour k p :=
  le_trans (inv_le_invTotientFour hp) (invTotientFour_le_divMainTermFour hp)

theorem two_div_le_divMainTermFour {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hω' : 0 < omegaCoprimeFour k p) :
    (2 : ℝ) / (p : ℝ) ≤ divMainTermFour k p := by
  have hφposR : (0 : ℝ) < (Nat.totient (ordFour p) : ℝ) := by
    have h := Nat.totient_pos.mpr (ordFour_pos_of_mem_admFour hp)
    exact_mod_cast h
  have hφleR : (Nat.totient (ordFour p) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast totient_ordFour_le hp
  have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ omegaCoprimeFour k p := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ omegaCoprimeFour k p :=
          pow_le_pow_right₀ (by norm_num) hω'
  unfold divMainTermFour
  gcongr

theorem two_div_le_divMainTermFour_of_omegaFour_pos {k : ℤ} {p : ℕ}
    (hp : p ∈ admissibleFourPrimes k) (hω : 0 < omegaFour k p) :
    (2 : ℝ) / (p : ℝ) ≤ divMainTermFour k p :=
  two_div_le_divMainTermFour hp (omegaCoprimeFour_pos_of_omegaFour_pos hω)
```

(`gcongr` closes `2/p ≤ 2^{ω'}/φ` from the three `have`s in context:
`0 < φ`, `φ ≤ p`, `2 ≤ 2^{ω'}` via `pow_le_pow_right₀`.)

**Simplification finding (stronger than tasked).** The `1/p` bound
`inv_le_divMainTermFour` needs only `2^{ω'} ≥ 1` and `φ ≤ p` — it holds
for *every* admissible `p`, including `ω' = 0`. Hence, compiled,

```lean
theorem sumInvPrimeFour_le_divMainFour (k : ℤ) (X : ℕ) :
    sumInvPrimeFour k X ≤ divMainFour k X := by
  unfold sumInvPrimeFour divMainFour
  apply Finset.sum_le_sum
  intro p hp
  exact inv_le_divMainTermFour (mem_admLeFour_iff.mp hp).2

theorem tendsto_divMainFour_of_tendsto_sumInvPrimeFour {k : ℤ}
    (h : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop) :
    Filter.Tendsto (divMainFour k) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun X => sumInvPrimeFour_le_divMainFour k X) h
```

(pattern: `tendsto_sumInvTotientFour_of_tendsto_sumInvPrimeFour`,
`Phase20AbcBridge.lean:178-181`; `sumInvPrimeFour` is defined at
`Phase20AbcBridge.lean:166-167`.) So `divMainFour → ∞` follows from
`Σ_{P_k} 1/p = ∞` **alone**: the eventual-`ω` hypothesis (supplied from
abc by `omegaFour_pos_eventually_of_abcConjecture`,
`Phase20AbcBridge.lean:89-93`) and abc itself are redundant for this
convergence — `ω` is needed only for the cosmetic factor `2` in
`2/p`. Scratch includes the tasked-form corollary
`tendsto_divMainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour` with
the abc hypotheses as `_hk`/`_habc` (unused); recommendation: **do not
port it** (dead hypotheses invite misuse), port only
`tendsto_divMainFour_of_tendsto_sumInvPrimeFour` plus the `2/p`
per-term lemmas. The remaining open input is
`Tendsto (sumInvPrimeFour k)` itself (density of `P_k`), assumed
throughout the existing chain and not proved here; abc does not supply
it (`Phase20AbcBridge.lean:26-29`).

---

## 4. Extraction: `ν^{all}`-sum divergence ⟹ hits arbitrarily far out

Copy-adapt of `nuSumFour_eq_of_forall_zero_gt`
(`Phase15HDBridge.lean:340-352`: `Finset.sum_subset` over
`admLeFour_mono`, `mem_admLeFour_iff` to extract `B₀ < p`). Signature
matches with only the three renamings `nuFour → nuAllFour`,
`nuSumFour → nuAllSumFour`:

```lean
theorem nuAllSumFour_eq_of_forall_zero_gt {k : ℤ} {B₀ : ℕ}
    (h : ∀ p > B₀, p ∈ admissibleFourPrimes k → nuAllFour k p = 0) :
    ∀ X ≥ B₀, nuAllSumFour k X = nuAllSumFour k B₀ := by
  intro X hX
  unfold nuAllSumFour
  exact (Finset.sum_subset (admLeFour_mono hX) (fun p hpX hpB => by
    have hpAdm : p ∈ admissibleFourPrimes k := (mem_admLeFour_iff.mp hpX).2
    have hp_gt : B₀ < p := by
      by_contra hple
      push Not at hple
      exact hpB (mem_admLeFour_iff.mpr ⟨hple, hpAdm⟩)
    rw [h p hp_gt hpAdm]
    simp)).symm
```

Bounded-countermodel extraction, following the pattern of
`nuSumTwo_tendsto_unbounded` (`Phase22SignedEquid.lean:64-79`, the
base-2 twin of Phase 21's `nuSumFour_tendsto_unbounded`):
`eventually_gt_atTop` at `max X B` contradicts constancy. Compiled:

```lean
theorem exists_gt_of_tendsto_nuAllSumFour {k : ℤ}
    (h : Filter.Tendsto (nuAllSumFour k) Filter.atTop Filter.atTop) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleFourPrimes k ∧ 0 < nuAllFour k p := by
  intro B
  by_contra hcon
  push Not at hcon
  have hzero : ∀ p > B, p ∈ admissibleFourPrimes k → nuAllFour k p = 0 := by
    intro p hpB hpAdm
    have hle : nuAllFour k p ≤ 0 := hcon p hpB hpAdm
    omega
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.mp
    (h.eventually_gt_atTop (nuAllSumFour k B))
  have hconst := nuAllSumFour_eq_of_forall_zero_gt hzero (max X B) (le_max_right X B)
  have hgt := hX (max X B) (le_max_left X B)
  rw [hconst] at hgt
  exact lt_irrefl _ hgt
```

Glue from `DivEquidHypFour` (copy-adapt of
`tendsto_nuSumFour_of_tendsto_mainFour_of_signed`,
`Phase22SignedEquid.lean:40-49`), and the composed statement, both
compiled:

```lean
theorem tendsto_nuAllSumFour_of_tendsto_divMainFour_of_DivEquid {k : ℤ}
    (hm : Filter.Tendsto (divMainFour k) Filter.atTop Filter.atTop)
    (hs : DivEquidHypFour k) :
    Filter.Tendsto (nuAllSumFour k) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop] at hm ⊢
  intro b
  obtain ⟨X₀, hX₀⟩ := hs
  filter_upwards [hm (2 * b), Filter.eventually_ge_atTop X₀] with X hXmain hXX₀
  have h1 := hX₀ X hXX₀
  linarith

theorem exists_gt_of_DivEquid_of_tendsto_sumInvPrimeFour {k : ℤ}
    (hS : Filter.Tendsto (sumInvPrimeFour k) Filter.atTop Filter.atTop)
    (hs : DivEquidHypFour k) :
    ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleFourPrimes k ∧ 0 < nuAllFour k p :=
  exists_gt_of_tendsto_nuAllSumFour
    (tendsto_nuAllSumFour_of_tendsto_divMainFour_of_DivEquid
      (tendsto_divMainFour_of_tendsto_sumInvPrimeFour hS) hs)
```

i.e. the tasked implication chain is:
`DivEquidHypFour` + `Σ_{P_k} 1/p = ∞` ⟹ `nuAllSumFour → ∞` ⟹
`∀ B, ∃ p > B` admissible with `ν^{all}_p > 0`. No abc input is needed
anywhere in it (§3). Note the conclusion is *exactly* `0 < nuAllFour`:
`allSqfreeDivsFour k p` is nonempty — nothing more (see §5).

---

## 5. Downstream caveats: `ν^{all}_p > 0` is not supply

This is the principal red-team warning for the next phase. A hit
`M ∈ allSqfreeDivsFour k p` need not satisfy any of the supply
conditions in `compHitDivsFour` (`Phase36Comp.lean:38-41`):

1. **`M = 1` possible** — iff `a_p ≡ 1 [MOD d_p]` (both §1.2 examples
   have `M = 1` as a hit). `1 < M` is required by
   `mem_A_of_compHit`. `ν^{all} ≥ 2` would exclude this specific
   failure but none of the others.
2. **Even `M` possible** — whenever `d_p` is odd (§1.1; e.g. `M = 10`
   at `k=4, p=7`). `carmichael_divisor_mem_A` requires `Odd M`
   (`Phase13FactorizedTarget.lean:70`; its proof excludes the prime
   `2` explicitly, `:37-42`). Whether an even-hit route to `A k`
   exists by other means was not audited; the Phase 13/36 route does
   not accept even `M`.
3. **`p ∣ M` possible** — `p` is an ordinary member of the ω′-set when
   `p ∣ N_p` (e.g. `M = 7, 70, 91, 910` at `k=4, p=7`). Phase 36
   requires `Nat.Coprime p M` (`Phase36Comp.lean:39`).
4. **Korselt possible to fail** — `∀ r ∣ M, r − 1 ∣ M − 1` is an extra
   arithmetic condition with no reason to hold for a generic hit.

Therefore `exists_gt_of_DivEquid_of_tendsto_sumInvPrimeFour` must not
be chained into a `(solutionSet k).Infinite` conclusion without an
intermediate refinement (e.g. a strengthened equidistribution count
over hits with `M > 1`, `p ∤ M`, odd, Korselt — each restriction
changing the eligible count and hence the main term, to be recomputed;
or a proof that among many hits one satisfies the supply conditions).
Within this audit's scope (§§1-4), the extraction statement is exactly
as strong as claimed and no stronger.

---

## 6. Exact recommended definitions and lemma inventory

Port to a new module (suggested `ProofGen/Erdos479/Phase38DivEquid.lean`,
`public import ProofGen.Erdos479.Phase36Comp` plus the two Mathlib
imports of §1.4, `@[expose] public section`, `namespace
ProofGen.Erdos479`, `open Classical` — mirroring `Phase36Comp.lean:3-34`).
Verbatim from the compiled scratch:

```lean
/-- All squarefree divisors of `4^p - k` in the disc-log class. NO `Odd`, NO `1 < M`. -/
noncomputable def allSqfreeDivsFour (k : ℤ) (p : ℕ) : Finset ℕ :=
  (((4 : ℤ) ^ p - k).natAbs.divisors).filter (fun M =>
    Squarefree M ∧ M ≡ discLogFour k p [MOD ordFour p])

/-- Count of all squarefree class hits. -/
noncomputable def nuAllFour (k : ℤ) (p : ℕ) : ℕ := (allSqfreeDivsFour k p).card

/-- Coprime-to-`d_p` prime divisors of `4^p - k`, ALL sizes (not only `q > p`). -/
noncomputable def omegaCoprimeFour (k : ℤ) (p : ℕ) : ℕ :=
  ((((4 : ℤ) ^ p - k).natAbs.primeFactors).filter fun q => ¬ q ∣ ordFour p).card

/-- Per-prime divisor main term `2^{ω'_p} / φ(d_p)`. -/
noncomputable def divMainTermFour (k : ℤ) (p : ℕ) : ℝ :=
  (2 : ℝ) ^ omegaCoprimeFour k p / (Nat.totient (ordFour p) : ℝ)

/-- Summed divisor main term. -/
noncomputable def divMainFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, divMainTermFour k p

/-- Summed all-squarefree hit count. -/
noncomputable def nuAllSumFour (k : ℤ) (X : ℕ) : ℝ :=
  ∑ p ∈ admLeFour k X, (nuAllFour k p : ℝ)

/-- Divisor equidistribution hypothesis (analogue of `SignedEquidHypFour`). -/
def DivEquidHypFour (k : ℤ) : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → (1 / 2) * divMainFour k X ≤ nuAllSumFour k X
```

Notes: `divMainTermFour` is an auxiliary per-prime def mirroring
`mainTermFour`/`mainFour` (`Phase15HDBridge.lean:76-87`); `nuAllSumFour`
mirrors `nuSumFour` (`:94-95`) and is needed to state
`DivEquidHypFour`. `DivEquidHypFour` is a plain `Prop` (no
decidability burden), with the same `(1/2)` constant as
`SignedEquidHypFour`; any fixed positive constant would serve §4.

Lemmas compiled in scratch, ready to port (signatures):

| Lemma | Content |
|---|---|
| `mem_allSqfreeDivsFour_iff` | membership ↔ `M ∣ N ∧ N ≠ 0 ∧ Squarefree M ∧ class` |
| `coprime_of_mem_allSqfreeDivsFour` | adm hit ⟹ `Nat.Coprime M (ordFour p)` |
| `not_dvd_ordFour_of_prime_dvd_of_mem_allSqfree` | prime `q ∣ M` (hit) ⟹ `¬ q ∣ d_p` |
| `omegaFour_le_omegaCoprimeFour`, `omegaCoprimeFour_pos_of_omegaFour_pos` | `ω ≤ ω'`, positivity transfer |
| `card_filter_squarefree_coprime_eq_two_pow` | abstract `2^{ω'}` identity, needs `N ≠ 0` |
| `card_eligibleSqfreeDivsFour` | specialization to `N_p`, `d_p` |
| `allSqfreeDivsFour_subset_eligible` | hits ⊆ eligible set (adm) |
| `totient_ordFour_le` | `φ(d_p) ≤ p` (adm) |
| `invTotientFour_le_divMainTermFour` | `1/φ ≤` main term (adm, unconditional) |
| `inv_le_divMainTermFour` | `1/p ≤` main term (adm, unconditional) |
| `two_div_le_divMainTermFour`, `two_div_le_divMainTermFour_of_omegaFour_pos` | `2/p ≤` main term under `ω' ≥ 1` / `ω ≥ 1` |
| `sumInvPrimeFour_le_divMainFour` | summed `Σ1/p ≤ divMainFour` |
| `tendsto_divMainFour_of_tendsto_sumInvPrimeFour` | `Σ1/p = ∞ ⟹ divMain → ∞` |
| `nuAllSumFour_eq_of_forall_zero_gt` | hit-sum eventually constant |
| `exists_gt_of_tendsto_nuAllSumFour` | extraction `∃ p > B` adm, `ν^{all} > 0` |
| `tendsto_nuAllSumFour_of_tendsto_divMainFour_of_DivEquid` | signed-glue |
| `exists_gt_of_DivEquid_of_tendsto_sumInvPrimeFour` | composed chain |

Not recommended for porting:
`tendsto_divMainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour`
(dead abc hypotheses, §3).

---

## 7. Verification evidence (S3 scratch only)

Commands run from the repo root `C:\Users\davea\OneDrive\Desktop\ProofGen`:

- `lake env lean C:\Users\davea\AppData\Local\Temp\opencode\Phase38Scratch.lean`
  → **exit 0, no output** (merged skeleton: all §6 definitions and
  lemmas, the counting identity, and the `N = 0`/admissibility
  examples below). This file imports only
  `ProofGen.Erdos479.Phase36Comp`,
  `Mathlib.Data.Nat.Squarefree`, `Mathlib.Data.Nat.GCD.BigOperators`.
- `lake env lean …\Phase38Counting.lean` → **exit 0** (standalone
  counting identity; only `#check` informational output). Intermediate
  failures during development, now resolved and noted in §2.1:
  unknown constant `Nat.Prime.squarefree` (use `.prime.squarefree`),
  and dependent-elimination failure when `obtain`-destructuring
  `Nat.Coprime` (extract via typed `have`).
- `lake env lean …\Phase38Ex.lean` → **exit 0**, containing:
  `7 ∈ admissibleFourPrimes (4 : ℤ)`, `5 ∈ admissibleFourPrimes (4 : ℤ)`
  (both `norm_num`), and `3 ∈ admissibleFourPrimes (64 : ℤ)` (via
  `((64:ℤ) : ZMod 3) = 1`, `(4 : ZMod 3) = 1` by `decide`).
- `lake env lean …\Phase38Axioms.lean` (scratch copy with
  `#print axioms`) → **exit 0**, output verbatim:

```text
'ProofGen.Erdos479.card_filter_squarefree_coprime_eq_two_pow' depends on axioms: [propext, choice, Quot.sound]
'ProofGen.Erdos479.two_div_le_divMainTermFour_of_omegaFour_pos' depends on axioms: [propext, choice, Quot.sound]
'ProofGen.Erdos479.tendsto_divMainFour_of_tendsto_sumInvPrimeFour' depends on axioms: [propext, choice, Quot.sound]
'ProofGen.Erdos479.exists_gt_of_DivEquid_of_tendsto_sumInvPrimeFour' depends on axioms: [propext, choice, Quot.sound]
'ProofGen.Erdos479.coprime_of_mem_allSqfreeDivsFour' depends on axioms: [propext, choice, Quot.sound]
```

  Standard axioms only (printed as `choice` by this Lean version); no
  `sorryAx` or custom axioms — the scratch contains no `sorry`.
- `python3 C:\Users\davea\AppData\Local\Temp\opencode\phase38_check.py`
  → independent enumeration reproducing §1.2/§2.2 exactly:
  `(k,p) = (4,7)`: `d=3, a=1, φ=2, ω'=4, main=8.0, ν^{all}=8`
  `[1,7,10,13,70,91,130,910]`, `ν^{odd}=4` `[1,7,13,91]`;
  `(4,5)`: `d=2, ω'=3, main=8.0, ν^{all}=ν^{odd}=8`;
  `(64,3)`: `N=0, d=1, ω'=0, 2^{ω'}=1` vs eligible count `0`.

Not run by S3: `lake build` (integrator's obligation after any
integration of §6; per project rules no theorem here is claimed
verified in the repo until that build exits `0` after the final edit).
No repo file was modified by S3; this report is the sole deliverable.
