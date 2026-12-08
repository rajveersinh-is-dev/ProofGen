# Phase 22 (S3) — Signed Hypothesis Red Team

**Scope.** Audit of the signed equidistribution hypothesis and its chain for
Erdős Problem 479, base-4 track: Phase 21 (`νSumFour → ∞ ⟹
ReciprocalFourPrimeSupply ⟹ (solutionSet k).Infinite` for even `k ≠ 0`) and
Phase 20 (`abc + Σ_{p∈P_k} 1/p ⟹ mainFour → ∞`). No Lean files were edited.
Python checks were run against the existing Phase 17/18/21/22 JSON data
(scratch scripts outside the repo; methods in Appendix A).

**Labels.** `[CONFIRMED]` = checked line-by-line in Lean source or elementary
derivation written out here; `[CONSISTENT]` = derivation/heuristic sound but
not formalized (or only finite-data support); `[TENSION]` = possible failure
mode not excluded, no mechanism found; `[FALSE]` = claim refuted by
counterexample/countermodel. Verdicts below use exactly
`CONFIRMED | CONSISTENT | TENSION | FALSE`.

## 0. Executive summary

### 0.1 Verdict counts (21 findings)

| Verdict | Count | IDs |
|---|---|---|
| CONFIRMED | 10 | L1, L2, L3, L5, L6, F1, F3, F4, A1, A4 |
| CONSISTENT | 4 | L4, C3, C6, A3 |
| TENSION | 2 | C4, C5 |
| FALSE | 5 | C1, C2, F2, F5, A2 |
| **Total** | **21** | L1–L6 (logical), C1–C6 (consistency), F1–F5 (factor), A1–A4 (attack) |

### 0.2 Top risk

> **The direct signed hypothesis `νSumFour → ∞` is, qualitatively, the supply
> conclusion in disguise** (L4: informally equivalent to
> `ReciprocalFourPrimeSupply`). The Phase 21 implication is logically sound
> (L1–L3) but repackages hardness rather than reducing it. The ratio form
> `νSum ≥ c·main` adds genuine quantitative content — and that content is
> exactly untested equidistribution that fails iff the hit class is
> main-weighted depleted by `δ̄ > 1 − c` (C5). Current data cannot test it:
> the only true (untruncated) ν/main pairs available are 5–8 small,
> factorization-feasible primes per `k` (A3), while the large-`X` trial data
> miss an estimated 73–84% of expected hits (A1/A2). A secondary fragility:
> the hard-coded `c = 1/2`, eventual-`∀X` form (`SignedEquidHypFour`,
> Phase22SignedEquid.lean:36–37) is sufficient but not minimal (F5) — any
> fixed `c > 0`, and even a limsup form, suffices (F1, F3), and partial
> depletion `δ ∈ (1/2, 1)` would kill the `1/2` form while leaving a
> smaller-`c` form true.

### 0.3 One-paragraph bottom line

The Lean chain `νSum→∞ ⟹ supply ⟹ infinite` has **no quantifier hole**:
bounded-`p` hits cannot fake divergence, because once all terms beyond `B`
vanish the sum is eventually constant (`nuSumFour_eq_of_forall_zero_gt`).
Parseval (`err_p ≥ √(main_p − main_p²)`) does **not** contradict the signed
hypothesis — it kills the old absolute-value clause `err ≤ main/2`, not the
signed clause `ν ≥ main/2`, because `err_p` is an `ℓ¹`-over-characters bound
that loses a `√φ` factor versus the single signed combination defining
`ν_p − main_p` (C1, C2). Under the standard independent-residue model
`νSum/mainSum → 1` in probability with `Var(νSum) ≈ mainSum` (C3), so the
signed hypothesis at `c = 1/2` is heuristically true with failure probability
`≤ exp(−0.153·mainSum)` (Poisson Chernoff). The empirical "attack"
(ν_trial frozen at 1–2 while `main_lb` grows to 2.5–7.2 at `X = 10⁶`) is a
**truncation artifact**, CONFIRMED for the truncated surrogate and FALSE as
evidence against the true hypothesis (A1, A2).

---

## 1. Logical audit (L1–L6)

Notation from `ProofGen/Erdos479/Phase15HDBridge.lean`: `d_p = ordFour p =
orderOf (4 : ZMod p)` (:48); `a_p = discLogFour k p` (:52–54, chosen discrete
log `4^{a_p} ≡ k (mod p)`, junk value `0` outside the existence case);
`bigPrimeDivsFour k p` = prime divisors `q > p`, `q ∤ d_p`, of `4^p − k`
(:57–58); `omegaFour`/`ω(p)` its card (:61); `hitPrimeDivsFour` = those with
`q ≡ a_p [MOD d_p]` (:64–65); `nuFour`/`ν(p)` its card (:68);
`mainTermFour = ω/φ(d_p)` (:76–77); `errFour = φ⁻¹ Σ_{χ≠1}‖T_p(χ)‖`
(:80–83); sums over `admLeFour k X = {p ≤ X admissible}` (:44–45, :86–95):
`mainFour`, `errSumFour`, `nuSumFour`. Admissibility
(`admissibleFourPrimes`, Phase9PrimePairConstruction.lean:40–41):
`p.Prime ∧ 2 < p ∧ ¬(p:ℤ)∣k ∧ orderOf (k : ZMod p) = orderOf (4 : ZMod p)`; and
`p ∈ admLeFour k X ↔ p ≤ X ∧ p ∈ admissibleFourPrimes k`
(`mem_admLeFour_iff`, Phase15:108–110).

### L1 — `νSumFour → ∞ ⟹` hits at arbitrarily large `p` — **[CONFIRMED]**

Theorem `nuSumFour_tendsto_unbounded` (Phase21ErrorBridge.lean:119–134):

```
(h : Tendsto (nuSumFour k) atTop atTop) :
  ∀ B : ℕ, ∃ p : ℕ, B < p ∧ p ∈ admissibleFourPrimes k ∧ 0 < nuFour k p
```

Proof checked: contrapositive assumes `∀ p > B` admissible `⟹ ν(p) ≤ 0`,
hence `= 0` in ℕ (`omega`). Then `nuSumFour_eq_of_forall_zero_gt`
(Phase15:340–352; `Finset.sum_subset` over `admLeFour_mono`, Phase15:112–116)
gives `nuSumFour k X = nuSumFour k B` for all `X ≥ B`, contradicting
`Tendsto.eventually_gt_atTop (nuSumFour k B)` evaluated at `max X B`.

**Bounded-`p` hits cannot fake divergence.** If `ν(p) > 0` only for
`p ≤ B₀`, every admissible term beyond `B₀` is `0`, so the sum is the fixed
finite number `nuSumFour k B₀` for all `X ≥ B₀`. There is no repetition
across `X` (each `p` occurs once in the finset) and no growth-in-`ν(p)` at
fixed `p` can help (the sum stops acquiring terms). This is the exact
uniformity point the audit was asked to check: **no hidden uniformity issue** —
divergence forces a *new prime* `p > B` for every `B`, which is precisely the
supply quantifier.

### L2 — A hit at `p` gives a supply divisor — **[CONFIRMED]**

`exists_prime_of_zero_lt_nuFour` (Phase15:179–189): `0 < ν(p)` gives
`q ∈ hitPrimeDivsFour`, hence `q.Prime ∧ p < q ∧ (q:ℤ) ∣ 4^p − k ∧
q ≡ a_p [MOD d_p]` (the `¬ q ∣ d_p` component is dropped; supply does not
need it). `reciprocalFourPrimeSupply_of_tendsto_nuSumFour`
(Phase21:138–146) assembles `⟨p, q, discLogFour k p, …⟩` and the tuple was
checked field-by-field against `ReciprocalFourPrimeSupply`
(Phase9:468–472): `B < p ∧ p < q ∧ p.Prime ∧ q.Prime ∧ 2 < p ∧ a < ord_p(4) ∧
4^a ≡ k ∧ q ∣ 4^p−k ∧ q ≡ a [MOD ord_p(4)]`. The two non-obvious fields use
`discLogFour_spec` (Phase15:118–128, gives `a_p < d_p ∧ 4^{a_p} ≡ k` under
admissibility; the junk-value branch of `discLogFour` is never invoked
outside admissibility) and the projections of `hpAdm` (`hp`, `hp2`).
No uniformity in `p` is needed: one `q` per `p` suffices, and `ν(p)` may grow
arbitrarily with `p` without harming the argument.

### L3 — Supply ⟹ infinite, even `k ≠ 0` — **[CONFIRMED]**

`solutionSet_infinite_of_tendsto_nuSumFour` (Phase21:152–156) is the
composition with `reciprocalFourPrimeSupply_implies_infinite` (Phase9:545–549).
Scope note: `Even k` and `k ≠ 0` are used **only** in this final step; the
supply bridge `νSum→∞ ⟹ ReciprocalFourPrimeSupply` (Phase21:138) carries no
hypothesis on `k` (vacuously fine: for `k ∈ {−1,0,1}` the admissible set is
finite by Phase9:384–461, so `νSum→∞` is simply false there).

### L4 — Reverse direction: supply is qualitatively equivalent to `νSum→∞` — **[CONSISTENT]**

Not formalized in Phase 21 (only the forward direction above). Informal
derivation, checked here: a supply witness `(p,q,a)` has `q ≡ a (mod d_p)`,
`p < q`, `d_p ≤ (p−1)/2 < q`, `d_p > 0`. Any common divisor of `a` and `d_p`
divides `q`, hence is `1` or `q`; it is `≤ d_p < q`, so `gcd(a,d_p) = 1`.
Then `ord_p(k) = ord_p(4^a) = d_p / gcd(d_p,a) = d_p` and `p ∤ k`
(`4^a ≡ k`, `4` a unit mod `p`), i.e. `p` is admissible; the discrete log is
unique in `[0,d_p)`, so `a = discLogFour k p`; and `q ∈ bigPrimeDivsFour`
(`¬ q ∣ d_p` since `0 < d_p < q`), so `ν(p) ≥ 1`. Unbounded such `p` give
`νSum(X) ≥ #{hits ≤ X} → ∞` by monotonicity. **Consequence:** `Tendsto
nuSumFour` is not a weaker analytic input than supply — it is supply
rephrased (one direction Lean-proved, the other elementary but unwritten).
This does not flaw L1–L3; it means the direct signed hypothesis (F4) should
not be marketed as reduced difficulty. The *ratio* form (§3) is genuinely
stronger than supply and is where the analytic content lives.

### L5 — Phase 20 chain: `abc + Σ1/p ⟹ mainFour → ∞` — **[CONFIRMED]** (conditional)

`tendsto_mainFour_of_abcConjecture_of_tendsto_sumInvPrimeFour`
(Phase20AbcBridge.lean:233–240) composes, with quantifiers as stated:

1. `omegaFour_pos_eventually_of_abcConjecture` (:89–93 ← `abcConjecture_imp_abcPow10`
   :48–85, Phase 19): `k ≠ 0 → ∃P₀ ∀p ≥ P₀ admissible → 0 < ω(p)`.
2. `tendsto_sumInvTotientFour_of_tendsto_sumInvPrimeFour` (:178–181) from
   termwise `1/p ≤ 1/φ(d_p)` (`inv_le_invTotientFour` :144–163, via
   `φ(d_p) ≤ d_p ∣ (p−1)/2`).
3. `tendsto_mainFour_of_eventually_omegaFour_pos_of_tendsto_sumInvTotient`
   (Phase15:600–609) from `1/φ(d_p) ≤ main_p` when `ω(p) ≥ 1`
   (`invTotientFour_le_mainTermFour`, Phase15:531–540) plus the prefix
   comparison (:552–596).

All three inputs (`AbcConjecture`, `Σ_{P_k}1/p` divergence, and the Phase 19
`AbcPow10` bridge) are explicit hypotheses; nothing is smuggled. `k ≠ 0` is
required at step 1.

### L6 — Ratio hypothesis ⟹ `νSum→∞` (Phase 22 module present at audit time) — **[CONFIRMED]**

`SignedEquidHypFour k := ∃ X₀, ∀ X ≥ X₀, (1/2)·mainFour k X ≤ nuSumFour k X`
(Phase22SignedEquid.lean:36–37) and
`tendsto_nuSumFour_of_tendsto_mainFour_of_signed` (:40–49): given
`Tendsto mainFour`, for `b` choose `X` with `mainFour X ≥ 2b` and `X ≥ X₀`;
then `nuSum ≥ main/2 ≥ b`. Proof is correct as written (`linarith` closes).
The complete chain (:53–61) is `abc + Σ1/p + signed ⟹ infinite` (even `k≠0`)
via L5 + L1–L3. Audit note: the `1/2` and the eventual-`∀X` quantifier are
stronger than necessary — see F1/F3/F5.

---

## 2. Consistency with Parseval (C1–C6)

Exact per-prime identity (Phase15:194–324): `|ν_p − main_p| ≤ err_p`, in
particular `main_p − err_p ≤ ν_p` (`mainTermFour_sub_errFour_le`), summed:
`mainFour − errSumFour ≤ nuSumFour` (`mainFour_sub_errSumFour_le_nuSumFour`,
Phase15:331–337). The signed deviation is the single combination
`ν_p − main_p = φ⁻¹ Σ_{χ≠1} χ(a_p)⁻¹ T_p(χ)`.
Parseval lower bound (Phase21:167–170, hypothesis `ω(p) ≤ φ(d_p)`):
`err_p ≥ √(main_p − main_p²)`, proved via
`Σ_χ‖T_χ‖² = φ·#{equal-class pairs} ≥ φ·ω` minus the trivial character.

### C1 — "Parseval contradicts `νSum ≥ mainSum/2`" — **[FALSE]**

`err_p` is `φ⁻¹Σ_{χ≠1}|T_p(χ)|` — an `ℓ¹` norm over **all** nontrivial
characters, i.e. total class imbalance. `ν_p − main_p` is **one** signed
linear functional of the same vector. Parseval forces
`Σ_b (N_b − main_p)²`-scale imbalance `≳ main_p` (equivalently
`err_p ≳ √main_p`), but the `a_p`-component can still be `≈ −main_p` (i.e.
`ν_p = 0`, deviation `-main_p`, whose absolute value `main_p ≪ √main_p ≪
err_p` when `main_p < 1`). Concrete consistent examples (Phase 21 S1,
certified factorizations): `k=14, p=11`: `φ=4, ω=1`, the unique divisor is a
hit, `ν=1`, `main=1/4`, `err=3/4` (ratio 3) — signed deviation `+3/4`;
`k=20, p=11`: same shape, non-hit, `ν=0`, deviation `−1/4`, same `err`.
Both coexist with `err ≥ √(main−main²)`. Random-model scale:
`err_p ≈ 0.886·√ω_p` while `sd(ν_p − main_p) ≈ √main_p = √(ω_p/φ_p)` —
the triangle-inequality bound defining `err_p` loses a factor `≈√φ_p` of
cancellation across `χ`. Hence signed needs cancellation *within* the
`χ`-sum and *across* `p`; Parseval neither supplies nor forbids it.

### C2 — "Signed follows from `main − err ≤ ν` + Parseval" — **[FALSE]**

When `main_p < 1`, Parseval gives `err_p ≥ √main_p ≫ main_p`, so
`main_p − err_p < 0 ≤ ν_p`: the proved inequality is vacuous as a lower
bound. Summed, `Σ√main_p` is observed to be `11–14×` `Σmain_lb` at
`X = 10⁵` (Phase21 proxy), so `mainSum − errSum` is deeply negative and
carries no information about `νSum`. The signed hypothesis is equivalent to
`Σ_p (ν_p − main_p) ≥ −(1−c)·mainSum` — a statement about the *signed*
error sum, strictly weaker than `errSum ≤ (1−c)·mainSum` (which Parseval
heuristically refutes) and not derivable from `errFour` alone. (Formal
countermodel: A4.)

### C3 — Random-residue model: `νSum/mainSum → 1` in probability — **[CONSISTENT]**

Model A (condition on the actual `ω_p`): residues of the `ω_p` prime
divisors mod `d_p` i.i.d. uniform over the `φ_p` unit classes. Then
`ν_p ~ Binomial(ω_p, 1/φ_p)`, `E ν_p = main_p`,
`Var(ν_p) = main_p(1 − 1/φ_p)`. Summing independent `p` with
`M = mainSum(X)`: `E νSum = M`, `Var(νSum) ≤ M`, so by Chebyshev
`P(|νSum/M − 1| ≥ 1/2) ≤ 4/M → 0`; Poisson approximation
(`main_p ≪ 1` typically, `ν_p ∈ {0,1}` mostly) gives the sharper
`P(νSum ≤ M/2) ≤ exp(−0.1534·M)` (Chernoff exponent `1 − a + a·ln a` at
`a = 1/2`). Model B (random `ω_p`, Poisson thinning) gives the same
conclusion provided `Σ λ_p/φ_p² ≪ (Σ λ_p/φ_p)²`, which holds since
`φ_p = 1` occurs only finitely often (`d_p ∈ {1,2} ⟹ p ∣ 15`-type finiteness:
`{p : φ(d_p) ≤ Φ}` is finite for each `Φ`). Cross-`p` correlations (shared
`q` dividing two values `4^p−k`, `4^{p'}−k`) inflate variance by some factor
`κ`; Chebyshev still gives concentration whenever `κ = o(M)`. Failure of
concentration requires `Var ≍ M²`, i.e. a single global factor moving all
`p` together — that is precisely a systematic bias (C5), not fluctuation.
This is a heuristic consistency statement, not a theorem about `4^p−k`.

### C4 — Concentration at currently reachable `M` — **[TENSION]**

At `X = 10⁶`, `M_lb = 2.53–7.19` (Phase 17): `sd/M ≈ 0.35–0.59` using
`ω_lb`, `0.43–0.79` using `ω_trial` (Python check, Appendix A). Exact
Poisson `P(Poisson(M) < M/2)` at these `M` is `0.07–0.32`. So ratios below
`1/2` at accessible `X` are ordinary fluctuations of a `M ≈ O(1)` count,
and the eventual statement (`∃X₀ ∀X ≥ X₀`) is only meaningful once
`M(X) → ∞` — which via Phase 20 grows at best like `S(X) = Σ1/φ(d_p)`,
observed `1.66–3.26` at `10⁶` and growing roughly log-log. The `X₀` in
`SignedEquidHypFour` may be astronomically large; nothing in finite data
can confirm the eventual quantifier. Not a contradiction — an evidence gap.

### C5 — Systematic Chebyshev-type depletion of the `a_p` class — **[TENSION]**

Write hit-class probabilities as `(1 − δ_p)/φ_p` with depletion `δ_p`;
then `E νSum = Σ(1−δ_p)main_p`, and signed at level `c` holds iff the
main-weighted `δ̄ ≤ 1 − c`. Ratio `→ 0` requires `δ̄ → 1`: near-total
avoidance of one unit class out of `φ_p ≫ 1`, cumulatively over all `p`.
Algebraic constraints on `q ∣ 4^p − k` (checked individually):

- `q > p > d_p` and `q ∤ d_p` automatically, so `q` ranges over **unit**
  classes mod `d_p` — the same set containing `a_p` (`gcd(a_p,d_p)=1`,
  `discLogFour_coprime`, Phase15:143–147). No parity/modular exclusion:
  `a_p` unit ⟺ hit condition is a legitimate unit class.
- Divisibility is `4^p ≡ k (mod q)`, i.e. `p ≡ a_q (mod ord_q 4)` where
  `a_q` is the discrete log of `k` base 4 mod `q`. This constrains `p`
  modulo `ord_q 4`; it imposes **no** condition on `q` as an integer
  modulo `d_p` beyond `q` prime. The two discrete logs (`a_p` mod `p`,
  `a_q` mod `q`) are linked only through the hit congruences themselves.
- `4` is a square, so `(4|q) = 1` always and `ord_q 4 ∣ (q−1)/2`: no
  mod-4/8 exclusion of `q` classes. Mod `e ∣ d_p`, `a_p mod e` is fixed by
  `k mod p`, and `q mod e` by reciprocity-type conditions on `q` — no
  identity forcing `q ≢ a_p (mod e)`.
- Hits do occur (A3 complete records: e.g. `k=36, p=11,47,61`), refuting
  any per-`p` algebraic exclusion.

What is **not** excluded: a global bias mechanism (genus/quadratic
characters of `T_p(χ)` systematically negative against `χ(a_p)⁻¹`, in the
style of Chebyshev's prime-race bias). Prime-race bias is typically
`O(√M)` — fluctuation scale, giving `δ̄ → 0` — whereas falsifying signed
needs bias `≍ M`. No known theorem gives either; excluding `δ̄ > 1/2` on
the main-carrying tail *is* the equidistribution content. Verdict TENSION:
abstractly possible (A4), mechanistically unmotivated (C6), empirically
untestable at scale (A1/A2).

### C6 — No-bias symmetry heuristic — **[CONSISTENT]**

The class `a_p` is distinguished only as `log_4 k (mod p)`. The map
`k ↦ k^u (u ∈ (Z/d_p)^×)` permutes unit classes and sends `a_p ↦ u·a_p`;
a universal heuristic that is class-symmetric for each fixed `k^u` cannot
single out `a_p` for depletion without also positing the same
anti-correlation for every conjugate target — i.e. a correlation between
`q mod d_p` and `log_p k` with no algebraic channel (C5 list). This is an
argument from absence of mechanism, hence CONSISTENT not CONFIRMED.

---

## 3. Factor audit (F1–F5)

Hierarchy, strongest → weakest (all implications `⟹ supply` for even `k≠0`
via L1–L3):

| Form | Statement | Needs `main→∞`? | Status |
|---|---|---|---|
| (i) | `Tendsto νSumFour atTop atTop` | **No** | Formalized (Phase21:152) |
| (ii) | `∃c>0, ∃X₀, ∀X≥X₀: νSum ≥ c·main` | Yes | `c=1/2` formalized (L6); general `c` same proof |
| (iii) | `∃c>0, ∀B, ∃X≥B: νSum(X) ≥ c·main(X)` (limsup ratio) | Yes (+monotonicity) | Informal (F3) |
| (iv) | `∃X₀, ∀X≥X₀: errSum ≤ (1−c)·main` | Yes | Stronger than (ii); heuristically false (Parseval) |

### F1 — Any fixed `c > 0` in (ii), plus `main→∞`, suffices — **[CONFIRMED]**

Proof: `νSum(X) ≥ c·main(X)` eventually and `main(X) → ∞` give
`νSum(X) ≥ c·T` for `main(X) ≥ T/c`; squeeze gives `νSum → ∞`, then L1–L3.
The L6 proof (`hm (2*b)`) generalizes verbatim (`hm (b/c)`). The threshold
`2·nuSum(B)` in `hdPrimeHalf_unbounded` (Phase15:366) becomes
`nuSum(B)/c`: larger `X`, same argument, for every fixed `c > 0` (even
`c = 10⁻¹⁰⁰`). `c` may depend on `k`, must not depend on `X`.

### F2 — Ratio (ii) alone, without `main→∞`, implies supply — **[FALSE]**

Sequence countermodel: `mainSum ≡ νSum ≡ 1` satisfies `ν ≥ c·main` for
`c ≤ 1` eventually, but `νSum` is bounded, so L1 fails and no supply follows
(the implication "ratio ⟹ Tendsto νSum" is false without divergence of
`main`; arithmetically, `main` bounded is consistent with
`Σω_p/φ_p` converging even though `P_k` is infinite). Hence in the
ratio route `main→∞` is **essential**, and it is exactly what Phase 20
supplies from `abc + Σ1/p` (L5). Given the *direct* form (i), `main→∞` is
not needed at all (F4).

### F3 — Limsup form (iii) also suffices — **[CONFIRMED]** (informal, unwritten in Lean)

`mainFour` and `nuSumFour` are monotone in `X` (`admLeFour_mono` +
nonnegative terms; `mainFour_nonneg` Phase15:422–424). Given `T`, pick `B`
with `main(B) > T/c` (`main→∞`); (iii) gives `X₁ ≥ B` with
`ν(X₁) ≥ c·main(X₁) ≥ c·main(B) > T`; monotonicity of `νSum` extends this to
all `X ≥ X₁`, i.e. `νSum → ∞`. Form (iii) is strictly weaker than (ii):
the ratio may dip below `c` infinitely often. The classical
`liminf νSum/main > 0` is equivalent to (ii) (when `main > 0` eventually,
which `main→∞` gives) but `Filter.liminf` with real division is poor
Lean packaging; the `∃c>0` eventual-inequality form (division-free) is the
cleaner formalization, and (iii) is the most robust analytic target.

### F4 — Direct `νSum→∞` is the cleanest formalizable hypothesis; `main` not needed — **[CONFIRMED]**

`Filter.Tendsto (nuSumFour k) Filter.atTop Filter.atTop` uses only existing
definitions, is already the hypothesis of
`solutionSet_infinite_of_tendsto_nuSumFour` (Phase21:152–156), and bypasses
Phase 20 (`abc`, `Σ1/p`) entirely *as a formal implication*. Caveats: (a) by
L4 it is qualitatively equivalent to supply, so the bypass is cosmetic
regarding difficulty; (b) as an *analytic* target it is less structured than
(ii)/(iii) (no comparison scale), and it does not follow from `main→∞`
alone. Formalization cost today: zero (done). Analytic plausibility ranking
is reversed: (iii) > (ii) > (i) as targets, (i) > (ii) > (iii) as packages.

### F5 — "`c = 1/2`, eventual `∀X`, is the minimal sufficient form" — **[FALSE]**

Refuted by F1 (any `c>0`), F3 (limsup weaker), F4 (direct weaker still).
Practical risk of hard-coding `1/2`: a partial depletion
`δ̄ ∈ (1/2, 1)` (C5) makes `SignedEquidHypFour` false while
`∃c>0` ratio form with `c = 1−δ̄` remains true and sufficient; infinitely
many dips below `1/2` likewise kill the eventual-`∀X` form but not (iii).
Recommendation: parameterize by `∃c>0` (or use (iii)) in any revision;
keep `1/2` only as a named normalization. Sharpness: `c = 0` is vacuous
(`νSum ≥ 0`), and for the absolute form (iv) the boundary `c_err = 1`
(`err ≤ main`) is sharp as a *proof shape* (countermodel
`main_p = err_p = 1, ν_p = 0` satisfies `main−err ≤ ν` with no supply —
Phase 21 S1 §4.1). Note form (iv) ⟹ (ii) via summed `main−err ≤ ν`, but not
conversely (C2); (iv) is heuristically false for every fixed margin by the
Parseval mechanism, so weakening `1/2 → c` inside (iv) does not rescue it —
the gain comes from dropping absolute values, not from tuning constants.

---

## 4. Attack (A1–A4)

### 4.1 Data inventory (keys inspected)

`research/phase17/computational/phase17_hd_divergence2.json` (44.5 MB):
top keys `parameters, run_info, per_k`; `per_k[k]` for
`k ∈ {18, 36, 10, −30, −6}` (all even, nonzero) has `summary_at_xmax`,
`checkpoints` (`X ∈ {10³,…,10⁶}` with `S, main_lower_bound,
main_trial_lower, main_complete, nu_sum_trial, nu_sum_complete`, hit counts)
and `records` (`p, d, a, phi_d, omega_trial, nu_trial, complete, omega,
nu, omega_lb, …`). Trial = prime divisors `q ≤ 10⁶` only.
`research/phase21/computational/phase21_equidistribution_proxy.json`:
same `k ∈ {18,36,10}`, `X ≤ 10⁵`, `Q = 10⁶` truncated proxy with
`nu_q_sum, main_q, main_lb`, deviation/L² ratios.
`research/phase22/computational/phase22_nusum.json` (sibling S2, present at
audit time): staged/fixed-`Q` ratios at `X = 10⁶`, cross-checked exactly
against Phase 17 (`nu` mismatches 0).
`research/phase18/.../phase18_hd_divergence_two.json` is the **base-2**
track (`d_p = ord_p 2`, `k ∈ {−3,5,9,27,−7}`): analogous frozen trial
counts (`ν_trial = 5,1,2,1,1` vs `main_lb = 3.69,2.05,2.59,2.01,4.06` at
`10⁶`) — same truncation phenomenon, but not evidence about the base-4
signed chain audited here.

### 4.2 Numbers (Phase 17, recomputed by script; formulas in Appendix A)

At `X = 10⁶` (trial hits are all at `p ≤ 137`):

| k | adm | ν_trial | main_trial | ν_t/main_t | main_lb | ν_t/main_lb | ν_complete | main_complete | ν_c/main_c | complete n | max trial-hit p |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 18 | 15296 | 1 | 1.243 | 0.804 | 2.534 | 0.395 | 1 | 1.261 | 0.793 | 7 | 137 |
| 36 | 31267 | 2 | 4.427 | 0.452 | 7.189 | 0.278 | 3 | 3.090 | 0.971 | 6 | 47 |
| 10 | 17139 | 1 | 1.754 | 0.570 | 2.912 | 0.343 | 1 | 1.070 | 0.935 | 5 | 13 |
| −30 | 16887 | 2 | 1.572 | 1.272 | 3.500 | 0.571 | 2 | 1.722 | 1.161 | 6 | 79 |
| −6 | 17452 | 1 | 2.182 | 0.458 | 3.385 | 0.295 | 1 | 1.851 | 0.540 | 8 | 5 |

Ratios `ν_trial/main_lb` decline monotonically over checkpoints
`10³ → 10⁶` (e.g. k=36: `0.395 → 0.278`; k=−6: `0.404 → 0.295`) because
`ν_trial` never increments after `X = 10³` while `main_lb` grows.
Phase 21 proxy at `X = 10⁵`: `ν_Q/main_Q = 0.81, 0.46, 0.58` (k=18,36,10),
L² ratios `8.31, 7.76, 5.84`. Phase 22 S2 staged ratios at `10⁶`:
`0.42, 0.30, 0.34, 0.30, 0.59` (only k=−30 ≥ 1/2) — same frozen numerators.

### A1 — Truncated surrogate ratio `→ 0` — **[CONFIRMED]** (for the surrogate)

With `Q = 10⁶` fixed, trial hits require `p < q ≤ Q`, so `ν_trial(X)`
is bounded in `X` (already saturated: last trial hit at `p ≤ 137` for every
`k`), while `main_lb(X) ≥ Σ_{incomplete p ≤ X} 1/φ_p → ∞` would follow from
`S(X) → ∞`. Hence `ν_trial/main_lb → 0` in the hybrid surrogate — the
attack **succeeds as a statement about truncated data**, and any report
quoting `ν_trial/main_lb < 1/2` at `10⁶` (4 of 5 values of `k`) is
literally correct about that hybrid ratio. The increments explain the
freeze without any depletion: `main_trial` grows by only
`0.21–0.81` from `10³` to `10⁶`, so under truncated equidistribution itself
`P(no new trial hits) = exp(−Δ) ≈ 0.44–0.81` per `k`.

### A2 — "Truncated decline refutes true signed hypothesis" — **[FALSE]**

`ν_trial/main_lb` is a ratio of two lower bounds moving in opposite
directions: numerator omits all hits with `q > 10⁶`; denominator
(`ω_lb = ω_trial + 1_{rem>1}`) counts only **one** omitted prime factor per
incomplete `p`. Missing expected hits in the cofactor are of order
`S(X) = Σ1/φ_p` at minimum (`S(10⁶) = 1.66–3.26`, comparable to the
`main_lb/2` thresholds `1.27–3.59`), and heuristically much larger:
`E[ω_rem(p)] ≈ loglog(4^p) − loglog(10⁶)`, giving heuristic true main sums
at `10⁶` of `7.9, 16.2, 9.0, 9.3, 9.0` (k=18,36,10,−30,−6; random-integer
`Eω_p ≈ ln p − lnln p + lnln 4` summed over the actual admissible records)
vs `main_trial = 1.24–4.43` — a capture fraction of only **16–27%** of
expected hits. Under true equidistribution one expects
`ν_true(10⁶) ≈ 8–16` per `k`, of which trial division sees `1–2`. The
decline in A1 is therefore **predicted by truncation**, not by depletion;
using it against the hypothesis is a category error. Correct comparisons:
same-truncation `ν_trial/main_trial` (table, col. 5: `0.45–1.27`, Poisson-
consistent at these `M`) and complete-record ratios (A3).

### A3 — Complete-record true ratios — **[CONSISTENT]**

The only untruncated `ν/main` pairs in the data are the
factorization-complete records: **5–8 primes per `k`**, all `p ≤ 827`
(last complete `p`: 479, 61, 677, 419, 827), with ratios
`ν_complete/main_complete = 0.54–1.16` (table) — all five `≥ 1/2`, mean
near 1. This supports the signed hypothesis and opposes depletion, weakly:
`M_complete ≈ 1.1–3.1` gives `sd ≈ 1–1.8`, so each ratio is within ~1 sd of
1, and completeness selects for small/smooth cofactors (small `p`, small
`φ`), biasing `main_p` upward relative to the tail. Five `k` × ~6 primes
cannot decide an asymptotic main-weighted statement, but the direction is
anti-depletion, and hit primes include `p = 137, 79, 61, 47, 23, 13, 11, 5`.

### A4 — Abstract avoidance countermodel — **[CONFIRMED]** (as sequence model; realizability open)

Take abstract data `φ_j → ∞` with `Σ1/φ_j = ∞`, `ω_j = 1`, `ν_j = 0`
(single divisor in a non-`a_p` class), `err_j = (φ_j−1)/φ_j`. Then
`mainSum = Σ1/φ_j → ∞`, `ω_j ≥ 1` (abc-type input satisfied), per-prime
`main_j − err_j = (2−φ_j)/φ_j ≤ 0 = ν_j`, Parseval
`√(main_j(1−main_j)) ≤ err_j`, and `err_j ≤ (φ_j−1)·main_j` all hold —
yet `νSum = 0`. So **signed does not follow** from the formal definitions +
`main→∞` + `ω≥1` + Parseval/orthogonality bounds; it is an independent
equidistribution input. What the attack does *not* produce: realizability
of such avoidance by actual prime divisors of `4^p − k` across all `p`
simultaneously (cross-`p` coupling `q ∣ 4^p−k ⟺ p ≡ a_q mod ord_q 4`,
C5). No arithmetic counterexample is claimed; the model delimits what must
be proved.

---

## 5. Recommendations (no Lean edits made)

1. **Keep the direct theorem, label its strength honestly.** Phase 21's
   `νSum→∞ ⟹ infinite` is the cleanest formal package (F4), but cite it as
   supply-equivalent (L4), not as an analytic reduction.
2. **Parameterize the ratio hypothesis** by `∃c>0` and preferably the limsup
   form (iii) (F1, F3, F5); hard-coded `1/2` + eventual-`∀X` is fragile to
   partial depletion and to infinitely many dips.
3. **Do not revive absolute-error forms** (iv) at any fixed margin: Parseval
   kills the shape, not just `1/2` (C2, F5).
4. **Reporting discipline for computations:** always pair same-truncation
   quantities (`ν_trial/main_trial`, `ν_Q/main_Q`) and report complete-record
   ratios separately with their `n` and selection bias; never present
   `ν_trial/main_lb` as an estimate of `νSum/mainSum` (A1/A2). State the
   `Q`-capture fraction when quoting hit counts.
5. **The missing mathematics is unchanged and now sharply located:**
   equidistribution (or non-depletion, `δ̄ ≤ 1−c`) of prime divisors of
   `4^p − k` modulo the varying `d_p`, on the tail carrying `mainSum`.
   `abc + Σ1/p` (Phase 20) supplies only `mainSum → ∞`; GRH/Chebotarev in
   fixed fields do not address the divisor set (Phase 21 S3, §4.2 of
   PHASE21_EQUIDISTRIBUTION_AUDIT.md). Any future claim to have closed (ii)
   must exhibit control of `Σ_p(ν_p − main_p)` from below at scale `mainSum`,
   not via `errFour`.

## Appendix A. Methods and reproducibility

- **Lean sources read in full:** `Phase21ErrorBridge.lean` (346 lines),
  `Phase20AbcBridge.lean` (242), `Phase15HDBridge.lean` (611, definitions
  and bridge lemmas), `Phase9PrimePairConstruction.lean:40–41,460–549`,
  `Phase22SignedEquid.lean` (130, present at audit time).
  `lake build` was **not** run (no Lean edits in this deliverable); the
  Phase 21 verification report records `lake build` exit 0 (8320 jobs) and
  its axiom audit lists the signed theorems under standard axioms only
  (`research/phase21/computational/axiom_audit_phase21.txt:643–648`).
- **Python checks** (scratch, standard library; JSON keys as in §4.1):
  checkpoint ratio tables and hit-`p` lists from Phase 17 `records`;
  binomial moments `M, Var = Σω(1/φ)(1−1/φ)` for `ω ∈ {ω_lb, ω_trial}` at
  `X = 10⁵, 10⁶`; exact Poisson `P(X < M/2)` and tail-increment
  `exp(−Δmain)` probabilities; heuristic `Eω_p = ln p − ln ln p + ln ln 4`
  main sums (labeled heuristic wherever used); a 2000-replication
  conditional-binomial simulation at `X = 10⁶` (fraction of
  `ratio < 1/2`: 0.06–0.26 across `k`, consistent with the Poisson table).
  Phase 22 S2 JSON values were cross-read, not recomputed.
- **What was not done:** no new factorizations, no Lean proof or edit, no
  claim that any open hypothesis (`AbcConjecture`, `Σ_{P_k}1/p` divergence,
  signed equidistribution) is proved. Erdős 479 remains open; this report
  audits conditional implications and evidential quality only.
