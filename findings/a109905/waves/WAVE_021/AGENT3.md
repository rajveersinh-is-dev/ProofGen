## A109905 Wave 21, Agent 3 — Hypothesis Audit: BFI (1986) Thm 10 and Chen (1978)

### 1. BFI (1986), Theorem 10

The usable form of the theorem is: for ε > 0, A > 0, a fixed nonzero integer `a`, and a well-factorable weight sequence `λ_q` supported on squarefree `q ≤ Q = x^{4/7−ε}` with `(q,a) = 1`,

`∑_q λ_q (π(x;q,a) − π(x)/φ(q)) ≪_{A,ε,a} x (log x)^{-A}`.

**(a) Coprimality.** `gcd(a,q) = 1` is exactly the hypothesis the character orthogonality needs; when `gcd(a,q) > 1` the progression contains only primes dividing `q`, i.e. `O(τ(q))` primes total. In our congruence `a ≡ −k_2^{-1} b (mod q)`, `b = (k_1−k_2)(1+k_1k_2)`, so `gcd(a,q) = 1` iff `gcd(k_2b, q) = 1` after stripping `gcd(k_1,k_2)`. Primes `p | k_2b` (all `≤ (log X)^8`) therefore contribute only `O(1)` exceptions and may be deleted from the support.

**(b) Dependence on `|a|`.** The published statement is for fixed `a`; the constant is subscripted by `a`. In our problem `a = a(q)` varies with `q ≤ X^{1/2}`, with least residue possibly as large as `q`. The dispersion sums are controlled by `τ(|a|) ≪ τ(q)`, so polynomial dependence would be harmless against `(log x)^{-A}`; super-polynomial dependence would be fatal. Since the paper does not state uniformity, this is a **CITATION_GAP** requiring inspection of the proof.

**(c) Well-factorability.** Iwaniec's linear-sieve weights are the canonical well-factorable example (convolutions `α*β` with `α` on `d ≤ D^{1/2}`). One must also check BFI's side conditions: squarefree support, a divisor bound `|λ_q| ≤ τ(q)^C`, and `λ_q = 0` unless `(q, k_2b) = 1`.

**(d) Conclusion.** Hypotheses (a), (c) hold; (b) is the only real gap.

### 2. Chen (1978), `8 → 7.8342`

Chen's double sieve with switching and Buchstab iteration uses level `x^{1/2−ε}`, i.e. Bombieri–Vinogradov, **not** level `> 1/2`. The `7.8342` is an optimisation constant of the linear-sieve bounds, independent of any `4/7` input. The hypotheses needing verification for our varying shift `b` are: (i) `gcd(b,q) = 1` on the support of `λ_q`; (ii) the reversed progression's shift is also coprime to its modulus; (iii) uniformity in `a` for `|a| ≤ q`. For BV, (iii) is automatic: the large-sieve/character argument gives a bound independent of `a` once `gcd(a,q) = 1`. The numerical transfer `7.8342 → 25.53%` for this exact pair-sieve configuration is not contained in the citation and I cannot verify it: **CITATION_GAP** on the arithmetic, **PROVED** for the level requirement.

### 3. Verdicts

| Claim | Route | Verdict |
|---|---|---|
| `≥ 25.0%` | BV, level 1/2 | **PROVED** (unconditional, given the elimination identity) |
| `≥ 25.53%` | Chen, BV-only | **CITATION_GAP** (level sufficient; constant transfer unverified) |
| `≥ 28.57%` | BFI Thm 10 | **CITATION_GAP** (uniform `a`-dependence in the constant) |
| `≥ 29.27%` | BFI Thm 10 | **CITATION_GAP** (same) |

**Outcome B (100%): not bridged.** These are positive-density lower bounds; `25% → 28.57%` or `29.27%` improves the density but leaves the complement of density `> 70%` untouched, and no density below `1` yields pointwise `a(n) > 0`.

### Summary
1. BV-only `25%` is unconditional; the coprimality stripping is sound and costs only `O(1)` primes.
2. Chen's `7.8342` sits strictly inside BV `1/2−ε`; its `25.53%` transfer is a citation gap, not a level obstruction.
3. BFI's `4/7` applies structurally, but the constant's uniformity in `|a|` is unstated; `28.57%`/`29.27%` are conditional on that check, and none bridges Outcome B.