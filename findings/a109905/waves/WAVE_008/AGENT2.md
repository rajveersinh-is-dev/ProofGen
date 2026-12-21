# A109905 Wave 8 Agent 2 — Strict Hypothesis Audit

**Targets:** Pan (1978), Chen (1978), Fouvry–Grupp (1986), Wu (2004).
**Chain under audit:** 25.0% → 25.5% → 28.1% → 29.27% → 50.0%.

## 1. BFI (1986) and the varying residue class

The objection that `a p + b ≡ 0 (mod d)` is “not a fixed integer residue class `a_0`” is a correct description but not, by itself, fatal. BFI (Acta Math. 1986, Thms 1–3) is a Bombieri–Vinogradov-type statement with the residue dependence kept as

  Σ_{q ≤ Q} max_{(a₀,q)=1} |π(X;q,a₀) − li(X)/φ(q)| ≤ X/(log X)^A

(and a bilinear-form version for well-factorable weights). The maximum over all reduced `a₀` is exactly what absorbs a class varying with `q`.

What is *not* absorbed is the modulus arithmetic. The needed reduction is elementary: since `gcd(a,b) = 1`, any prime `ℓ | a` with `ℓ | d` forces `b ≡ 0 (mod ℓ)`, a contradiction, so effective `d` are coprime to `a`. For `gcd(b,d) = 1` the class is `a₀(d) = −b a⁻¹ mod d`, which is reduced; if `ℓ | gcd(b,d)`, the class is `0 mod ℓ` and contributes only O(1) primes. Hence

  Σ_{d ≤ D} E(X;d,a₀(d)) ≤ O(1) + Σ_{d ≤ D} max_{(a₀,d)=1} E(X;d,a₀).

That is a complete elementary argument (**PROVED**). Invoking BFI afterwards, however, needs two hypotheses that are *not* proved in the write-up: (i) `d` stays within that theorem's level-of-distribution range, and (ii) the sieve weights `λ_d` are **well-factorable**, which is precisely the hypothesis of BFI's analytic version. Both are **CITATION_GAP** until checked against exact theorem numbers and the actual weight construction.

## 2. BV-only route: Pan, Chen, Bombieri–Davenport

Standard BV *is* uniform in the residue class: for every `A` there is `B` with

  Σ_{q ≤ X^{1/2}(log X)^{−B}} max_{(a₀,q)=1} |π(X;q,a₀) − li(X)/φ(q)| ≤ X/(log X)^A.

So “arbitrary varying residues” is **not** an obstruction for BV: YES, BV tolerates `(a₀,q) = 1` with `a₀` depending on `q`. The 25.0% → 25.5% step is numerically consistent with a Chen/Halberstam–Richert constant improving 4 to about 3.917 (ratio 0.979, i.e. +2.1%). But the exact constants 3.917 or 3.56 cannot be certified here: they depend on the precise sieve weights, the `P₂` parity condition, and how the `k₁`-condition is folded in. Uniformity in `k₁,k₂ ≤ (log X)²` and `|b| ≤ (log X)⁶` is *plausible* (these only shift the class, the principal term and the interval range), but it requires explicit error-term bookkeeping. Label: **CANDIDATE**, not verified.

## 3. Status labels

| Step | Label | Reason |
|---|---|---|
| 25.0% baseline | PROVED (given BV) | standard prime density, uniform in `k₁` |
| residue-class reduction | PROVED | elementary, uses `gcd(a,b)=1` |
| 25.0 → 25.5 | CANDIDATE | BV+Buchstab constant 4 → 3.917 unverified |
| 25.5 → 28.1 | CITATION_GAP | needs BFI `θ > 1/2` plus well-factorable weights |
| 28.1 → 29.27 | CITATION_GAP | Fouvry–Grupp / Wu numerics not reproduced |
| 29.27 → 50.0 | REFUTED unconditionally | parity barrier; CANDIDATE only under EH-type hypotheses |

## 4. Summary

- BFI's residue-class maximum does cover the varying class; the real gaps are modulus level and well-factorability.
- BV is uniform in `a₀`, so 25.0 → 25.5 is plausible, but 3.917/3.56 remain unverified CANDIDATES.
- 28.1% and 29.27% are CITATION_GAPs, and 50.0% is not unconditional.