# A109905 Wave 12 Agent 3 — Theorem PD-Effective

**Goal.** Make the lower bound `liminf #{n ≤ X : a(n) > 0}/X ≥ 1/4` effective: explicit `c_eff > 0`, `X_0` with `#{n ≤ X : a(n)>0} ≥ c_eff X` for all `X ≥ X_0`, with no Siegel-zero hypothesis.

## 1. The Page input

For `Q = (log X)^2`, Page gives at most one primitive real `χ_1 mod q_1`, `q_1 ≤ Q`, with a real zero `β_1 > 1 - c_0/log Q`. Every `χ mod q`, `q ≤ Q`, `q_1 ∤ q`, has an effective zero-free region, hence effective PNT in APs. The proof of PD-1D-BV is ineffective only through the possible appearance of this single `χ_1`.

## 2. The `p*`-omission lemma

Take the sieve odd, so `2` is already absent from `P(z)`, and write `q_1 = 2^e q_1'` with `q_1'` odd and squarefree, `e ≤ 3`.

- **The 2-part is free.** If `e ≥ 1`, then `k_1 d` is odd, so `2^e ∤ k_1 d`. No prime need be omitted for the even part of `q_1`. In particular `p* = 2` never arises as an odd prime; the prompt's worry about `q_1 = 4q_1'` costs nothing.
- **The odd part.** If `p* | q_1'` and `p* ∤ k_1`, omit `p*` from `P(z)`. Then `p* ∤ d` for every `d | P(z)`, hence `q_1' ∤ k_1 d`. The Selberg upper bound loses at most `(p*-1)/(p*-2) ≤ 2` (for `p* ≥ 3`).

Thus, **provided `q_1' ∤ k_1`**, effective BV excluding `q_1` applies, and the baseline `1/4` becomes `c_eff ≥ 1/8`; if the omitted prime costs nothing (e.g. it already lies outside the relevant range), `c_eff = 1/4`. This part is correct and effective.

## 3. The obstruction: `q_1 | k_1`

The omission trick fails when every prime of `q_1'` already divides `k_1`. This is not an accident: `m` is `p_r`-rough, so if `q_1 | Q_r`, then `q_1 | k` for **every** `k` in the index set. No choice of `p*` can make `q_1 ∤ k_1 d`; `χ_1` is induced modulo every `q = k_1 d`, and the effective BV with `q_1` excluded does not cover these moduli.

In this case the effective Page bound gives only
`1 - β_1 ≫ 1/(√q_1 log^2 q_1) ≫ 1/(log X (log log X)^2)`.
Hence
`Y^{β_1-1} ≤ exp(-c/(log log X)^2)`,
so the exceptional zero can suppress the main term in the class `1 mod q_1` by a factor as small as `≍ 1/(log log X)^2`. That is not `O((log Y)^{-A})`, and it is not bounded below by an absolute constant. The asserted “factor 2” bookkeeping is invalid here. Numerical verification of all `q_1 ≤ (log X)^2` is effective in principle but does not remove the zero's effect on the AP, and it is not a uniform proof.

## 4. Verdict

PD-Effective is proved **conditionally**: if `q_1' ∤ k_1`, then `c_eff = 1/8` (or `1/4`) and `X_0` is explicitly computable. The case `q_1 | k_1`, which occurs when `q_1 | Q_r`, remains a genuine gap. Claiming 100% immunity to Siegel zeros, or an unconditional `1/4`, is not supported. A repair requires either proving `q_1 ∤ Q_r` for the actual `Q_r`, or a new second-moment argument that absorbs `χ_1`; simply omitting one prime does not do it.

---

**Summary (3 lines).**
- Page plus one-prime omission yields effective BV and `c_eff = 1/8` (`1/4` when free), **only if** `q_1 ∤ k_1`.
- `p* = 2` is harmless: the odd sieve already excludes the 2-part of `q_1`.
- If `q_1 | k_1` (e.g. `q_1 | Q_r`), `χ_1` survives every modulus and the Page bound gives only a `1/(log log X)^2` suppression; PD-Effective remains conditional, not unconditional at 12.5% or 25%.