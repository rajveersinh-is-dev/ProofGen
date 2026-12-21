# Audit Report — Project A109905, Wave 13 Agent 3

**Theorem PD-Effective** (`r = 1`, `Q_1 = 2`, `k = 2m`, `T = exp(c_2√log X)`, `p* | q_1'` deleted, `p*` omitted from `P(z)`).

**Verdict: architecture sound; three gaps, one of them potentially fatal.**

**1. Effective Bombieri–Vinogradov.** The exclusion splice is correct: `q_1 = 2^e q_1'`, `q_1'` odd squarefree, `p* | q_1'`, and `p* ∤ k_1 d` forces `v_{p*}(q_1) = 1 > 0 = v_{p*}(k_1 d)`, so `q_1 ∤ k_1 d`. For `q ≤ T`, `χ_1` is the only possible inducer and excluding multiples of `q_1` removes it. The estimate is right: `X^{β-1} = exp(-c√log X)`, and `√log X / log log X → ∞`, hence `<<_A (log X)^{-A}`.

But the displayed computation covers only `q' ≤ T`. Page's theorem constrains conductors `≤ T`; a zero with `T < q' ≤ X^{1/2}` can have `β = 1 - c/log q' = 1 - O(1/log X)`, giving `X^{β-1} ≥ e^{-2c}`, not `(log X)^{-A}`. That range is saved by the large sieve plus a **zero-density estimate**, not by exponential decay. "No Siegel-zero input at all" is therefore imprecise: the proof must still absorb such a zero via density (or Deuring–Heilbronn). If `q_1 > T`, the deletion argument does not apply at all.

**2. The case `q_1' = 1`.** The stated set `{4,8}` is wrong: `q_1' = 1` gives `q_1 ∈ {1,2,4,8}`. Here `q_1 = 1,2` reduce to `ζ(s)` and `(1-2^{1-s})ζ(s)`; `q_1 = 4` is Dirichlet's `β(s)`. But `q_1 = 8` is `L(s,χ_8)`, and a real-zero check on `(0,1)` is genuinely needed: the class-number formula gives only `L(1,χ) ≠ 0` and does **not** exclude a zero in `(0,1)`. If `L(s,χ_8)` had one, then `q_1' = 1`, no odd `p*` exists, and the repair fails for that case. This check is a prerequisite, not a cosmetic remark.

**3. Moment bookkeeping.** The figures `S_3 : 7/6 → 1` and cost `≤ (p*-1)/(p*-2)` are asserted, not derived. For the usual singular series the local factors are `(p*-1)/(p*-2)` when `p* | k` and `1 - 1/(p*-1)^2` when `p* ∤ k`; their ratio is `p*(p*-2)^2/(p*-1)^3` (`3/8` for `p*=3`, `45/64` for `p*=5`), inconsistent with `7/6`. Accepting the brief's own numbers: with `c_0` the base density,
- `p* = 3`: `c_eff ≥ c_0 · (2/3) · (6/7) / 2 = (2/7)c_0 ≈ 0.286 c_0`;
- `p* ≥ 5` (worst `p* = 5`, `S` unchanged): `c_eff ≥ c_0 · (4/5)/(4/3) = (3/5)c_0 = 0.6 c_0`, rising to `c_0`.

With the standard local factors instead these become `c_0/8` and `27c_0/64`. Both must be recomputed from one fixed definition of `S_3`.

**4. Published theorem numbers (Q3).** Yes, several: (i) Page's theorem with explicit `c_0, c_2, X_0` is not stated with constants in Davenport Ch. 28 or Iwaniec–Kowalski; an explicit-constant source is required. (ii) BV (IK Thm 17.1, Davenport Ch. 28, Gallagher 1967) is asymptotic and non-explicit; the `q_1`-excluded variant is not verbatim a published theorem. (iii) The density estimate on `T < q' ≤ X^{1/2}` (Jutila/Montgomery) needs an exact, effective statement. (iv) "Siegel zeros only fail at `q' ≤ (log X)^A`" is not a theorem.

**Summary**
- The `q_1`-exclusion is algebraically correct; effective BV is plausible but unproved for `T < q' ≤ X^{1/2}` without an explicit density estimate.
- `q_1' = 1` includes `q_1 = 8`; the `L(s,χ_8)` real-zero check is a genuine prerequisite that the class-number formula does not supply.
- `S_3` and the moment cost are unproved: under the brief's figures `c_eff ≥ 2c_0/7` (`p*=3`) and `3c_0/5` (`p*=5`); under standard factors `c_0/8` and `27c_0/64`. Recompute.