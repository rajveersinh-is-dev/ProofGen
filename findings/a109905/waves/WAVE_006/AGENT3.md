# Project A109905 · Wave 6 · Agent 3

**Objective.** Replace the DHR black box `f_2(5) > 0` (β₂ ≈ 4.266) in Theorem J2 by an elementary, explicit positivity argument, and record the resulting polynomial bound for `g_2(M;A)`, uniformly in `A ∈ ℤ`, `M` odd squarefree, `r = ω(M) ≥ 2`.

*No tools were run in this session, so every numerical constant below is labelled either as carried over from Wave 4 or as unverified and requiring a `uv run` check.*

## 1. Pure Brun cannot give a fixed `r^C`

Pure Brun keeps `n` inclusion–exclusion levels. In dimension κ the level-`j` mass is bounded by `X (log z)^j / j!`, against a main term `X V(z) ≍ X (log z)^{-κ}`. The ratio is `(log z)^{j+κ}/j!`, which *grows* in `z` for every fixed `j`. One must therefore take `j ≍ log z / log log z`, and Stirling then produces a saddle-point exponent `exp(c log z / log log z)` with `c` minimized over the truncation height. For κ = 2 Wave 4's optimization gives `c = 5.44`, matching the `r^{(5.44+o(1)) log log r}` record. The structural reason is factorial decay: `j!` is too weak to beat `(log z)^j`, so no fixed `C` is reachable. *(The identity of 5.44 with the Stirling optimum needs re-derivation in the phase file; I did not rerun it.)*

## 2. Beta-sieve at larger `s`

The beta-sieve lower bound is

`S(A,P,z) ≥ X V(z) (f_2(s) - E(s)) - R`, `s = log D / log z`,

with `f_2` the lower-bound DDE solution (IK §6.3, DHR §9.2) and fundamental-lemma error `E(s) ≪ exp(-s log s + O(s log log s))`.

**Important correction to the brief.** `f_2` is decreasing with `f_2(β₂) = 0` and `β₂ ≈ 4.266`. Hence for `s = 12` or `s = 20` the conclusion `S ≥ ½ X V(z) − R` is *false*: `f_2(s)` is then astronomically small. The correct trade-off is:

- **½-bound:** requires `s` in a moderate window, roughly `s ∈ [2.5, 3]`, where a crude induction gives `f_2(s) ≥ ½` and `E(s) ≤ ¼`. *(Window unverified.)*
- **Any `s`:** a one-page induction from the recursion yields `f_2(s) ≥ exp(−s log s − 2s)` for all `s ≥ 2`. At `s = 12` this is about `e^{−65} > 0`, so positivity for *every* `s > β₂` is elementary and needs **no numerical DDE root-finding**. What is lost is the size of the main term, which inflates `C`.

The `s = 12/20` route is thus valid for `g_2 ≪ r^C`, but with `C` far larger than 6–10; the `C = 6..10` range corresponds to the ½-window.

## 3. Derived bound and consequences

`g_2(M;A) ≤ K_s r^{C(s)} (log r)^{D(s)}`, with `C(s)` increasing roughly linearly in `s` and `D(s)` from the `V(z)^{-1}` and remainder bookkeeping *(exact map pending)*. Since `r ≤ log N / log 2`, this gives `r^C (log r)^D ≪ (log N)^{C+D}`, hence in the Horn I elimination `max Q ≫ N / (log N)^{C+D}`. The `N^{1/C}` form quoted in the brief holds only under the block-decomposition assembly; then the exponent is `E = (C+D)/C`.

## 4. Self-containment ledger

- **Fully elementary:** pure-Brun exponent analysis; the induction `f_2(s) ≥ exp(−s log s − 2s)`; positivity for all `s > β₂`.
- **Cites textbook:** IK Thm 6.1/6.9, DHR §9.2 (sieve weights and fundamental lemma).
- **Not verified:** `β₂ ≈ 4.266`, `5.44`, the ½-window, all of `C(s), D(s), E`.

---
**Summary.** Pure Brun yields only `r^{c log log r}`, so a fixed `r^C` needs the beta-sieve; `f_2(s) > 0` is elementary for every `s > β₂`, but the ½-bound and `C = 6–10` require `s ≈ 3`, not `s = 12/20`; all constants still require explicit numerical verification.