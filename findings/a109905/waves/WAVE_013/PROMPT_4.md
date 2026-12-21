Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, rigorous Markdown synthesis report for Project A109905 Wave 13 Agent 4:
**Exact Audit of the Unresolved Programme A / Programme B Dichotomy & Research Direction After 13 Waves.**
Step back and synthesize objectively across ALL 13 waves (126 verified Lean 4 theorems + full prose proofs):
1. **Complete scoreboard of proved vs open claims (strict epistemic tiers):**
   - `VERIFIED` (Lean 4 v4.36.0, std axioms only, zero `sorry`): list the strongest pillars (`Statement`, `Theorem C`, `Horn I + I-bis`, `Exact S(n)`, `K-splitting`, `Paley-Zygmund`, `linear_form_elim`, `brun_multi_block_mobius_le`).
   - `PROVED` (prose + Lean backbones): `Theorem PD-1D-BV` (`25.0%` global, sharp BV+PZ ceiling), `Theorem J2-Brun` (`r^{11}(log r)^{14}`, zero black box), `Theorem J2` (cited DHR `r^5(log r)^8`), CRT entropy barrier.
   - `CANDIDATE` / `CITATION_GAP`: `Theorem PD-Effective` (Page zero exclusion), Chen `7.8342 C_2` (`25.5%`), Wu `6.8325 C_2` (`29.27%`).
   - `REFUTED`: list the key closed dead ends.
2. **Brutally honest assessment of resolving OEIS A109905 unconditionally:**
   - Why can't **current** analytic number theory prove `noAdditionalZeros` (Outcome B)? (Exact uniform quadratic-prime / parity barrier in `D = N^2 + 4`.)
   - Why hasn't **any** algebraic construction produced an additional zero `N > 10^9` (Outcome A)? (Exact Horn I-bis + J2 + CRT entropy barrier `∏_{q≤N/2}(1-2/q) ≍ (log N)^{-2}`.)
3. **Name the SINGLE highest-leverage remaining theorem in BOTH directions** (with Discovery Class 1-5 and Problem Difficulty 1-5) that would genuinely break new ground inside ProofGen (publishable quality!).
End with a 3-line summary.