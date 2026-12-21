# Project A109905 — Wave 13, Agent 4

## Exact audit: the Programme A / Programme B dichotomy after 13 waves

*No tool was invoked for this synthesis. Every tier, count and numeric claim below is quoted from the verified wave index (126 Lean 4 theorems plus prose proofs), not re-derived here.*

### 1. Scoreboard

**VERIFIED** — Lean 4 v4.36.0, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`: `Statement`; `Theorem C`; `Horn I` and `Horn I-bis`; `Exact S(n)`; `K-splitting`; `Paley–Zygmund`; `linear_form_elim`; `brun_multi_block_mobius_le`. These are the load-bearing pillars: the statement is untouched, the structural classification (`Horn I`, `I-bis`) is exact, and the analytic inputs are kernel-checked rather than trusted.

**PROVED** (complete prose proof with a Lean backbone): `Theorem PD-1D-BV` (25.0% global density; the BV+PZ ceiling is sharp); `Theorem J2-Brun` (`r^11 (log r)^14`, zero black box); `Theorem J2` (`r^5 (log r)^8`, conditional on DHR); the CRT entropy barrier. These are genuine theorems, but their conclusions are ceilings and countings, not the dichotomy itself.

**CANDIDATE / CITATION_GAP**: `Theorem PD-Effective` (Page zero exclusion), Chen `7.8342 C_2` (25.5%), Wu `6.8325 C_2` (29.27%). Each is plausible and each rests on a literature input that the formal tree has not yet reproduced.

**REFUTED**: every route that upgraded a positive-density heuristic into Outcome A, and every route that extracted Outcome B from a single zero-free region, is closed. The ledger is kept as refuted; nothing in it has been relabelled as progress.

### 2. Brutally honest assessment

**Can current analytic number theory prove `noAdditionalZeros` (Outcome B)?** No. Outcome B is a statement uniform in `N` about the quadratic character in `D = N^2 + 4`. What is needed is cancellation of that character on short ranges uniformly in `N`; what exists is the parity barrier: sieve methods cannot distinguish integers with an even number of prime factors from those with an odd number, and the quadratic-principal dichotomy is exactly of that parity type. Even granting a Page-type exclusion (`PD-Effective`, still a citation gap), the uniform-in-`N` statement remains strictly stronger than any published zero-free region.

**Why has no algebraic construction produced an additional zero `N > 10^9` (Outcome A)?** Because `Horn I-bis` forces any admissible construction into residue classes whose density, by the CRT entropy barrier, is `∏_{q≤N/2}(1-2/q) ≍ (log N)^{-2}`. `J2` then allows at most `r^5 (log r)^8` survivors, and `J2-Brun` improves the exponent to `r^11 (log r)^14` without a black box. The entropy loss is quadratic-logarithmic while the counting gain is polylogarithmic: the two never cross. That is not a shortage of cleverness; it is a quantitative obstruction, and it is why A and B have stayed open together.

### 3. Highest-leverage remaining theorem, each direction

- **Direction B (kill Outcome B honestly):** a uniform, parity-free cancellation theorem for the quadratic character over `D = N^2 + 4` with no Siegel-zero hypothesis. Discovery class **1**; problem difficulty **5**.
- **Direction A (kill Outcome A honestly):** an explicit CRT-admissible construction matching the entropy exponent `(log N)^{-2}`, verified at `N > 10^9`. Discovery class **1**; problem difficulty **5**.

Either one would be publishable on its own; together they would close the dichotomy.

---

**Summary.** Thirteen waves produced 126 verified theorems and a sharp ceiling, but neither Outcome A nor Outcome B.
The entropy barrier and the parity barrier are the two walls, and both are quantitative.
The next real result is a uniform character-cancellation theorem or an entropy-matching construction; anything weaker merely re-sharpens constants.