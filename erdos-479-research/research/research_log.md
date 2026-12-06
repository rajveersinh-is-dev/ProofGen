# Chronological Research Log — Erdős Problem 479

## Cycle 0 — Environment & Baseline Setup (2026-12-06)
- Verified workspace `ProofGen` (`leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`), `lake build ProofGen` exited `0` (6498 jobs).
- Probed OpenCode CLI (`v2.4.3`, `--standalone` required); identified 6 responsive free models (`subq-savant-1.4-free`, `flint-40b-free`, `iceman-free`, `nemotron-3.5-lightning-free`, `seaglass-alpha-free`, `tinsel-alpha-free`) and 6 quota-limited/unavailable models.
- Shallow-cloned `google-deepmind/formal-conjectures` (commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`) into gitignored `erdos-479-research/formal-conjectures-ref/`.

## Cycle 1 — Literature Audit, Baseline Computations & 6-Agent Parallel Exploration
- Downloaded and audited primary sources:
  - `erdosproblems.com/479` & discussion thread (T. F. Bloom, Quanyu Tang, Terence Tao).
  - Quanyu Tang, *A Note on Erdős Problem #479* (`A_note_on_Erdos_Problem_479.tex`, Dec 2025).
  - *Mathematical Excalibur* Vol. 14 No. 2 (2009), Problem 323 (`k = -2` coupled invariant `n - 1 ∣ 2^n + 1`).
  - `mnn31/erdos-lean` (`Erdos479.lean`, commit `1b13018b...`, formalizing `k = -2^i` via Bang's theorem).
  - OEIS Wiki `2^n mod n` (including Max Alekseyev's identity).
- Ran `baseline_scan.py` ($n \le 200{,}000$, $k \in [-30, 30] \setminus \{1\}$) and `explore_patterns.py` ($n \le 500{,}000$); observed `n = 946 ∈ A(-2)` fails `2^n + 2 ∈ A(-2)` because `945 ∤ 2^946 + 1`, and observed prime-adjoining dead-ends (`k = 5, n = 3`; `k = 9, n = 7`).
- Ran 6 parallel OpenCode agents:
  - Agent D (`iceman-free`) proved $p$-adic Cauchy/Teichmüller obstruction for pure $p$-power towers ($k \notin \{-1, 0, 1\}$) and tabulated local congruences for $k \in \{3, -3, 5, 6, 9, 10, 12\}$.
  - Agent E (`seaglass-alpha-free`) derived the exact CRT system, compatibility conditions (A)/(B), and demonstrated computationally how Zsigmondy primitive primes still introduce extra prime factors (`extras = {2, 3, 59}` for $k=4, d=[5,7,11,13]$).
  - Agent G (`tinsel-alpha-free`) audited all 5 known proof templates, flagged the bibliographic discrepancy between Tang's note and `mnn31`, and cataloged 7 common proof fallacies.
  - Agent I (`nemotron-3.5-lightning-free`) audited Max Alekseyev's identity and confirmed $c \mapsto 2^{2^r(c-1)}$ maps only back into $\{2^i\}$.
  - Agent C (`flint-40b-free`) surveyed coupled invariants across `k = -2^i, 2^i ± 1, -2^i - 2` and confirmed $k=-2$ coupled goodness fails beyond $\{2, 6, 66\}$ up to $2 \cdot 10^6$ (though $n=2 \to 6 \to 66 \to 2^{66}+2$ continues).
- Formalized `ProofGen/Erdos479/Statement.lean` (discovering `Batteries.Util.ExtendedBinder`'s shadowed binder behavior in `∀ᵉ (k : ℤ) (k ≠ 1)` and proving equivalence with `∀ k : ℤ, k ≠ 1 → ...`).

## Cycle 2 — Deeper Extensions, Non-Triviality & Global Structural Theorems
- Agent B2 (`iceman-free`) analyzed composite adjoining, unanchored $Mp$ (e.g. $k=3, M=893, p=5263229$), and Korselt-type systems, isolating three exact algebraic bottlenecks.
- Agent E2 (`nemotron-3.5-lightning-free`) verified the Carmichael limitation ($\lambda(n) \mid n - c \implies k = 2^c$ for large $n$) and the complete elementary classification of $A(k) \setminus \{1\} \neq \emptyset$ (leaving only $k = 3$, resolved by $4700063497$).
- Discovered and proved two sharp structural theorems strengthening Cycle 1:
  1. **Global Valuation Bound ($p^a \mid n \in A(k) \implies p^a \mid k^{p-1} - 1$ for odd $p$)** and **Finite-Prime-Support Finiteness** ($k \notin \{-1, 0, 1\}$).
  2. **Fixed-Cofactor Finiteness** ($k \neq 2^i \implies$ finitely many $Mp \in A(k)$ for fixed $M$).
- Formalized and compiled `PrimeAdjoining.lean`, `LocalObstructions.lean`, `SpecialCases.lean` (using Mathlib's `Nat.exists_prime_gt_modEq_one`), `StructuralTheorems.lean`, `NegTwoPow.lean`, and `Main.lean`.

## Cycle 3 — Adversarial Audit, Referee Review & Full Build Verification
- Launched independent adversarial audit (`tinsel-alpha-free`) and independent referee review (`iceman-free`) on all Lean modules and informal proofs.
- Pending final axiom audit (`#print axioms`) and full `lake build`.
