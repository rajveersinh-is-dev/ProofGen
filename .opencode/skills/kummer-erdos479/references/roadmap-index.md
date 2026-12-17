# Roadmap Index — Erdős 479 (read in this order)

1. `research/phase46/PHASE46_KMN_AUDIT.md` — K_{m,n} roadmap:
   §3.1 target statement, §3.5 Lemma R, §3.6 Lemma C1,
   §4 degree formula (G4–G8).
2. `research/phase43/PHASE43_SPLIT_THEORY.md` — §3.3 odd-prime
   computation, §3.4 2-part, §3.5 assembled degree formula.
3. `research/phase44/PHASE44_ZETAK_AUDIT.md` — ζ_K continuation
   gaps; roadmap (i)–(v) (quantitative ideal counting missing).
4. `erdos-479-research/STATUS.md` — latest phase + verified numbers.
5. `ProofGen/Erdos479/AGENTS.md` — nested instructions: key modules
   by phase, Lean pitfalls, open hypotheses list.

## Phase-to-module map (ProofGen/Erdos479/)

- 53 `Phase53LocalFactor.lean`: KMN, Galois, primeBelow, Euler prod.
- 55 `Phase55Kummer.lean`: C1, ℤ/p power criterion, residue glue.
- 56 `Phase56LemmaR.lean`: Lemma R + generic form.
- 57 `Phase57Conductor.lean`: conductor bound (G2).
- 58 `Phase58Split.lean`: Falpha, power laws, generation.
- 59 `Phase59Cyclotomic.lean`: cyclotomic step, tower splitting.
- 60 `Phase60Assembly.lean`: splitCompletely ↔ levelPred.
- 61 `Phase61Degree.lean`: Lemma D1.
- 62 `Phase62Injectivity.lean`: G6.
- 63 `Phase63Pairing.lean`: Bézout compositum, coprime product.
- 64 `Phase64Descent.lean`: G5 descent.
- 65 `Phase65Assembly2.lean`: pairing assembly.
- 66 `Phase66OddEval.lean`: padicValRat bridge.
- 67 `Phase67OddProduct.lean`: odd evaluation over ℚ.
- 68 `Phase68OddStep.lean`: odd prime step degree.
