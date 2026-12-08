# Phase 19 — Novelty Audit

Taxonomy: **1** standard/formalization; **3** reformulation/extraction;
**5** candidate-new obstruction; **6** conditional reduction; **8** refuted claim.

> Search caveat: no web search (HTTP 402), no MathSciNet/zbMATH. "Not found"
> means not found in the local corpus.

## Lean results

| Result | Class | Assessment |
|---|---|---|
| `AbcPow10` definition | **3** | Integer-power ε=1/10 form of abc, chosen for usability (no rpow). The full rpow conjecture is *not* formalized here. |
| `radical_four_pow` | **1** | Elementary; no Mathlib lemma existed by this name. |
| `radical_le_primorial_of_smooth` | **3** | Wrapper over `Nat.radical_dvd_iff` + `primeFactors_primorial`. |
| `exists_primorial_le_exp` | **3** | PNT extraction: eventual `(6/5)p` primorial bound from `Nat.tendsto_log_primorial_div_atTop`. Mathlib has no explicit θ-bound with constant < log 4. |
| `omegaFour_pos_eventually_of_abcPow10` | **6** | Conditional reduction: `AbcPow10 ⇒` eventual non-smoothness, all fixed `k ≠ 0`, both signs, via the gcd-divided triple. The implication is new as a formalized statement; `AbcPow10` itself is an open hypothesis. |

## Research outputs

| Output | Class | Assessment |
|---|---|---|
| S5 red team | **5/8** | Naive triple refuted (never coprime for even k); gcd-divide fix verified; leading constants unchanged. Base-2 analogue and "ω≥1 for all large integers p" logged FALSE as stated (junk cases). |
| S3 paper proof | **6** | Full abc ⇒ non-smoothness on paper for all `k ≠ 0`; isolates the unformalized rpow bridge. |
| S1 statement design / S2 radical API / S4 theta API | **1/3** | Scratch-compiled API inventories; all wrapper lemmas above were verified there first. |

## Outcome

**G1–G4: NOT ACHIEVED.** No fixed `k` proved infinite, no unconditional
non-smoothness, no `HDPrimeHalf`. Phase 19's contribution is a kernel-checked
conditional bridge `AbcPow10 ⇒ eventual ω ≥ 1`, removing eventual
non-smoothness from the list of *unconditional* unknowns only modulo abc.
