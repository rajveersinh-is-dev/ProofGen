# Phase 37 — Sharp (Relaxed) Composite Supply: Exact Criterion Formalized

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 37
relaxed the composite filter from Carmichael/Korselt to the exact
sharpness criterion in Lean, with the complete infinitude chain —
whether any sharp-composite hits exist beyond prime hits in searched
boxes is the pending census question (S1).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase37Sharp.lean`, 4 theorems)

1. `sharpCompHitDivsFour`: divisors M>1 odd, coprime p, CompositeSharp p M,
   class a_p — no Squarefree requirement.
2. `mem_A_of_sharpCompHit`: via `composite_spectrum_mem_A` (Phase 11).
3. `compHitDivsFour_subset_sharpCompHitDivsFour`: Carmichael ⊆ sharp.
4. `SharpCompSupplyHypFour` + `solutionSet_infinite_of_SharpCompSupplyHypFour`.

Audit total: **623 declarations**, standard axioms only.

## 3. Programme results (3 subagents, pending at report time)

- **S1 sharp census:** [COMPUTED truncated] ν^sharp,comp ≡ **0** at every
  checkpoint (X≤10⁶, Q≤10⁷, k=36/18/10/6): of 6,716 enumerated subsets
  (sizes 2–5) **none satisfies even sharp divisibility** (ord-Korselt
  alone) — bottleneck is upstream of mod filter, so Carmichael→sharp
  relaxation changed nothing at matched truncation. Mod-only subsets: 6
  total. 0 new p. Cross-validated exact vs Phases 20/36; independent
  re-enumeration reproduced sharp=0.
- **S2 sharp theory:** prime-power equivalence [PROVED on paper]:
  CompositeSharp ⟺ ord_{r^e}(k)∣M−1 ∀r^e‖M (e≥2 needs no-lifting
  ord_{r^e}(k)=ord_r(k); naive extension false, k=34,p=5,M=9
  counterexample exhibited). Verdict **still rare/blocked**: dual pools
  to f≤600 have C_k^{(600)}=0 for all target k (all sharp subsets
  CRT-incompatible); random-compat constants C₃₆~10⁻², C₁₈,C₆~10⁻³,
  C₁₀≪10⁻³ (possibly exactly 0 in adm sector); expected hits
  ≲0.03 by X=10⁶. Paley–Zygmund moments = HT-AD-strength (M1/M2/M3).
- **S3 formalization red team:** [PASS with prose nits] — committed file
  matches plan verbatim, compiles exit 0, standard axioms; hypothesis
  match exact vs Phase 11; `open Classical` load-bearing for
  CompositeSharp decidability (file-local, not carried by imports);
  M=1 vacuous-sharp excluded by 1<M; k=4^p edge ∅ verified. Terminology:
  "composite" overstates — primes are sharp (`compositeSharp_of_prime`
  compiled), so novelty is only |supp M|≥2 sharp hits. Independent small
  census: 59 sharp hits (52 prime, 7 sharp-only e.g. k=34,p=5,M=33,
  all verified ∈A k) — sharp-only supply is nonempty at small scales.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8352 jobs)`.
- Axiom audit: **exit 0**, **623** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase37_verify_suite.py`: **exit 0**, `PASS` (11 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; SharpCompSupplyHyp (divisor equidistribution
  strength); abc; reciprocal divergence; HT-AD and equivalents;
  eventual ω₂ (general k).

## 6. Honest assessment

The relaxation is exact on paper and in Lean: sharpness is the
necessary-and-sufficient condition (Phase 10 iff), Carmichael was merely
sufficient. Whether the weaker filter admits any composite hits at all —
even in searched boxes — is now a concrete census question (S1), and
whether such hits occur infinitely often remains equidistribution-strength
(S2). Either outcome is informative: hits found would give a second
supply channel disjoint from prime hits; none would close composite
supply entirely at searched scales.

## 7. Recommendation

Next: commit Phase 37 (+S1–S3 follow-up); then census-guided decision:
if sharp hits exist, formalize the smallest ones as witnesses (pair-route
decide) and reassess; if none, composite supply joins the refuted list
and consolidation (boundary map update) is the remaining deliverable.
