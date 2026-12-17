# Phase 38 — Divisor-Class First Moment: Formalized Derivation to Hit Existence

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 38
attacked HT-AD in divisor form: all-squarefree divisor hits have main
term Σ2^{ω'_p}/φ_p ∼ (log X)³-scale (vs Main ~ log X for prime hits), divMain
divergence is proved from ω≥1 + Σ1/p, and DivEquidHyp ⟹ arbitrarily large
divisor hits is proved in Lean. Sharpness (needed for A(k) membership)
remains the gap, at HT-AD strength (audits pending).

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase38DivEquid.lean`, 4 theorems)

1. `tendsto_divMainFour_of_eventually_omega`: divMain→∞ from eventual
   ω≥1 + Σ_{P_k}1/p→∞ (per-term 2^{ω'}/φ ≥ 2/p).
2. `exists_gt_of_DivEquid`: DivEquidHyp + those inputs ⟹ ∀B ∃p>B importing
   admissible with a squarefree-divisor hit.
3. Supporting: omegaCoprimeFour mono, admLe prefix split, νAll eventual
   constancy pattern.

Audit total: **628 declarations**, standard axioms only.

## 3. Programme results (3 subagents, pending at report time)

- **S1 census:** [COMPUTED truncated] A′_Q (full ω′ divisors incl. 2, q≤p):
  Σν=103 vs ΣE=123.7 (ratio 0.833, per-k 0.78–0.93) — tracks E within
  factor-2 band; B-primary (q>p only) Σν=13 vs ΣE=27.2 (0.478, borderline
  outside band). pow(2,2pM,2pM) true exactly on size≤1 hits (14/103),
  false on all size≥2 — no sharpness, as expected. Cross-validated vs
  Phases 20/36/37 exactly (0 mismatches, 220,524 hits powmod-verified).
- **S2 theory:** exact character formula proved (q∣d_p factors delete via
  χ(q)=0; main term counts exactly 2^{ω'} unit squarefree divisors;
  subgroup obstruction: a_p∉H_p ⇒ ν^{all}_p=0). Parseval correction:
  RMS² ≈ m_p (not m_p+m_p²; m_p² is principal char). **Scale correction:**
  ω'_p normal order ~log p (not loglog) ⇒ 2^{ω'} polynomial in p,
  Σm_p polynomially large (≫(log X)³) — CLT ratio M^{-1/2}=o(1) holds
  a fortiori; no known theorem (large sieve/BV/GRH/finite Chebotarev/
  Erdős–Kac all structurally inapplicable: modulus tied to index p).
  Sharpness gap quantified: hits decompose M=1/even/non-sharp/prime,
  sharp fraction ≈C_k/2^{ω'}→0 (census p≤500: Σν^{all}=39 with 8 values
  ν^{all}>0 but sharp=0). DivEquid ⟹ hits i.o. proved conditional —
  no A(k) elements follow.
- **S3 formalization red team:** definitions confirmed correct as
  implemented (no Odd filter — even hits genuine when d_p odd, e.g.
  k=4,p=7: ν^{all}=8 vs ν^{odd}=4; ω′ must count all q∤d_p not just q>p ✓
  as implemented). Counting identity #{M sqfree, gcd(M,d)=1}=2^{ω'}
  scratch-proved (needs N_p≠0: k=64,p=3 phantom main term 1 vs ∅ —
  per-prime caveat recorded). **Stronger finding adopted:**
  divMain→∞ from Σ1/p alone (2^{ω'}≥1 unconditional) —
  `tendsto_divMainFour_of_tendsto_sumInvPrime` proved this phase;
  ω-eventual redundant for divMain divergence. Warning: ν^{all}>0 alone
  is not supply (M=1/even/p-dividing/non-Korselt hits).

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8354 jobs)`.
- Axiom audit: **exit 0**, **628** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase38_verify_suite.py`: **exit 0**, `PASS` (12 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; DivEquidHyp (HT-AD-strength); SharpCompSupplyHyp;
  abc; reciprocal divergence; HT-AD and equivalents; eventual ω₂.

## 6. Honest assessment

Divisor hits are abundant (main term (log X)³) and their existence at
arbitrarily large p follows from DivEquidHyp by a proved derivation —
but without sharpness they yield no elements of A(k). The sharp-restricted
count is back to HT-AD strength (Phase 36/37). Phase 38's contribution is
the exact divisor-form statement with all surrounding implications proved,
isolating that even the weakest equidistribution sufficient for divisor
supply is at the same analytic depth as HT-AD itself.

## 7. Recommendation

Next: commit Phase 38 (+S1–S3 follow-up); then update the Phase 30
boundary map with Phases 31–38 obstructions (dyadic uniformity false,
top-block Chebotarev budget, adjoin step-1 death, composite Korselt/sharp
emptiness, divisor equidistribution = HT-AD-strength) as the consolidated
survey deliverable.
