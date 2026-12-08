# Phase 29 — Direct HT-AD Attack via Q-Side Double Count: Identity Proved, Proof Blocked

**Outcome: FAILED to achieve G1–G4.** Erdős 479 remains OPEN. Phase 29
attacked HT-AD directly by regrouping over q first: the identity is now
proved in Lean (both tracks), but the direct proof is **blocked** at
precisely identified steps — singleton fibres in the e_q>X regime and
full-modulus hit conditions inbetween. Outside-HD′ mechanisms were also
hunted and found absent at searched targets.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.

## 2. Kernel-checked Lean results (`Phase29QSide.lean`, 8 theorems)

1. `avgCharPairFour_eq`/`avgCharPairTwo_eq`: per-(p,q) orthogonality
   `φ⁻¹Σ_{χ≠1}χ(a_p⁻¹)χ(q) = 1[q≡a_p] − 1/φ_p`.
2. `AvgCharDoubleSum*_eq_QSide`: fiberwise rearrangement (sum_sigma' +
   sum_fiberwise_of_maps_to + sum_bij).
3. `QSideSumFour/Two`, `QSHypFour/Two` definitions.
4. `QSHyp*_iff_HTAD*`: equivalence.
5. Complete QSHyp chains both tracks.

Audit total: **564 declarations**, standard axioms only.

## 3. Programme results (3 subagents)

- **S1 q-side attack: [BLOCKED].** Step B (e_q>X, most Main mass): fibres
  are singletons (p=α_q unique ≤X), dual modulus e_q>X exceeds dual length
  X, hit condition is full-modulus discrete-log equality mod d_p with
  p=α_q — regrouping by q is a bijection onto the original per-p problem;
  no q-side cancellation mechanism. Step A2 (E₀<e_q≤X^θ): hits need
  a_p≡q (mod d_p) with d_p unbounded; fixed-modulus projections lose
  φ(d_p)/φ(g); counting even the fibre needs P_k in APs at Chebotarev
  strength [OPEN].
- **S2 direct HT-AD computation:** verdict **[INCONCLUSIVE]** (186s,
  X≤10⁶, Q≤10⁷, cross-validated vs Phases 20/22 exactly): signed ratios
  ΣD^Q/Main_Q at corner = −0.62/−0.33/−0.47 with νSum_Q frozen (all hits
  p≤137; each Q-decade adds ΔMain>0, Δν=0) — negative drift is truncation
  bias (missing q>Q hits expected ≈0 mean, scale √(missing mass)≈1.1–1.5
  lower-bounded; |z|≤1.41 within √(Main_Q) noise). Absolute ratios
  ≍Main_Q (0.26–2.03). Predeclared rule: 1/3 support, 0/3 contradict;
  all k low-power (Main_Q<6). Truncation cannot decide HT-AD.
- **S3 outside-HD′ mechanisms:** coherent pools at k=18 extended to E≤200:
  parity forces odd E; max size 3, no size≥4, no growth (4 distinct n).
  Self-log: a_p prime is common (2112–4784 cases) but verified
  self-log elements are 0–2 per k (bottleneck a_p∣4^p−k fails >99.9%;
  k=18 zero verified ≤10⁶). Neither mechanism suggests a supply route.

## 4. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8336 jobs)`.
- Axiom audit: **exit 0**, **564** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase29_verify_suite.py`: **exit 0**, `PASS` (12 records).

## 5. WHAT IS NOT PROVED

- Erdős 479 for any k; abc; reciprocal divergence; HT-AD (all equivalent
  forms open); eventual ω₂ (general k); any outside-HD′ supply mechanism.

## 6. Honest assessment

The direct attack reached its exact obstruction: after regrouping by q,
the dominant regime has singleton fibres with dual modulus exceeding the
range — there is nothing to average over. HT-AD's content is irreducibly
the per-p equidistribution it started from. Combined with Phases 21–28,
every analytic shortcut (per-prime, err=o, LSQ/second-moment, uniform
BM, periodic BMResp conditional, primorial base-2) and every combinatorial
mechanism (pools, towers, self-log) is now either refuted, heuristic-false,
or shown insufficient with formalized barriers. Remaining progress needs
new mathematics.

## 7. Recommendation

Next: commit Phase 29 (+S2 follow-up); then consolidate into a
boundary-map survey (all refuted routes + formalized obstructions) as
the durable deliverable, rather than further equivalent reformulations.
