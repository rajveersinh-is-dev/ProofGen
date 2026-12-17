# Phase 183c / 184 — L1 APDevSmall and isolation repair

**Date:** 2026-12-12
**Branch:** `erdos-479-phase9`, HEAD `67f9eb8` (Phase 183b,
9344 jobs, 21150 declarations).

## L1 (`Phase183APDevSmall.lean`, tier B)

Miner claim **verified**: the `1/φ(q)` in Phase 176 is discarded in a
`have`, not in the argument. New `piAP_sub_main_le_phi176` keeps it:
`|π(X;q,a)−X/(φ(q)logX)| ≤ E/logX + E/log2 + (4/φ(q))X/log²X + 11√X`.

Proved: ℓ-summations (`Σ1/ℓ ≤ 2logX`, `Σ1/(ℓ(ℓ−1)) ≤ 2`,
`Σℓ⁻¹·4/(ℓ−1)·X/log²X ≤ 8X/log²X`, `Σℓ⁻¹·11√X ≤ X/log²X` eventually),
per-level `apDev172` conversion via `π(X;2ℓ,1)` deviation
(`#E4'≤2`, `#Ek'≤2+ω(k)`), `‖ψ(X,1)−ψ(X)‖≤3logX`, and the
**conditional assembly** `APDevSmallHyp172_of_graded183` from
`GradedPsiAPDevHyp183` + `BVLevelSum183` (both named, exact defs).

Blockers (proved/documented):
1. `PsiAPDevBound175` is `∀n≤X` (Abel samples every n) but ψ-rate/BV
   control only the endpoint; corrected graded input named.
2. Primitive-emptiness at levels 2 and 2ℓ (odd ℓ) not formalized.
3. **Loglog obstruction**: per-level `E_ℓ = CψX/log²X+3logX` cannot
   assemble, since `Σ_{ℓ≤√X logX}1/ℓ ≍ loglogX`. The `(1/φ)`-graded
   principal part is summable and not the obstruction. APDevSmall
   needs genuine ℓ-averaging (BDH strength).

## Isolation repair (`Phase184IsolationRepair.lean`, tiers A/B/C)

Corrects Phase 182's inconsistent `LocalZeroCountHyp182`:
- `LocalZeroCountHyp184`: multiplicity-aware named input
  `count(ρ,h) ≤ m(ρ)+C·h·log(|Im ρ|+h+2)`.
- `zero_isolation_of_localZeroCount184` (isolation repaired,
  from the corrected input); `order_le_localZeroCount182`
  (corrected input not refuted at the centre);
  `localZeroCount182_eq_order_of_isolation` (count = order under
  isolation); unconditional disc bound
  `count(ρ,h) ≤ C(‖ρ‖+3)log(‖ρ‖+3)` from Phase 181.
- `exists_zeroPrincipalPartNear182_of_localZeroCount184`:
  `LocalZeroCountHyp184 + LeftLogDerivHyp182 ⟹ ∃K', ∀ρ, ...,
  ZeroPrincipalPartNear182 K' ρ r` with explicit
  `r = min{2, c₀/(2log), Reρ/4, (1−Reρ)/4, (|Imρ|−2)/2, ‖1−ρ‖/2,
  Reρ−(1/2−c), 1−Reρ}`.
Limits: `LocalZeroCountHyp184` named (missing lower bound for ‖Ξ‖
near a zero); full `ZeroPrincipalPart182 K` for all σ≤2 not reached.

## Verification evidence

- `lake build`: **exit 0**, **9348 jobs**, 0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **21175** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**.
- `phase184_verify_suite.py`: **exit 0**, `PASS` (13 checks; chains to
  phase183a).

## Wall-1 state after this round

Proved unconditionally: N(T)≪TlogT, exact N(T), circle argument
principle, BC log-derivative for zero-free functions, factorization
bridge ζ=(z−ρ)^m·h, principal part near zeros (given isolation +
left bound), right-half −ζ'/ζ bound, FE identity.
Named inputs remaining: `LocalZeroCountHyp184` (local
multiplicity-aware count), `LeftLogDerivHyp182` (‖ζ'/ζ‖ on
0<Re≤1 off zeros), digamma log asymptotics (for the third-slot
bound). Wall 1 not yet overcome.
