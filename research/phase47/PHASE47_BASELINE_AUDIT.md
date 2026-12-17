# Phase 47 — Baseline Audit

**Date:** 2026-12-09
**Branch:** `erdos-479-phase9`, HEAD `f4521ba`.
**Mandate:** try other methods for a concrete result — direct seed search
at larger scale for `k ∈ K_remaining`, with kernel-verified formalization
of new witnesses.

Outcome: **89 new kernel-verified witnesses** formalized (`Phase47Seeds`:
51 pair-route theorems — one per newly covered `k` for 47 values of `k`,
plus `3763, 1803962 ∈ A 12`, `1010 ∈ A 14`, `2951 ∈ A 20`; follow-up
`Phase47LargeSeeds`: 38 large direct-decide theorems), backed by a direct
census of 746 hits. Erdős 479 remains OPEN; no infinitude proved for any `k`.

## 1. Verified state (after Lean additions)

| Check | Result |
|---|---|
| `lake build` | exit 0, `8784` jobs |
| Axiom audit | exit 0, `752` declarations, 0 non-standard |
| `git diff -- ProofGen/Erdos479/Statement.lean` | 0 bytes |
| Forbidden markers | 0 code hits (1 prose mention, header line 20) |

Pre-Phase-47 baseline was 8780 jobs / 663 declarations; Phase 47 added
89 audited witness theorems (51 pair-route + 38 large direct-decide
follow-up, after S2's audit scoped the direct route).

Warnings: 30 `exponentiation.threshold` elaborator warnings on the
large-exponent `decide`s (the kernel still checks every proof term);
0 errors, 0 `sorry` warnings.

## 2. Census (S1, `PHASE47_SEARCH_DATA.md` + JSON)

- Exact test `pow(2,n,n) == k % n` for every `n ∈ [2, NMAX]`, no skipping;
  87 values of `k` (82 targets + 5 validation), `NMAX = 20,000,000`
  (55 k) and `24,486,223` (32 priority k); 478.2s on 12 cores.
- 746 hits, all re-verified and factored (0 mismatches); 735 NEW per task
  definition; 98 NEW with `n > 3,000,000` across 44 target `k`.
- Validation complete: `36:{1738,21338}`, `-3:{5,917,3223,62911,326329,395819}`,
  `6:{10669,6611474}`, `18:{86555}` all found.

## 3. New Lean module `ProofGen/Erdos479/Phase47Seeds.lean`

51 theorems `mem_A_<k>_<n> : n ∈ A k` via Phase 11 self-log pair theorems
(`selfLog_mem_A` for odd `n = p·a`, `selfLog_two_mul_mem_A` for
`n = 2·p·a`), each with factorization + pair `(p,a)` in its docstring.
Newly covered `k`: `-70,-66,-62,-58,-54,-50,-46,-42,-38,-26,-22,-19,-17,-15,-14,-10,-9,-5`
and `15,19,26,28,30,31,34,35,38,39,41,43,45,47,49,50,52,54,56,58,60,62,66,78,82,86,90,94,98`
(plus new elements for `k = 12, 14, 20`). Already-formalized census hits
were excluded (`19147 ∈ A 5`, `262279 ∈ A 11` in `SubclassClassification`;
`3175999 ∈ A 21` in Phase 8). One divisibility hypothesis
(`2817889 ∈ A (-62)`, exponent 68729) is proved by exponent reduction
modulo `ord_{41}(2) = 20` instead of direct `decide`.

## 3b. Follow-up module `Phase47LargeSeeds.lean` (S2-integrated)

38 further theorems by direct kernel `decide` (settings per S2 audit
`PHASE47_VERIFY_ROUTES.md` §2.0/§3), covering census hits with
`3,000,000 < n ≤ 6,611,474` across 26 values of `k` (newly covered:
`-27,-25,13,29,40,44,68`). Total Phase 47 witnesses: **89** across
60 values of `k`.

## 4. Scope

Touched `Phase47Seeds.lean`, `Phase47LargeSeeds.lean` (new), `Main.lean`,
`ProofGen.lean`, `AxiomAudit.lean`, `research/phase47/`, indexes.
`Statement.lean` untouched.
