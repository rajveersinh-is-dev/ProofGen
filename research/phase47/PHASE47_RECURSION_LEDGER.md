# Phase 47 — Self-Recursion Ledger

Labels: [PROVED-LEAN | DATA | OPEN].

## Step R1 — Direct census

[DATA] S1 direct scan: every `n ∈ [2, NMAX]` tested by `pow(2,n,n) == k % n`
for 87 values of `k`, `NMAX = 20,000,000` (55 k) / `24,486,223` (32 priority
k). 746 hits, each re-verified and factored (0 mismatches). Validation sets
for `k = 36, -3, 6, 18` fully recovered.

## Step R2 — Pair-candidate extraction

[DATA] 138 pair-shaped hits (`n = p·a` or `n = 2·p·a`, distinct odd primes)
satisfy a Phase 11 self-log pair condition (`2^a ≡ k (mod p) ∧ a ∣ 2^p − k`,
resp. base-4 version). Candidates already formalized in the repo
(`k = 5, 11` in `SubclassClassification`; `k = 21` Phase 8; `k = 6, 7, 10,
12, 14, 18, 27, 36, -3, -6, -30` earlier phases) excluded from novelty claims.

## Step R3 — Kernel-verified witnesses

[PROVED-LEAN] 51 theorems in `Phase47Seeds.lean`: `selfLog_mem_A` /
`selfLog_two_mul_mem_A` applied with `norm_num` primality/order goals and
kernel `decide` residue goals. Large exponents use raised `maxRecDepth`
(30 elaborator `exponentiation.threshold` warnings; proof terms are
kernel-checked, no native evaluation). The `p = 68729` divisibility is
proved by `ZMod 41` exponent reduction (`ord = 20`, `68729 = 20·3436 + 9`).

## Step R3b — Large direct-decide witnesses (follow-up)

[PROVED-LEAN] 38 further theorems in `Phase47LargeSeeds.lean`, all census
hits with `3,000,000 < n ≤ 6,611,474` (multiprime/semiprime shapes),
formalized by `⟨by norm_num, by decide⟩` under
`exponentiation.threshold 10000000` + `maxRecDepth 100000` — the route
S2 scoped and scratch-proved (§2.0/§3: works at `6,611,474`, hard kernel
ceiling by `174,934,013`). Newly covered `k` include `-27,-25,13,29,40,44,68`.

## Step R4 — Audits

S1 census delivered and independently re-verified in-script.
S2 verification-route audit delivered (`PHASE47_VERIFY_ROUTES.md`):
full seed inventory with routes; direct-decide settings/timing tests;
trap recorded — never `decide orderOf` (noncomputable), use explicit
power equalities. The 51 pair-route witnesses do not rely on S2; the
38 large witnesses use its direct route.

## Fixpoint

89 new elements of `A k` across 60 values of `k` are now kernel-verified.
Unformalized census remainder: the 60 NEW hits with `n > 6,611,474`
(Python only; direct route blocked by kernel numeral-size ceiling,
pair/CRT routes not yet built for their shapes). No G1–G4 claim.
Seed existence does not imply adjoin-iteration (Phase 33: chains of
length 0 at earlier seeds); infinitude still rests on the open analytic
hypotheses (HT-AD / SectorSplitHyp / PIT route, Phases 22–46).
