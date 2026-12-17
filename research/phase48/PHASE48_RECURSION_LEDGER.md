# Phase 48 — Self-Recursion Ledger (Infinitude Mechanism Tests)

Labels: [PROVED-LEAN | DATA | OPEN | REFUTED-within-bounds].

## Step R0 — Stale process cleanup

[DATA] 10 orphaned Python workers (27k–38k CPU-s each, launched
2026-12-08 21:50 → 2026-12-09 01:19) + parent stubs terminated;
0 `python`/`lean` processes remained.

## Step R1 — T_k iteration test

[REFUTED-within-bounds] For every census seed `n ≤ 20,000` (all 87 `k`),
tested `m = 2^n − k ∈ A(k)`. Successes only at tiny seeds (44 instances,
mostly `n ≤ 100` with small prime factors), plus trivial fixed points
(`3 ∈ A 5`, `5 ∈ A 27`, `2 ∈ A 2`). The apparent k=37 orbit
`7 → 91 → 2^91−37` is explained arithmetically:
`2^91 − 37 = 7·13·P` with `P = 27207473390887478569211521` prime —
cofactor is a single prime `P ≡ 1 (mod 12)`, i.e. one adjoin step
(conditions `L | P−1`), not a propagating T_k theorem. Next iterate
has tower size and is untestable. No T_k infinitude.

## Step R2 — Prime adjoin test

[DATA] Correct sufficient adjoin condition used: `p ∤ n` prime,
`p | 2^n − k`, `L | p − 1` with `L = ord_{n_odd}(2)/gcd(ord, n)`
(then `n·p ∈ A(k)` by CRT: mod `p` via Fermat, mod `n_odd` via the
`L` condition, mod `2^s` automatic). Among census seeds `n ≤ 5000`,
137 instances admit such a prime `≤ 1.1×10^6`. Iterating (same bound):
longest chains have 3 steps / 4 elements
(`k=34: 6→30→330→9570`; `k=-26: 6→30→1110→540570`;
`k=-54: 7→91→28483→20194447`; `k=29: 3→21→777→2359749`);
every chain stops within the bound. Existence of a larger adjoin
prime at stop points is NOT excluded (would require factoring
`2^n − k` at stop points). No unconditional adjoin infinitude;
repo `H_adjoin` remains a hypothesis.

## Step R3 — Excluded families (analysis, not formalized)

[OPEN — argument recorded, not Lean-checked]
- Prime powers: if `p^e ∈ A(k)` for all `e` (odd `p`), then
  `2^{p^e} → k` in `Z_p`, so `k^p = k`, `k^{p-1} = 1` in `Z_p`, hence
  `k = ±1` in `Z`. No prime-power infinite families beyond `k = -1`.
- Dirichlet generalization of the `2^i` proof (`n = c·p`, `p ≡ 1 mod
  ord_c(2)`): the mod-`p` condition forces `p | 2^c − k`, finite for
  fixed `c`; the `2^i` proof works only because `2^c − k = 0`.
  No generalization to other `k`.

## Step R4 — Direct-decide ceiling audit

[DATA] Binary search over census hits in `(6,611,474, 24,486,223]`:
`16,297,953 ∈ A 50` passes direct `decide`;
`17,009,517 ∈ A 50` and `24,372,562 ∈ A 14` fail with the kernel
numeral-size refusal — consistent with a `2^21`-byte cap
(`16,777,216` bits). Extends S2's proven band from `6,611,474`.

## Step R5 — Formalization

[PROVED-LEAN] 110 theorems in `Phase48Seeds.lean` (36 extended-band
hits + adjoin outputs/endpoints `≤ 16,297,953` not previously in repo),
all by direct kernel `decide`. Total repo witnesses now: 199.

## Fixpoint

No infinitude mechanism survived testing. Infinitude still rests on
the open hypotheses (HT-AD / sector density / PIT / H_adjoin).
No G1–G4 claim.
