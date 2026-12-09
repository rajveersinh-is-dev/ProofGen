# Phase 47 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `f4521ba` plus uncommitted Phase 47.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8784 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.
- **Other warnings:** 30 `exponentiation.threshold` elaborator warnings
  (large-exponent `decide`s fall back to kernel checking; every proof
  term is kernel-verified).

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase47/computational/axiom_audit_phase47.txt`
- **Audited declarations:** `752` (`663` pre-Phase-47 + `89` Phase 47 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `mem_A_12_3763`, `mem_A_20_2951`, `mem_A_neg_62_2817889`,
  `mem_A_94_8973478`, `mem_A_30_6588043` on
  `[propext, Classical.choice, Quot.sound]`
  (all 752 lines checked programmatically).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase47Seeds.lean`: **0 code hits** (one prose mention
  of the forbidden-marker word in the module header, line 20).

## 4. Computational verification

- **Command:** `python research\phase47\computational\phase47_verify_suite.py`
- **Exit code:** `0`, `PASS` (**24 records, 0 failures**; chains through
  Phases 46→17; checks 51 + 38 witness names, marker scans, census
  totals 746 hits / 0 reverification mismatches).

## 5. Lean changes

- `Phase47Seeds.lean` (new): 51 self-log-pair witness theorems;
  `maxRecDepth` raised for large-exponent kernel `decide`s; one
  structured exponent-reduction divisibility proof.
- `Phase47LargeSeeds.lean` (follow-up, new): 38 direct-decide witnesses
  (`3,000,000 < n ≤ 6,611,474`), settings per S2 audit.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation items 57–58.
- `AxiomAudit.lean`: +89 entries.

## 6. Honest scope

New finite witnesses only: no infinitude statement for any `k` is proved
or claimed. The census hits not formalized here (those with
`n > 6,611,474`, already-formalized hits) remain Python-level data in
`PHASE47_SEARCH_DATA.md` / JSON. S2's audit scoped the direct route;
the 51 pair-route witnesses do not rely on it. See final report.
