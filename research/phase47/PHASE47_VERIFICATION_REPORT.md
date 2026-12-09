# Phase 47 — Verification Report

**Date:** 2026-12-09
**Toolchain:** `leanprover/lean4:v4.36.0`
**Branch:** `erdos-479-phase9` at `f4521ba` plus uncommitted Phase 47.

## 1. Full project build

- **Command:** `lake build`
- **Exit code:** `0`
- **Result:** `Build completed successfully (8782 jobs).`
- **Errors:** `0`; **`sorry` warnings:** `0`.
- **Other warnings:** 30 `exponentiation.threshold` elaborator warnings
  (large-exponent `decide`s fall back to kernel checking; every proof
  term is kernel-verified).

## 2. Axiom / trust-base audit

- **Command:** `lake env lean erdos-479-research/formal/AxiomAudit.lean`
- **Exit code:** `0`
- **Saved output:** `research/phase47/computational/axiom_audit_phase47.txt`
- **Audited declarations:** `714` (`663` pre-Phase-47 + `51` Phase 47 entries).
- **Non-standard axioms:** `0`.
- Spot-verified: `mem_A_12_3763`, `mem_A_20_2951`, `mem_A_neg_62_2817889`,
  `mem_A_94_8973478` on `[propext, Classical.choice, Quot.sound]`
  (all 714 lines checked programmatically).

## 3. Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: **0 bytes**.
- Marker scan of `Phase47Seeds.lean`: **0 code hits** (one prose mention
  of the forbidden-marker word in the module header, line 20).

## 4. Computational verification

- **Command:** `python research\phase47\computational\phase47_verify_suite.py`
- **Exit code:** `0`, `PASS` (**15 records, 0 failures**; chains through
  Phases 46→17; checks 51 witness names, marker scan, census totals
  746 hits / 0 reverification mismatches).

## 5. Lean changes

- `Phase47Seeds.lean` (new): 51 self-log-pair witness theorems;
  `maxRecDepth` raised for large-exponent kernel `decide`s; one
  structured exponent-reduction divisibility proof.
- `Main.lean`, `ProofGen.lean`: import wiring + documentation item 57.
- `AxiomAudit.lean`: +51 entries.

## 6. Honest scope

New finite witnesses only: no infinitude statement for any `k` is proved
or claimed. The census hits not formalized here (multiprime shapes,
already-formalized hits, largest pair exponents) remain Python-level
data in `PHASE47_SEARCH_DATA.md` / JSON. The S2 verification-route audit
had not been delivered at commit time and is not relied on.
See final report.
