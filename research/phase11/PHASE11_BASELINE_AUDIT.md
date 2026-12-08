# Phase 11 — Baseline Audit (Documentation Consolidation)

## 1. Repository State

- **Branch:** `erdos-479-phase9`
- **HEAD:** `1b954d14299139ee8b62a4474050a19db3034bc8`
- **HEAD commit subject:** `Add code-derived Phase 1-4 reports and consolidate Phase 7 reports into reports/erdos-479/`

Command and output:

```powershell
git branch --show-current; git rev-parse HEAD; git log -1 --format="%H %s"
```

```text
erdos-479-phase9
1b954d14299139ee8b62a4474050a19db3034bc8
1b954d14299139ee8b62a4474050a19db3034bc8 Add code-derived Phase 1-4 reports and consolidate Phase 7 reports into reports/erdos-479/
```

## 2. Uncommitted / Untracked Artifacts (`git status --short`)

```text
 M ProofGen.lean
 M ProofGen/Erdos479/Main.lean
 M README.md
 M erdos-479-research/formal/AxiomAudit.lean
?? ProofGen/Conjecture84Rad4Ecc4Part1.lean
?? ProofGen/Conjecture84Rad5Ecc6.lean
?? ProofGen/Erdos479/Phase10ReciprocalNetworks.lean
?? ProofGen/Erdos479/Phase10StructuralAndObstructions.lean
?? ProofGen/Erdos479/Phase9ReciprocalCycles.lean
?? ProofGen/Erdos479/ProgrammeE.lean
?? findings/erdos479_programmeE/
?? research/phase10/
```

Categorization:

- **Phase 10 artifacts (uncommitted):**
  - Modified: `ProofGen.lean`, `ProofGen/Erdos479/Main.lean`, `erdos-479-research/formal/AxiomAudit.lean`, `README.md` (the pre-existing working-tree change was the Programme E bullet; Phase 11 documentation edits are added on top).
  - Untracked: `ProofGen/Erdos479/Phase10ReciprocalNetworks.lean`, `ProofGen/Erdos479/Phase10StructuralAndObstructions.lean`, `ProofGen/Erdos479/ProgrammeE.lean`, `findings/erdos479_programmeE/` (Programme E is Phase 10's independent programme; see `research/phase10/PHASE10_INDEPENDENT_APPROACHES.md` and the Programme E audit entries), `research/phase10/`.
- **Pre-existing uncommitted non-Phase-10 work (left untouched):** `ProofGen/Erdos479/Phase9ReciprocalCycles.lean`.
- **Unrelated untracked files (must not be touched):** `ProofGen/Conjecture84Rad4Ecc4Part1.lean`, `ProofGen/Conjecture84Rad5Ecc6.lean`.

## 3. Verified Build / Audit Baseline

### Full build

Command:

```powershell
Get-Content research/phase10/computational/lake_build_phase10.txt -Tail 8
```

Output tail (preceded by pre-existing style/long-line warnings in `Main.lean`):

```text
? [8248/8250] Built ProofGen (14s)
Build completed successfully (8250 jobs).
```

- Exit code: `0`
- Jobs: `8250`
- Errors: `0`
- `sorry` warnings: `0`

### Axiom audit

Command:

```powershell
Get-Content research/phase10/computational/axiom_audit_phase10.txt -Tail 8
```

Output tail:

```text
'ProofGen.Erdos479.admissibleFourPrimes_discreteLog_endpoint_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProofGen.Erdos479.exists_admissible_gt_and_log_far' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.Erdos479.odd_squarefree_cross_criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.Erdos479.k_125_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.Erdos479.k_neg_six_new_pair_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProofGen.Erdos479.k_14_new_pair_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Additional counts (`axiom_audit_phase10.txt`):

```powershell
(Get-Content research/phase10/computational/axiom_audit_phase10.txt).Count
(Select-String -Path research/phase10/computational/axiom_audit_phase10.txt -Pattern "depends on axioms" | Measure-Object).Count
(Select-String -Path research/phase10/computational/axiom_audit_phase10.txt -Pattern "sorryAx|Lean.ofReduceBool|Lean.trustCompiler" | Measure-Object).Count
```

```text
511
367
0
```

- Exit code: `0`
- Audited declarations: `367` (`348` inherited Phases 1–9 + `19` Phase 10)
- Non-standard axioms: `0`; only `[propext, Classical.choice, Quot.sound]`

### Statement integrity and forbidden markers

- `git diff -- ProofGen/Erdos479/Statement.lean`: empty (`0` bytes); `Statement.lean` untouched.
- Forbidden-marker scan across `ProofGen/Erdos479/*.lean`, `ProofGen.lean`, `erdos-479-research/formal/AxiomAudit.lean`: `0` code hits (2 prose/docstring mentions only).

## 4. Stale Documentation Issues Fixed

1. `erdos-479-research/STATUS.md`: said Phase 7 completed (`6562` jobs, `242` audited theorems, Phase 7 report links). Rewritten to Phase 10: conjecture still OPEN on `K_remaining`, Phase 10 Outcome C, `8250` jobs, `367` audited declarations, `Statement.lean` untouched, zero forbidden-marker code hits, and Phase 10 report links.
2. `README.md` "Research Reports & Status": status bullet cited Phase 9 numbers (`8246` jobs, `348` declarations). Updated to `8250` build jobs and `367` audited Lean declarations, with Phase 10 report links (Phase 9 Final Report retained). Added a Phase 10 module bullet to the Erdős Problem 479 module list.
3. `reports/README.md`: header said "Phases 1–9" and had no Phase 10 entry. Updated to "Phases 1–10" and added a Phase 10 entry pointing to `research/phase10/` (no files moved or duplicated); computational-suite line now includes `research/phase10/computational/`.

## 5. Explicit Notes

- **(a) Phase 10 is not yet committed.** All Phase 10 Lean modules, imports, audit entries, and reports remain in the working tree on branch `erdos-479-phase9` at `1b954d1`. No commit was made in Phase 11.
- **(b) Unrelated untracked Conjecture84 Lean files must not be touched:** `ProofGen/Conjecture84Rad4Ecc4Part1.lean` and `ProofGen/Conjecture84Rad5Ecc6.lean`.

## 6. Files Changed in Phase 11

Documentation consolidation: `erdos-479-research/STATUS.md`, `README.md`, `reports/README.md`, and this file (`research/phase11/PHASE11_BASELINE_AUDIT.md`). The consolidation step modified no `.lean` file.

After the baseline was recorded, Phase 11 itself added `ProofGen/Erdos479/Phase11DivisorSpectrum.lean` (with imports in `ProofGen.lean` and `Main.lean` and 12 audit entries in `AxiomAudit.lean`) plus the `research/phase11/` reports and computational outputs. The post-Phase-11 verification state is `lake build` exit `0` (`8256` jobs) and `386` audited declarations, `0` non-standard axioms; see `PHASE11_VERIFICATION_REPORT.md`.
