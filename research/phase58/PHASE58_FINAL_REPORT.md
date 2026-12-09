# Phase 58 — Splitting Assembly Infrastructure Proved

**Outcome: FAILED to achieve G1–G4. No infinitude proved.** Phase 58
builds the `Fα` tower inside `K_{m,n}` needed to apply Lemma R
twice: `Falpha = Fcyc(α)`, integral generators with the exact power
laws Lemma R consumes (`α^(2m) = 4` in `𝓞Fα`, `β^(2n) = k` in
`𝓞K_{m,n}`), NumberField instances, and primitive generation at
both steps. Remaining: cyclotomic step (`2l ∣ p-1 ⟺` splitting in
`Fcyc`), tower `e`/`f` assembly to `splitCompletely (KMN) p ↔
Level(p)`, degree closed form G4–G8, PIT, continuation.

## 1. Primary target status

Erdős Problem 479 remains **OPEN**. `Statement.lean` byte-identical.
Stale-process check at phase start: none running.

## 2. Kernel-checked Lean results (new file `Phase58Split.lean`)

- `Falpha`, `alphaFa`; `numberField_fcyc`, `numberField_falpha`.
- Integrality: `isIntegral_subtype_val` (generic transport),
  `isIntegral_alphaK_int`, `isIntegral_betaK_int`, `isIntegral_alphaFa`.
- `alphaO`, `betaO`; power laws `alphaK_pow`, `betaK_pow`,
  `alphaO_pow`, `betaO_pow`.
- Generation: `adjoin_alphaFa_eq_top` (`Fα = Fcyc(α)`, subalgebra
  transport induction), `adjoin_betaK_eq_top` (`K_{m,n} = Fα(β)`,
  `map`-along-`val` + `restrictScalars` lattice argument).
  `KMN_toSubalgebra` helper.

Audit total: **946 declarations**, standard axioms only.

## 3. Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8830 jobs)`;
  0 errors, 0 `sorry` warnings; 40 threshold warnings (kernel-checked).
- Axiom audit: **exit 0**, **946** declarations, **0** non-standard.
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase58_verify_suite.py`: **exit 0**, `PASS` (chains to Phase 17).

## 4. WHAT IS NOT PROVED

- Erdős 479 for any `k`; any infinitude mechanism; the splitting
  characterization assembly; degree closed form; PIT; continuation.

## 5. Honest assessment

Both Lemma R steps now have their field/generator/conductor inputs
in Lean (Lemmas R + C1/bound + generation + power laws). The
remaining assembly is bookkeeping: cyclotomic splitting criterion,
tower multiplicativity of `e`/`f`, and matching the level
conditions. PIT still needs continuation.

## 6. Recommendation

Commit Phase 58. Next: cyclotomic step + splitting assembly.
