# Phase 128 — Split Characterization (Roadmap Phase 128)

**Outcome: Gate G128 PASSED. No unconditional infinitude proved.**

New file `Phase128SplitChar.lean` (15 theorems). For prime ℓ,
`k ≠ 0`, prime p outside the Phase 97 primed exception finsets
`E4' ℓ k` / `Ek' ℓ k`:

- `splitCompletely_M4_iff_twoMul`: splits in `M4 ℓ k` ⟺
  `2ℓ ∣ p−1 ∧ (4:ZMod p)^((p−1)/(2ℓ)) = 1`
- `splitCompletely_Mk_iff_twoMul`: splits in `Mk ℓ k` ⟺
  `2ℓ ∣ p−1 ∧ (k:ZMod p)^((p−1)/(2ℓ)) = 1`
- `mem_splitPrimesLe_M4/Mk_iff`: membership forms in
  `splitPrimesLe … X` (prime, ≤X, two conditions).
- `orderOf` variants via `orderOf_dvd_iff_pow_eq_one`:
  `orderOf (a:ZMod p) ∣ (p−1)/(2ℓ)`.
- Elementary corollaries with exceptions reduced to
  `p ≠ 2 ∧ p ≠ ℓ` (M4) resp. additionally `¬ p ∣ k.natAbs` (Mk),
  via Phase 97 subset bounds.

Route used existing infrastructure (Phase 95 one-step criteria,
Phase 97 explicit-conductor versions) — no new Kummer theory.
`3 ≤ ℓ` not needed (honest docstrings).

This is the elementary predicate Phases 129+ (tail counting,
sieve/Chebotarev attacks on `UBAveragedHypFour`) consume.
Remaining walls unchanged: UniformSplitPlusOne/UBAveraged,
AbcPow10, SignedEquidHypFour.

## Verification evidence

- `lake build`: **exit 0**, `Build completed successfully (8988 jobs)`;
  0 errors, 0 `sorry` warnings.
- Axiom audit: **exit 0**, **19605** declarations,
  **0** non-standard (`sorryAx` absent).
- `Statement.lean`: **0-byte diff**; marker scan: **0 code hits**.
- `phase128_verify_suite.py`: **exit 0**, `PASS` (21 checks;
  chains via Phase 124 suite — Phases 125–127 were
  evidence/docs only with no Lean changes).

## Recommendation

Commit Phase 128. Next: Phase 129 (small-order tail counting).
