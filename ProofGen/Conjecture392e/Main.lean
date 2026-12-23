/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import ProofGen.Conjecture392e.Gamma2
public import ProofGen.Conjecture392e.Matching

/-!
ProofGen/Conjecture392e/Main — WOWII Conjecture 392e is false

For the twenty-vertex graph `C` we have `γ₂ = 11` while
`μ(C) + μ(C[N(A₂)]) + |A_δ| = 9 + 0 + 1 = 10`, so the conjectured inequality fails.
-/

@[expose] public section

namespace ProofGen.WOWII392e

open SimpleGraph

/-! ## The conjecture fails for `C` -/

/-- **WOWII Conjecture 392e is false**: `C` is a connected graph on twenty vertices whose
2-domination number `11` exceeds `μ(C) + μ(C[N(A₂)]) + |A_δ| = 9 + 0 + 1 = 10`. -/
theorem conjecture392e_false :
    ¬ (gamma2 ≤ MatchingNumber C +
        MatchingNumber (C.induce (↑NA2 : Set (Fin 20))) + Ad.card) := by
  rw [gamma2_eq, mu_na2_zero, Ad_card]
  have h := mu_le
  omega


/-! ## Axiom audit

Only the standard Lean axioms may be used; in particular no `sorryAx` and no compiler or
`native_decide` shortcuts. -/

#print axioms ProofGen.WOWII392e.conjecture392e_false
#print axioms ProofGen.WOWII392e.gamma2_eq
#print axioms ProofGen.WOWII392e.mu_eq
#print axioms ProofGen.WOWII392e.connected
end ProofGen.WOWII392e
