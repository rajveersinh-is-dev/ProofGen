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

public import ProofGen.Conjecture395a.Gamma2
public import ProofGen.Conjecture395a.Matching

/-!
ProofGen/Conjecture395a/Main - WOWII Conjecture 395a is false

For the 33-vertex graph `C` we have `γ₂(C) ≥ 24` while
`|M| + μ(C[V \ A_δ]) + μ(C[N(A₂)]) ≤ 14 + 9 + 0 = 23`, so the conjectured inequality fails.
-/

@[expose] public section

namespace ProofGen.WOWII395a

open SimpleGraph

/-- **WOWII Conjecture 395a is false**: `C` is a connected graph on 33 vertices whose
2-domination number is at least `24`, while `|M| = 14`, `μ(C[V \ A_δ]) ≤ 9`, and
`μ(C[N(A₂)]) = 0`. -/
theorem conjecture395a_false :
    ¬ (gamma2 ≤ M.card +
        MatchingNumber (C.induce (↑(Finset.univ \ Ad) : Set (Fin 33))) +
        MatchingNumber (C.induce (↑NA2 : Set (Fin 33)))) := by
  have hg := gamma2_ge
  have hM := M_card
  have hmu1 := mu1_le_nine
  have hmu2 := mu_na2_zero
  omega

/-! ## Axiom audit

Only the standard Lean axioms may be used; in particular no `sorryAx` and no compiler or
`native_decide` shortcuts. -/

#print axioms ProofGen.WOWII395a.conjecture395a_false
#print axioms ProofGen.WOWII395a.gamma2_ge
#print axioms ProofGen.WOWII395a.mu1_le_nine
#print axioms ProofGen.WOWII395a.mu_na2_zero
#print axioms ProofGen.WOWII395a.connected_C

end ProofGen.WOWII395a
