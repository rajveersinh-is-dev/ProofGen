module

public import ProofGen.Conjecture84
public import ProofGen.Conjecture84Lemmas
public import ProofGen.Conjecture84Rad2
public import ProofGen.Conjecture84Rad3
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Tactic

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.style.longLine false
set_option linter.style.header false

@[expose] public section

namespace ProofGen.Conjecture84

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

-- If m adj v and m adj w and d(v,w)=3, contradiction.
example (G : SimpleGraph α) {v w m : α}
    (hmv : G.Adj m v) (hmw : G.Adj m w) (hvw3 : G.dist v w = 3) : False := by
  have hle := SimpleGraph.dist_le (SimpleGraph.Walk.cons hmv.symm (SimpleGraph.Walk.cons hmw SimpleGraph.Walk.nil))
  simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle
  omega

end ProofGen.Conjecture84
