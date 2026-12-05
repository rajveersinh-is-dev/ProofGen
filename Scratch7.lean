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

-- test no1 on z to get ¬adj z w, given can prove ¬adj z others... but can't.
example (G : SimpleGraph α) [DecidableRel G.Adj]
    {u v a1 a2 w z : α} (T0 : Finset α)
    (hT0 : (G.induce (↑T0 : Set α)).IsTree) (hcard : T0.card = 5) (hlt : largestInducedTreeSize G < 6)
    (hznot : z ∉ T0) (hw_mem : w ∈ T0)
    (hzw : G.Adj z w) : False := by
  have no1 := no_one_neighbor_of_lt_six G hT0 hcard hlt hznot
  apply no1
  exact ⟨w, ⟨hw_mem, hzw⟩, by intro y hy; sorry⟩

end ProofGen.Conjecture84
