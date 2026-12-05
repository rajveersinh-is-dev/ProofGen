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

-- helper not_adj_of_edist_ge_three (from before)
lemma not_adj_of_edist_ge_three (G : SimpleGraph α) {a z : α}
    (hconn : G.Connected) (h : 3 ≤ G.edist a z) : ¬ G.Adj a z := by
  intro hadj
  have hreach : G.Reachable a z := hconn a z
  have hedist_eq : (G.dist a z : ℕ∞) = G.edist a z := hreach.coe_dist_eq_edist
  have hle : G.dist a z ≤ 1 := by
    simpa [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] using
      (SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil))
  have h3 : 3 ≤ G.dist a z := by
    have h3' : (3 : ℕ∞) ≤ (G.dist a z : ℕ∞) := h.trans_eq hedist_eq.symm
    exact ENat.natCast_le_natCast.mp h3'
  omega

-- P5 T0 from shortest v→w length3 (reuse pattern; re-prove inline minimal)
end ProofGen.Conjecture84
