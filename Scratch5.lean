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

-- construction facts for my T0 (d(v,w)=3 shortest endpoint w)
-- test ¬adj z w in d(v,z)=2 ¬adj-m-w subcase
example (G : SimpleGraph α) [DecidableRel G.Adj] (hconn : G.Connected)
    {u v a1 a2 w z m : α}
    (huv : G.Adj u v) (hva1 : G.Adj v a1) (ha1a2 : G.Adj a1 a2) (ha2w : G.Adj a2 w)
    (hv_ne_w : v ≠ w) (hv_ne_a2 : v ≠ a2) (ha1_ne_w : a1 ≠ w)
    (hv_w : ¬ G.Adj v w) (hv_a2 : ¬ G.Adj v a2) (ha1_w : ¬ G.Adj a1 w)
    (huniq : ∀ x, G.Adj u x → x = v)
    (hvw3 : G.dist v w = 3)
    (hza1 : 3 ≤ G.edist a1 z)
    (hmv : G.Adj m v) (hmz : G.Adj m z) (hmw : ¬ G.Adj m w)
    (hvz2 : G.dist v z = 2) :
    ¬ G.Adj z w := by
  intro hzw
  -- try to derive contradiction
  sorry

end ProofGen.Conjecture84
