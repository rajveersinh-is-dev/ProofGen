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

-- attempt graph on Fin 7
-- u=0 v=1 a1=2 a2=3 w=4 m=5 z=6 ; P5 0-1-2-3-4 + 1-5 + 5-6 + 6-4
def G8 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel (fun a b =>
    (a=0∧b=1)∨(a=1∧b=2)∨(a=2∧b=3)∨(a=3∧b=4)∨(a=1∧b=5)∨(a=5∧b=6)∨(a=6∧b=4))

instance : DecidableRel G8.Adj := SimpleGraph.fromRel.instDecidableRel _

-- check key facts
example : G8.Adj 6 4 := by decide
example : G8.dist 1 6 = 2 := by decide
example : G8.dist 2 6 = 3 := by decide
example : G8.dist 1 4 = 3 := by decide
example : ¬ G8.Adj 5 4 := by decide
example : G8.dist 1 3 = 2 := by decide

end ProofGen.Conjecture84
