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

-- helper: dist from a1 to z ≥ 3 ⇒ ¬ adj a1 z
lemma not_adj_of_edist_ge_three (G : SimpleGraph α) {a z : α}
    (hconn : G.Connected) (h : 3 ≤ G.edist a z) : ¬ G.Adj a z := by
  intro hadj
  have hreach : G.Reachable a z := hconn a z
  have hedist_eq : (G.dist a z : ℕ∞) = G.edist a z := hreach.coe_dist_eq_edist
  have hdist : G.dist a z = (G.edist a z).toNat := rfl
  have hle : G.dist a z ≤ 1 := by
    simpa [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] using
      (SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil))
  -- hle : G.dist a z ≤ 1
  have h3 : 3 ≤ G.dist a z := by
    have h3' : (3 : ℕ∞) ≤ (G.dist a z : ℕ∞) := h.trans_eq hedist_eq.symm
    exact ENat.natCast_le_natCast.mp h3'
  omega

-- Test: z has no neighbor in T0
example (G : SimpleGraph α) [DecidableRel G.Adj] (hconn : G.Connected)
    {u v a1 a2 w z : α}
    (huv : G.Adj u v) (hva1 : G.Adj v a1) (ha1a2 : G.Adj a1 a2) (ha2w : G.Adj a2 w)
    (hu_ne_v : u ≠ v) (hu_ne_a1 : u ≠ a1) (hu_ne_a2 : u ≠ a2) (hu_ne_w : u ≠ w)
    (hv_ne_a1 : v ≠ a1) (hv_ne_a2 : v ≠ a2) (hv_ne_w : v ≠ w)
    (ha1_ne_a2 : a1 ≠ a2) (ha1_ne_w : a1 ≠ w) (ha2_ne_w : a2 ≠ w)
    (hu_a1 : ¬ G.Adj u a1) (hu_a2 : ¬ G.Adj u a2) (hu_w : ¬ G.Adj u w)
    (hv_a2 : ¬ G.Adj v a2) (hv_w : ¬ G.Adj v w) (ha1_w : ¬ G.Adj a1 w)
    (huniq : ∀ x, G.Adj u x → x = v)
    (hza1 : 3 ≤ G.edist a1 z) :
    ∀ t ∈ ({u, v, a1, a2, w} : Finset α), ¬ G.Adj z t := by
  classical
  -- a1 not adj z
  have ha1_z : ¬ G.Adj a1 z := not_adj_of_edist_ge_three G hconn hza1
  have hz_a1 : ¬ G.Adj z a1 := fun h => ha1_z h.symm
  -- distances in T0 from a1
  have d_a1_v : G.dist a1 v = 1 := by
    have : G.Adj a1 v := hva1.symm
    exact (SimpleGraph.dist_eq_one_iff_adj).mpr this
  -- test t=w
  intro t ht hzt
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with h | h | h | h | h <;> subst h
  · sorry
  · sorry
  · sorry
  · sorry
  · -- t = w
    rename_i hzt'
    -- attempt
    trace_state
    sorry

end ProofGen.Conjecture84
