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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

/-!
# Written on the Wall II — Conjecture 111

Formalizes WOWII Conjecture 111 (`formal-conjectures` `GraphConjecture111.lean`):

> For a simple connected graph `G` with vertex set `α`,
> `α(G) ≤ ⌈1 + |N̄(S)| · (l(G) - 1)⌉`,
> where `S` is the set of vertices of maximum degree in the complement `Gᶜ`, `N̄(S)` is the set
> of vertices adjacent in `Gᶜ` to a vertex of `S`, and `l(G)` is the average over all vertices
> `v` of the independence number of the subgraph induced by the open neighbourhood of `v`.

## Main definitions

* `indepNeighborsCard G v`: the independence number `α(G[N_G(v)])` of the subgraph induced by
  the open neighbourhood of `v` (this is `l(v)` of the WOWII catalogue).
* `indepNeighbors G v`: the same quantity as a real number.
* `averageIndepNeighbors G`: the average of `indepNeighbors G v` over all vertices `v`, which is
  the invariant `l_avg(G)` of the conjecture.
* `l G`: notation abbreviation for `averageIndepNeighbors G`, matching the upstream statement.

## Main results

* `conjecture111`: the conjecture itself.

## Proof sketch

Write `n = |V|`, `a = α(G)`, `λ(v) = α(G[N(v)])`, `t = Σ_v (λ(v) - 1)`, so that
`l(G) - 1 = t / n`.  Let `S` be the set of vertices of minimum degree `δ` of `G` (these are
exactly the maximum degree vertices of `Gᶜ`), and `m = |N̄(S)|`.  Note `m ≥ n - 1 - δ`, since the
non-neighbours of a single `s ∈ S` are all counted in `N̄(S)`.

* `a = 1` is immediate since then `l(G) ≥ 1`.
* **Averaging over a spanning tree** gives `t ≥ a - 1`: for a spanning tree `T ≤ G` the open
  neighbourhood of `v` in `T` is independent, so `λ_G(v) ≥ d_T(v)`; summing,
  `Σ_v λ(v) ≥ 2(n-1)`, and `a ≤ n - 1`.
* **Degree count**: for a maximum independent set `I` and `v ∉ I`, the set `N(v) ∩ I` is
  independent, so `λ(v) ≥ |N(v) ∩ I|`; summing gives `Σ_v λ(v) ≥ Σ_{u ∈ I} d_G(u) + a`.
* **Complement count**: `V \ N̄(S) = ⋂_{s ∈ S} N_G[s]` has `c = n - m` elements, so `c ≤ δ + 1`,
  and `Σ_{u∈I} d_G(u) ≥ a·c - 1`.
* **Final estimate**: if `t ≥ n` then `m(l - 1) = mt/n ≥ m ≥ a - 1`.  Otherwise
  `am ≥ (a-1)n - (t - a + 1)`, and multiplying by `t/(an)` and using `a - 1 ≤ t < n` gives
  `m(l-1) > a - 2 + 1/a`, so `1 + m(l-1) > a - 1` and the ceiling is at least `a`.
-/

set_option linter.style.header false
set_option linter.unusedSectionVars false

@[expose] public section

namespace ProofGen.Conjecture111

open SimpleGraph
open Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The invariant `l(G)` -/

/-- `indepNeighborsCard G v` is the independence number of the subgraph of `G` induced by the
open neighbourhood of `v`.  This is the quantity `l(v)` whose average over all vertices is
`l_avg(G)`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph V) (v : V) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- `indepNeighbors G v` is `l(v)`, the independence number of the neighbourhood of `v`, as a
real number. -/
noncomputable def indepNeighbors (G : SimpleGraph V) (v : V) : ℝ :=
  (indepNeighborsCard G v : ℝ)

/-- `averageIndepNeighbors G` is the average over all vertices `v` of the independence number of
the neighbourhood of `v`, i.e. `l_avg(G)`. -/
noncomputable def averageIndepNeighbors (G : SimpleGraph V) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card V : ℝ)

/-- `l G` is the average independence number of the neighbourhoods of `G`. -/
noncomputable abbrev l (G : SimpleGraph V) : ℝ := averageIndepNeighbors G


/-! ## Elementary lemmas on independence numbers of neighbourhoods -/

/-- An injective map whose image is an induced subgraph does not decrease the independence
number: if `f` preserves and reflects adjacency, then `α(H₁) ≤ α(H₂)`. -/
lemma indepNum_le_of_embedding {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : W₁ → W₂) (hinj : Function.Injective f)
    (hadj : ∀ a b, H₂.Adj (f a) (f b) ↔ H₁.Adj a b) : H₁.indepNum ≤ H₂.indepNum := by
  classical
  obtain ⟨t, ht⟩ := H₁.exists_isNIndepSet_indepNum
  have hcard : (t.image f).card = H₁.indepNum := by
    rw [Finset.card_image_of_injective _ hinj, ht.card_eq]
  have hind : H₂.IsIndepSet ((t.image f : Finset W₂) : Set W₂) := by
    intro a ha b hb hab hcon
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    exact (ht.isIndepSet ha' hb' (fun h => hab (congrArg f h))) (hadj a' b' |>.mp hcon)
  calc H₁.indepNum = (t.image f).card := hcard.symm
    _ ≤ H₂.indepNum := SimpleGraph.IsIndepSet.card_le_indepNum hind

/-- An independent set of `G` contained in the neighbourhood of `v` has at most
`indepNeighborsCard G v` elements. -/
lemma card_le_indepNeighborsCard {G : SimpleGraph V} {v : V} {t : Finset V}
    (hsub : ∀ x ∈ t, G.Adj v x) (hind : G.IsIndepSet (t : Set V)) :
    t.card ≤ indepNeighborsCard G v := by
  classical
  set s : Set V := G.neighborSet v with hs
  have hmem : ∀ x ∈ t, x ∈ s := fun x hx => hsub x hx
  have hcard : (t.subtype (· ∈ s)).card = t.card := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hmem]
  have hind' : (G.induce s).IsIndepSet ((t.subtype (· ∈ s) : Finset ↥s) : Set ↥s) := by
    intro a ha b hb hab
    have ha' : (a : V) ∈ t := Finset.mem_subtype.mp ha
    have hb' : (b : V) ∈ t := Finset.mem_subtype.mp hb
    have hne : (a : V) ≠ (b : V) := fun h => hab (Subtype.ext h)
    have := hind ha' hb' hne
    rwa [SimpleGraph.induce_adj]
  calc t.card = (t.subtype (· ∈ s)).card := hcard.symm
    _ ≤ (G.induce s).indepNum := SimpleGraph.IsIndepSet.card_le_indepNum hind'
    _ = indepNeighborsCard G v := rfl

/-- The neighbourhood independence number is monotone under passing to an induced subgraph. -/
lemma indepNeighborsCard_induce_le {G : SimpleGraph V} {s : Set V} (w : ↥s) :
    indepNeighborsCard (G.induce s) w ≤ indepNeighborsCard G (w : V) := by
  classical
  refine indepNum_le_of_embedding
    (f := fun x : ↥((G.induce s).neighborSet w) =>
      (⟨(x : ↥s).1, by
        have hx : (G.induce s).Adj w (x : ↥s) := x.2
        exact SimpleGraph.induce_adj.mp hx⟩ : ↥(G.neighborSet (w : V)))) ?_ ?_
  · intro a b hab
    have h : ((a : ↥s) : V) = ((b : ↥s) : V) := by
      simpa using congrArg (fun y : ↥(G.neighborSet (w : V)) => (y : V)) hab
    exact Subtype.ext (Subtype.ext h)
  · intro a b
    simp only [SimpleGraph.induce_adj]

/-! ## Counting connected components -/

/-- The number of connected components of a finite graph. -/
noncomputable def compCount {W : Type*} (H : SimpleGraph W) : ℕ := Nat.card H.ConnectedComponent

/-- A connected component of a graph on a finite type is a finite type. -/
noncomputable instance instFintypeConnectedComponent {W : Type*} [Fintype W] {H : SimpleGraph W}
    (C : H.ConnectedComponent) : Fintype C := Fintype.ofFinite _

/-- In a connected graph, every component of the graph obtained by deleting `v` contains a vertex
adjacent to `v`. -/
lemma exists_adj_mem_component {W : Type*} {H : SimpleGraph W} {v : W}
    (h : H.Preconnected) (w : ↥({v}ᶜ : Set W)) :
    ∃ x : ↥({v}ᶜ : Set W),
      (H.induce ({v}ᶜ : Set W)).Reachable w x ∧ H.Adj v (x : W) := by
  classical
  obtain ⟨p₀⟩ := h (w : W) v
  obtain ⟨p, hp⟩ : ∃ p : H.Walk (w : W) v, p.IsPath := ⟨p₀.toPath.1, p₀.toPath.2⟩
  have hnnil : ¬ p.Nil := fun h => w.2 (SimpleGraph.Walk.Nil.eq h)
  have hnd : p.support.Nodup := hp.support_nodup
  have hsupp : p.dropLast.support ++ [v] = p.support := SimpleGraph.Walk.support_dropLast_concat hnnil
  have hnotmem : v ∉ p.dropLast.support := by
    have hnd' : (p.dropLast.support ++ [v]).Nodup := by rw [hsupp]; exact hnd
    have hdisj := (List.nodup_append.mp hnd').2.2
    exact fun hv => hdisj v hv v (by simp) rfl
  have hxne : p.penultimate ≠ v := fun hv => hnotmem (by simpa [hv] using p.dropLast.end_mem_support)
  have hxadj : H.Adj v p.penultimate := (p.adj_penultimate hnnil).symm
  refine ⟨⟨p.penultimate, hxne⟩, ?_, hxadj⟩
  have hstep := SimpleGraph.Walk.reachable
    ((p.dropLast).induce ({v}ᶜ : Set W) (fun y hy => fun hv => hnotmem (hv ▸ hy)))
  simpa using hstep

/-- Deleting a vertex of a connected graph leaves at most `λ(v)` connected components. -/
lemma compCount_induce_compl_le {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    (h : H.Preconnected) (v : W) :
    compCount (H.induce ({v}ᶜ : Set W)) ≤ indepNeighborsCard H v := by
  classical
  set Hv := H.induce ({v}ᶜ : Set W) with hHv
  have hout : ∀ C : Hv.ConnectedComponent, Hv.connectedComponentMk C.out = C :=
    fun C => C.out_eq
  have hex : ∀ C : Hv.ConnectedComponent, ∃ x : ↥({v}ᶜ : Set W),
      Hv.connectedComponentMk x = C ∧ H.Adj v (x : W) := by
    intro C
    obtain ⟨x, hx, hxadj⟩ := exists_adj_mem_component h C.out
    exact ⟨x, (SimpleGraph.ConnectedComponent.sound hx).symm.trans (hout C), hxadj⟩
  choose rep hrepcomp hrepadj using hex
  have hinj : Function.Injective (fun C : Hv.ConnectedComponent => (rep C : W)) := by
    intro C C' hcc
    have h' : rep C = rep C' := Subtype.ext hcc
    rw [← hrepcomp C, ← hrepcomp C', h']
  have hind : H.IsIndepSet
      ((Finset.univ.image (fun C : Hv.ConnectedComponent => (rep C : W)) : Finset W) : Set W) := by
    intro a ha b hb hab hadj
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨C', -, rfl⟩ := Finset.mem_image.mp hb
    have hne : C ≠ C' := fun hCC => hab (by rw [hCC])
    have hadj' : Hv.Adj (rep C) (rep C') := by
      rw [hHv, SimpleGraph.induce_adj]
      exact hadj
    refine hne ?_
    rw [← hrepcomp C, ← hrepcomp C']
    exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadj')
  have hsub : ∀ x ∈ Finset.univ.image (fun C : Hv.ConnectedComponent => (rep C : W)), H.Adj v x := by
    intro x hx
    obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hx
    exact hrepadj C
  have hcard : compCount Hv
      = (Finset.univ.image (fun C : Hv.ConnectedComponent => (rep C : W))).card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, compCount,
      Nat.card_eq_fintype_card]
  calc compCount Hv
      = (Finset.univ.image (fun C : Hv.ConnectedComponent => (rep C : W))).card := hcard
    _ ≤ indepNeighborsCard H v := card_le_indepNeighborsCard hsub hind

/-- Sums over the vertices of a graph can be computed component by component. -/
lemma sum_connectedComponent {W : Type*} [Fintype W] {H : SimpleGraph W} {M : Type*}
    [AddCommMonoid M] (f : W → M) :
    (∑ w, f w) = ∑ C : H.ConnectedComponent, ∑ c : C, f (c : W) := by
  classical
  rw [Fintype.sum_equiv H.verticesEquivSigmaConnectedComponent (fun w => f w)
    (fun p : Σ C : H.ConnectedComponent, C => f (p.2 : W)) (fun w => rfl)]
  exact Fintype.sum_sigma _

open Classical in
/-- The vertices of a finset are distributed among the connected components of a graph. -/
lemma sum_card_filter_components {W : Type*} [Fintype W] {H : SimpleGraph W} (S : Finset W) :
    (∑ C : H.ConnectedComponent,
      (S.filter (fun x => H.connectedComponentMk x = C)).card) = S.card := by
  classical
  have h1 : ∀ C : H.ConnectedComponent,
      (S.filter (fun x => H.connectedComponentMk x = C)).card
        = ∑ x ∈ S, (if H.connectedComponentMk x = C then (1 : ℕ) else 0) := by
    intro C
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.card_eq_sum_ones]
  rw [Finset.sum_congr rfl (fun C _ => h1 C)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsingle : ∀ C : H.ConnectedComponent,
      (if H.connectedComponentMk x = C then (1 : ℕ) else 0)
        = (if C = H.connectedComponentMk x then (1 : ℕ) else 0) := by
    intro C
    by_cases hC : H.connectedComponentMk x = C
    · rw [ite_eq_left hC, ite_eq_left hC.symm]
    · rw [ite_eq_right hC, ite_eq_right (fun h => hC h.symm)]
  rw [Finset.sum_congr rfl fun C _ => hsingle C]
  rw [Finset.sum_eq_single (H.connectedComponentMk x)]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ _) h



/-- Key estimate: for a connected graph, the total excess of the neighbourhood independence numbers
over one is at least the excess of the independence number over one. -/
lemma sum_lam_ge_aux : ∀ (n : ℕ), ∀ (W : Type u) [Fintype W] [DecidableEq W], Fintype.card W = n →
    ∀ (H : SimpleGraph W) [DecidableRel H.Adj], H.Preconnected → ∀ J : Finset W,
      H.IsIndepSet (J : Set W) →
      (J.card : ℤ) - 1 ≤ ∑ x, ((max (indepNeighborsCard H x) 1 : ℤ) - 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W _ _ hWc H _ hH J hJ
    rcases Nat.lt_or_ge n 2 with hn | hn
    · have hJle : J.card ≤ 1 := by
        have h1 : J.card ≤ Fintype.card W := by
          rw [← Finset.card_univ]
          exact Finset.card_le_card (Finset.subset_univ J)
        omega
      have hnn : (0 : ℤ) ≤ ∑ x, ((max (indepNeighborsCard H x) 1 : ℤ) - 1) := by
        apply Finset.sum_nonneg
        intro x _
        have h2 : (1 : ℤ) ≤ (max (indepNeighborsCard H x) 1 : ℤ) := by
          exact_mod_cast le_max_right (indepNeighborsCard H x) 1
        linarith
      have h3 : (J.card : ℤ) ≤ 1 := by exact_mod_cast hJle
      linarith
    · obtain ⟨v, hv⟩ : ∃ v, v ∉ J := by
        by_contra hcon
        push Not at hcon
        have hJu : J = Finset.univ := Finset.eq_univ_of_forall hcon
        have hgt : 1 < Fintype.card W := by omega
        obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card hgt
        obtain ⟨p⟩ := hH a b
        cases p with
        | nil => exact absurd rfl hab
        | cons h _ =>
          exact (hJ (hJu ▸ Finset.mem_univ _) (hJu ▸ Finset.mem_univ _) h.ne) h
      have hvne : ∀ x ∈ J, x ≠ v := fun x hx hxv => hv (hxv ▸ hx)
      set g : W → ℤ := fun x => (max (indepNeighborsCard H x) 1 : ℤ) - 1 with hg
      set Hv : SimpleGraph ↥({v}ᶜ : Set W) := H.induce ({v}ᶜ : Set W) with hHv
      set J' : Finset ↥({v}ᶜ : Set W) := J.subtype (fun x => x ∈ ({v}ᶜ : Set W)) with hJ'
      set JC : (C : Hv.ConnectedComponent) → Finset C :=
        fun C => J'.subtype (fun x => Hv.connectedComponentMk x = C) with hJC
      have hJ'card : J'.card = J.card := by
        rw [hJ', Finset.card_subtype,
          Finset.filter_true_of_mem (fun x hx => by simpa using hvne x hx)]
      have hJCcard : ∀ C : Hv.ConnectedComponent, (JC C).card
          = (J'.filter (fun x => Hv.connectedComponentMk x = C)).card := by
        intro C
        show (J'.subtype (fun x => Hv.connectedComponentMk x = C)).card = _
        rw [Finset.card_subtype]
      have hsumJC : (∑ C : Hv.ConnectedComponent, ((JC C).card : ℤ)) = (J.card : ℤ) := by
        have h1 : (∑ C : Hv.ConnectedComponent, (JC C).card) = J'.card := by
          rw [Finset.sum_congr rfl (fun C _ => hJCcard C)]
          exact sum_card_filter_components J'
        rw [← hJ'card]
        exact_mod_cast h1
      have hcard1 : (compCount Hv : ℤ) = ∑ _C : Hv.ConnectedComponent, (1 : ℤ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, compCount,
          Nat.card_eq_fintype_card]
      have hindep : ∀ C : Hv.ConnectedComponent,
          (C.toSimpleGraph).IsIndepSet ((JC C : Finset C) : Set C) := by
        intro C a ha b hb hab hcontra
        have ha' : ((a : C) : ↥({v}ᶜ : Set W)) ∈ J' := Finset.mem_subtype.mp ha
        have hb' : ((b : C) : ↥({v}ᶜ : Set W)) ∈ J' := Finset.mem_subtype.mp hb
        have ha'' : (((a : C) : ↥({v}ᶜ : Set W)) : W) ∈ J := Finset.mem_subtype.mp ha'
        have hb'' : (((b : C) : ↥({v}ᶜ : Set W)) : W) ∈ J := Finset.mem_subtype.mp hb'
        have hne : (((a : C) : ↥({v}ᶜ : Set W)) : W) ≠ (((b : C) : ↥({v}ᶜ : Set W)) : W) :=
          fun h => hab (Subtype.ext (Subtype.ext h))
        have hstep : C.toSimpleGraph.Adj a b
            ↔ H.Adj (((a : C) : ↥({v}ᶜ : Set W)) : W) (((b : C) : ↥({v}ᶜ : Set W)) : W) := by
          have h1 : C.toSimpleGraph.Adj a b
              ↔ Hv.Adj ((a : C) : ↥({v}ᶜ : Set W)) ((b : C) : ↥({v}ᶜ : Set W)) :=
            SimpleGraph.induce_adj
          exact h1.trans SimpleGraph.induce_adj
        exact hJ ha'' hb'' hne (hstep.mp hcontra)
      have hkey : ∀ C : Hv.ConnectedComponent,
          ((JC C).card : ℤ) - 1 ≤
            ∑ c : C, ((max (indepNeighborsCard C.toSimpleGraph c) 1 : ℤ) - 1) := by
        intro C
        have hlt : Fintype.card C < n := by
          have h1 : Fintype.card C ≤ Fintype.card ↥({v}ᶜ : Set W) :=
            Fintype.card_le_of_embedding (Function.Embedding.subtype _)
          have h2 : Fintype.card ↥({v}ᶜ : Set W) = n - 1 := by
            rw [show Fintype.card ↥({v}ᶜ : Set W) = Fintype.card {x : W // ¬ x = v} from rfl,
              Fintype.card_subtype_compl (p := fun x : W => x = v), hWc]
            simp
          omega
        exact ih (Fintype.card C) hlt C rfl C.toSimpleGraph C.connected_toSimpleGraph.preconnected
          (JC C) (hindep C)
      have hterm : ∀ (C : Hv.ConnectedComponent) (c : C),
          ((max (indepNeighborsCard C.toSimpleGraph c) 1 : ℤ) - 1)
            ≤ ((max (indepNeighborsCard Hv ((c : C) : ↥({v}ᶜ : Set W))) 1 : ℤ) - 1) := by
        intro C c
        have h1 : indepNeighborsCard C.toSimpleGraph c
            ≤ indepNeighborsCard Hv ((c : C) : ↥({v}ᶜ : Set W)) := by
          have h2 := indepNeighborsCard_induce_le (G := Hv)
            (s := (C : Set ↥({v}ᶜ : Set W))) c
          rwa [show (Hv.induce (C : Set ↥({v}ᶜ : Set W))) = C.toSimpleGraph from rfl] at h2
        have h2 : ((max (indepNeighborsCard C.toSimpleGraph c) 1 : ℤ))
            ≤ ((max (indepNeighborsCard Hv ((c : C) : ↥({v}ᶜ : Set W))) 1 : ℤ)) := by
          exact_mod_cast max_le_max_right 1 h1
        linarith
      have hterm2 : ∀ c : ↥({v}ᶜ : Set W),
          ((max (indepNeighborsCard Hv c) 1 : ℤ) - 1)
            ≤ ((max (indepNeighborsCard H (c : W)) 1 : ℤ) - 1) := by
        intro c
        have h1 : indepNeighborsCard Hv c ≤ indepNeighborsCard H (c : W) :=
          indepNeighborsCard_induce_le (G := H) (s := ({v}ᶜ : Set W)) c
        have h2 : ((max (indepNeighborsCard Hv c) 1 : ℤ))
            ≤ ((max (indepNeighborsCard H (c : W)) 1 : ℤ)) := by
          exact_mod_cast max_le_max_right 1 h1
        linarith
      have hsplit : (∑ x, g x) = g v + ∑ w : ↥({v}ᶜ : Set W), g (w : W) := by
        have h1 : g v + (∑ w : ↥({v}ᶜ : Set W), g (w : W)) = ∑ x, g x := by
          rw [add_comm]
          rw [← Fintype.sum_subtype_add_sum_subtype (p := fun x : W => x ∈ ({v}ᶜ : Set W)) g]
          congr 1
          have hU : Unique {x : W // ¬ x ∈ ({v}ᶜ : Set W)} :=
            ⟨⟨v, by simp⟩, fun a => Subtype.ext (by
              have h : ¬ (a.1 ≠ v) := by simpa using a.2
              simpa using h)⟩
          have hdef : (default : {x : W // ¬ x ∈ ({v}ᶜ : Set W)}) = ⟨v, by simp⟩ :=
            Unique.default_eq _
          rw [Fintype.sum_unique, hdef]
        exact h1.symm
      have hvge : (compCount Hv : ℤ) - 1 ≤ g v := by
        have h3 : ((compCount Hv : ℕ) : ℤ) ≤ (indepNeighborsCard H v : ℤ) := by
          exact_mod_cast compCount_induce_compl_le (W := W) (H := H) hH v
        have h4 : (indepNeighborsCard H v : ℤ) ≤ ((max (indepNeighborsCard H v) 1 : ℤ)) := by
          exact_mod_cast le_max_left (indepNeighborsCard H v) 1
        have h5 : g v = ((max (indepNeighborsCard H v) 1 : ℤ) - 1) := rfl
        rw [h5]
        linarith
      have hwge : (∑ C : Hv.ConnectedComponent, ((JC C).card : ℤ)) - (compCount Hv : ℤ)
          ≤ ∑ w : ↥({v}ᶜ : Set W), g (w : W) := by
        have hstep1 : (∑ C : Hv.ConnectedComponent, ((JC C).card : ℤ)) - (compCount Hv : ℤ)
            ≤ ∑ C : Hv.ConnectedComponent, ∑ c : C,
              ((max (indepNeighborsCard C.toSimpleGraph c) 1 : ℤ) - 1) := by
          have h2 : (∑ C : Hv.ConnectedComponent, (((JC C).card : ℤ) - 1))
              ≤ ∑ C : Hv.ConnectedComponent, ∑ c : C,
                  ((max (indepNeighborsCard C.toSimpleGraph c) 1 : ℤ) - 1) :=
            Finset.sum_le_sum fun C _ => hkey C
          have h3 : (∑ C : Hv.ConnectedComponent, (((JC C).card : ℤ) - 1))
              = (∑ C : Hv.ConnectedComponent, ((JC C).card : ℤ)) - (compCount Hv : ℤ) := by
            rw [Finset.sum_sub_distrib, ← hcard1]
          rw [← h3]
          exact h2
        calc (∑ C : Hv.ConnectedComponent, ((JC C).card : ℤ)) - (compCount Hv : ℤ)
            ≤ ∑ C : Hv.ConnectedComponent, ∑ c : C,
                ((max (indepNeighborsCard C.toSimpleGraph c) 1 : ℤ) - 1) := hstep1
          _ ≤ ∑ C : Hv.ConnectedComponent, ∑ c : C,
                ((max (indepNeighborsCard Hv ((c : C) : ↥({v}ᶜ : Set W))) 1 : ℤ) - 1) :=
              Finset.sum_le_sum fun C _ => Finset.sum_le_sum fun c _ => hterm C c
          _ = ∑ w : ↥({v}ᶜ : Set W), ((max (indepNeighborsCard Hv w) 1 : ℤ) - 1) :=
              (sum_connectedComponent (H := Hv)
                (fun w : ↥({v}ᶜ : Set W) => ((max (indepNeighborsCard Hv w) 1 : ℤ) - 1))).symm
          _ ≤ ∑ w : ↥({v}ᶜ : Set W), g (w : W) :=
              Finset.sum_le_sum fun w _ => hterm2 w
      rw [hsplit, hsumJC] at *
      linarith

/-- For a connected graph on at least two vertices and an independent set `J`, the total excess of
the neighbourhood independence numbers over one is at least `|J| - 1`. -/
lemma sum_lam_ge {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] [Nontrivial W] (hH : H.Connected) (J : Finset W)
    (hJ : H.IsIndepSet (J : Set W)) :
    (J.card : ℤ) - 1 ≤ ∑ x, ((indepNeighborsCard H x : ℤ) - 1) := by
  classical
  have hmax := sum_lam_ge_aux (Fintype.card W) W rfl H hH.preconnected J hJ
  have hpos : ∀ x : W, 1 ≤ indepNeighborsCard H x := by
    intro x
    obtain ⟨y, hy⟩ : ∃ y : W, y ≠ x := exists_ne x
    obtain ⟨p⟩ := hH.preconnected x y
    obtain ⟨z, hz⟩ : ∃ z, H.Adj x z := by
      cases p with
      | nil => exact absurd rfl hy
      | cons h _ => exact ⟨_, h⟩
    refine le_trans ?_ (card_le_indepNeighborsCard (G := H) (v := x) (t := {z}) ?_ ?_)
    · simp
    · intro w hw
      rw [Finset.mem_singleton] at hw
      subst hw
      exact hz
    · intro a ha b hb hab
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact absurd (ha.trans hb.symm) hab
  calc (J.card : ℤ) - 1 ≤ ∑ x, ((max (indepNeighborsCard H x) 1 : ℤ) - 1) := hmax
    _ = ∑ x, ((indepNeighborsCard H x : ℤ) - 1) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [max_eq_left (by exact_mod_cast hpos x)]

/-- Double counting against a maximum independent set: the sum of the neighbourhood independence
numbers dominates the degree sum over the independent set plus its size. -/
lemma sum_lam_ge_degsum {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {I : Finset W} (hI : H.IsMaximumIndepSet I)
    (hpos : ∀ v : W, 1 ≤ indepNeighborsCard H v) :
    (∑ u ∈ I, (H.degree u : ℤ)) + (I.card : ℤ)
      ≤ ∑ v, (indepNeighborsCard H v : ℤ) := by
  classical
  have hind : ∀ v : W, v ∉ I →
      (I.filter (fun u => H.Adj v u)).card ≤ indepNeighborsCard H v := by
    intro v hv
    refine card_le_indepNeighborsCard (G := H) (v := v) (t := I.filter (fun u => H.Adj v u)) ?_ ?_
    · intro u hu
      exact (Finset.mem_filter.mp hu).2
    · intro a ha b hb hab hcon
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      exact (hI.isIndepSet ha.1 hb.1 hab) hcon
  have hsplitI : (∑ v, (indepNeighborsCard H v : ℤ))
      = ∑ v ∈ I, (indepNeighborsCard H v : ℤ)
        + ∑ v ∈ Finset.univ \ I, (indepNeighborsCard H v : ℤ) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ I), add_comm]
  have h1 : (I.card : ℤ) ≤ ∑ v ∈ I, (indepNeighborsCard H v : ℤ) := by
    have h2 : (∑ v ∈ I, (1 : ℤ)) ≤ ∑ v ∈ I, (indepNeighborsCard H v : ℤ) :=
      Finset.sum_le_sum fun v _ => by exact_mod_cast hpos v
    rwa [Finset.sum_const, nsmul_eq_mul, mul_one] at h2
  have h2 : (∑ u ∈ I, (H.degree u : ℤ))
      ≤ ∑ v ∈ Finset.univ \ I, (indepNeighborsCard H v : ℤ) := by
    have h3 : (∑ v ∈ Finset.univ \ I, ((I.filter (fun u => H.Adj v u)).card : ℤ))
        ≤ ∑ v ∈ Finset.univ \ I, (indepNeighborsCard H v : ℤ) := by
      refine Finset.sum_le_sum fun v hv => ?_
      have hv' : v ∉ I := (Finset.mem_sdiff.mp hv).2
      exact_mod_cast hind v hv'
    refine le_trans ?_ h3
    have hswap : (∑ v ∈ Finset.univ \ I, ((I.filter (fun u => H.Adj v u)).card : ℤ))
        = ∑ v ∈ Finset.univ \ I, ∑ u ∈ I, (if H.Adj v u then (1 : ℤ) else 0) := by
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      push_cast
      rfl
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_le_sum fun u hu => ?_
    have h5 : (∑ v ∈ Finset.univ \ I, (if H.Adj v u then (1 : ℤ) else 0)) = (H.degree u : ℤ) := by
      have hzero : (∑ v ∈ I, (if H.Adj v u then (1 : ℤ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [ite_eq_right]
        intro hadj
        by_cases hvu : v = u
        · subst hvu
          exact hadj.ne rfl
        · exact hI.isIndepSet hv hu hvu hadj
      have h6 : (∑ v ∈ Finset.univ \ I, (if H.Adj v u then (1 : ℤ) else 0))
          + (∑ v ∈ I, (if H.Adj v u then (1 : ℤ) else 0))
          = ∑ v : W, (if H.Adj v u then (1 : ℤ) else 0) :=
        Finset.sum_sdiff (Finset.subset_univ I)
      rw [hzero, add_zero] at h6
      rw [h6]
      have h7 : (∑ v : W, (if H.Adj v u then (1 : ℤ) else 0))
          = ((Finset.univ.filter (fun v => H.Adj v u)).card : ℤ) := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        push_cast
        rfl
      rw [h7]
      congr 1
      rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
        SimpleGraph.mem_neighborSet]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    rw [h5]
  linarith

/-- The complement neighbourhood of the minimum-degree vertices, as an explicit complement: a vertex
lies outside it exactly when it is adjacent (or equal) to every minimum-degree vertex. -/
lemma notMem_NS_iff {G : SimpleGraph V} [DecidableRel G.Adj] {S NS : Finset V}
    (hNS : NS = Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w) (u : V) :
    (u ∉ NS ↔ ∀ s ∈ S, u = s ∨ G.Adj s u) := by
  classical
  subst hNS
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and,
    SimpleGraph.compl_adj, not_and, not_not]
  constructor
  · intro h s hs
    by_cases hsu : u = s
    · exact Or.inl hsu
    · exact Or.inr (h s hs (fun hsc => hsu hsc.symm))
  · intro h s hs hsu
    rcases h s hs with h1 | h1
    · exact absurd h1.symm hsu
    · exact h1
/-- The maximum-degree vertices of the complement are exactly the minimum-degree vertices. -/
lemma mem_S_iff {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {S : Finset V}
    (hS : S = Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree) (u : V) :
    u ∈ S ↔ G.degree u = G.minDegree := by
  classical
  subst hS
  have hcdeg : ∀ v : V, Gᶜ.degree v + G.degree v = Fintype.card V - 1 := by
    intro v
    have h := SimpleGraph.degree_compl (G := G) (v := v)
    have hle : G.degree v ≤ Fintype.card V - 1 := by
      have h2 := SimpleGraph.degree_lt_card_verts (G := G) v
      omega
    rw [h]
    exact Nat.sub_add_cancel hle
  have hmaxle : Gᶜ.maxDegree ≤ Fintype.card V - 1 - G.minDegree := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le (G := Gᶜ)
      (k := Fintype.card V - 1 - G.minDegree) ?_
    intro v
    have h1 : G.minDegree ≤ G.degree v := SimpleGraph.minDegree_le_degree (G := G) v
    have h2 := hcdeg v
    have h4 : Gᶜ.degree v = Fintype.card V - 1 - G.degree v := by omega
    rw [h4]
    exact Nat.sub_le_sub_left h1 _
  have hge : Fintype.card V - 1 - G.minDegree ≤ Gᶜ.maxDegree := by
    obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
    have h1 : Gᶜ.degree w ≤ Gᶜ.maxDegree := SimpleGraph.degree_le_maxDegree (G := Gᶜ) w
    have h2 := hcdeg w
    omega
  have hmaxD : Gᶜ.maxDegree = Fintype.card V - 1 - G.minDegree := le_antisymm hmaxle hge
  have hle : ∀ v : V, G.degree v ≤ Fintype.card V - 1 := by
    intro v
    have := hcdeg v
    omega
  have hδ : ∀ v : V, G.minDegree ≤ G.degree v := fun v =>
    SimpleGraph.minDegree_le_degree (G := G) v
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, hv⟩
    rw [hmaxD] at hv
    have h1 := hcdeg u
    have h2 := hδ u
    omega
  · intro hv
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [hmaxD]
    have h1 := hcdeg u
    have h2 := hδ u
    omega

/-- The vertices outside the complement neighbourhood of `S` are adjacent (or equal) to every vertex
of `S`; in particular there are at most `δ + 1` of them. -/
lemma card_sdiff_NS_le {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {S NS : Finset V}
    (hS : S = Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree)
    (hNS : NS = Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w) :
    (Finset.univ \ NS).card ≤ G.minDegree + 1 := by
  classical
  obtain ⟨s, hsmax⟩ := Gᶜ.exists_maximal_degree_vertex
  have hsS : s ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hsmax.symm⟩
  have hsub : (Finset.univ \ NS) ⊆ insert s (G.neighborFinset s) := by
    intro u hu
    have huNS : u ∉ NS := (Finset.mem_sdiff.mp hu).2
    rcases (notMem_NS_iff hNS u).mp huNS s hsS with rfl | hadj
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj
  have hcard : (insert s (G.neighborFinset s)).card = G.degree s + 1 := by
    rw [Finset.card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self _ _)]
    rfl
  have hdeg : G.degree s = G.minDegree := (mem_S_iff hS s).mp hsS
  calc (Finset.univ \ NS).card ≤ (insert s (G.neighborFinset s)).card :=
        Finset.card_le_card hsub
    _ = G.minDegree + 1 := by rw [hcard, hdeg]

/-- Degree counting: `α(G) · (n - m) - 1 ≤ Σ_{u ∈ I} d(u)` for a maximum independent set `I`. -/
lemma degsum_ge {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {S NS : Finset V}
    (hS : S = Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree)
    (hNS : NS = Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w)
    {I : Finset V} (hI : G.IsMaximumIndepSet I) :
    (I.card : ℤ) * ((Fintype.card V : ℤ) - (NS.card : ℤ)) - 1
      ≤ ∑ u ∈ I, (G.degree u : ℤ) := by
  classical
  have hKcard : (Finset.univ \ NS).card = Fintype.card V - NS.card := by
    rw [Finset.card_sdiff]
    simp
  have hcastK : ((Fintype.card V - NS.card : ℕ) : ℤ)
      = (Fintype.card V : ℤ) - (NS.card : ℤ) := by
    have hle : NS.card ≤ Fintype.card V := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ NS)
    omega
  have hsub : ∀ s ∈ S, (Finset.univ \ NS) ⊆ insert s (G.neighborFinset s) := by
    intro s hsS u hu
    have huNS : u ∉ NS := (Finset.mem_sdiff.mp hu).2
    rcases (notMem_NS_iff hNS u).mp huNS s hsS with rfl | hadj
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      rw [SimpleGraph.mem_neighborFinset]
      exact hadj
  have hSne : S.Nonempty := by
    obtain ⟨s, hsmax⟩ := Gᶜ.exists_maximal_degree_vertex
    exact ⟨s, by rw [hS, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hsmax.symm⟩⟩
  obtain ⟨s₀, hs₀S⟩ := hSne
  have hs₀deg : G.degree s₀ = G.minDegree := (mem_S_iff hS s₀).mp hs₀S
  have hKle : (Finset.univ \ NS).card ≤ G.minDegree + 1 := card_sdiff_NS_le hS hNS
  rcases Nat.lt_or_ge ((Finset.univ \ NS).card) (G.minDegree + 1) with hlt | hge
  · -- Case 1: `K.card ≤ δ`, so every vertex of `I` has degree at least `K.card`
    have hle : (Finset.univ \ NS).card ≤ G.minDegree := by omega
    have h1 : ((Finset.univ \ NS).card : ℤ) * (I.card : ℤ)
        ≤ ∑ u ∈ I, (G.degree u : ℤ) := by
      calc ((Finset.univ \ NS).card : ℤ) * (I.card : ℤ)
          = ∑ _u ∈ I, ((Finset.univ \ NS).card : ℤ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ I, (G.degree u : ℤ) := by
            refine Finset.sum_le_sum fun u _ => ?_
            have h2 : G.minDegree ≤ G.degree u := SimpleGraph.minDegree_le_degree (G := G) u
            have h3 : ((Finset.univ \ NS).card : ℤ) ≤ (G.minDegree : ℤ) := by exact_mod_cast hle
            have h4 : (G.minDegree : ℤ) ≤ (G.degree u : ℤ) := by exact_mod_cast h2
            linarith
    rw [hKcard, hcastK] at h1
    linarith
  · -- Case 2: `K.card = δ + 1`; then all closed neighbourhoods of vertices of `S` are `K`,
    -- so `S` is a clique and at most one vertex of `I` is a minimum-degree vertex
    have hKeq : (Finset.univ \ NS).card = G.minDegree + 1 := le_antisymm hKle hge
    have hclosed : ∀ s ∈ S, insert s (G.neighborFinset s) = Finset.univ \ NS := by
      intro s hsS
      refine (Finset.eq_of_subset_of_card_le (hsub s hsS) ?_).symm
      have h1 : (insert s (G.neighborFinset s)).card = G.degree s + 1 := by
        rw [Finset.card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self _ _)]
        rfl
      rw [h1, (mem_S_iff hS s).mp hsS]
      exact le_of_eq hKeq.symm
    -- `S` is a clique of `G`
    have hclique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b := by
      intro a haS b hbS hab
      have h1 : b ∈ insert a (G.neighborFinset a) := by
        rw [hclosed a haS]
        exact (hclosed b hbS).symm ▸ Finset.mem_insert_self b _
      rcases Finset.mem_insert.mp h1 with rfl | h2
      · exact absurd rfl hab
      · rw [SimpleGraph.mem_neighborFinset] at h2
        exact h2
    -- at most one vertex of `I` lies in `S`
    have hIleast : ∀ u ∈ I, u ∈ S → G.degree u = G.minDegree := fun u _ huS =>
      (mem_S_iff hS u).mp huS
    have hIge : ∀ u ∈ I, u ∉ S → G.minDegree + 1 ≤ G.degree u := by
      intro u huI huS
      have h2 : G.minDegree ≤ G.degree u := SimpleGraph.minDegree_le_degree (G := G) u
      have h3 : G.degree u ≠ G.minDegree := fun h => huS ((mem_S_iff hS u).mpr h)
      omega
    have hIcard : I.card = G.indepNum := maximumIndepSet_card_eq_indepNum I hI
    -- split off the (at most one) vertex of `I` inside `S`
    have hKc : (G.minDegree : ℤ) + 1 = ((Finset.univ \ NS).card : ℤ) := by
      rw [hKeq]
      push_cast
      ring
    rw [hKcard, hcastK] at hKc
    by_cases hex : ∃ u ∈ I, u ∈ S
    · obtain ⟨u₀, hu₀I, hu₀S⟩ := hex
      have huniq : ∀ u ∈ I, u ∈ S → u = u₀ := by
        intro u huI huS
        by_contra hne
        exact hI.isIndepSet huI hu₀I hne (hclique u huS u₀ hu₀S hne)
      have hsplit : (∑ u ∈ I, (G.degree u : ℤ))
          = (G.degree u₀ : ℤ) + ∑ u ∈ I.erase u₀, (G.degree u : ℤ) := by
        have h := Finset.sum_erase_add (s := I) (a := u₀) (f := fun u => (G.degree u : ℤ)) hu₀I
        rw [add_comm]
        exact h.symm
      have hrest : (∑ u ∈ I.erase u₀, ((G.minDegree : ℤ) + 1))
          ≤ ∑ u ∈ I.erase u₀, (G.degree u : ℤ) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have huI : u ∈ I := Finset.mem_of_mem_erase hu
        have hun : u ≠ u₀ := Finset.ne_of_mem_erase hu
        have huS : u ∉ S := fun h => hun (huniq u huI h)
        have h1 : (G.minDegree : ℤ) + 1 ≤ (G.degree u : ℤ) := by
          exact_mod_cast hIge u huI huS
        exact h1
      have hcnt : (∑ u ∈ I.erase u₀, ((G.minDegree : ℤ) + 1))
          = ((I.erase u₀).card : ℤ) * ((G.minDegree : ℤ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hcarder : ((I.erase u₀).card : ℤ) = (I.card : ℤ) - 1 := by
        rw [Finset.card_erase_of_mem hu₀I]
        have hpos : 0 < I.card := Finset.card_pos.mpr ⟨u₀, hu₀I⟩
        omega
      have hdeg₀ : (G.degree u₀ : ℤ) = (G.minDegree : ℤ) := by
        exact_mod_cast hIleast u₀ hu₀I hu₀S
      rw [hIcard] at hcarder
      rw [hsplit]
      nlinarith [hrest, hcnt, hcarder, hdeg₀, hKc]
    · push Not at hex
      have hrest : (∑ u ∈ I, ((G.minDegree : ℤ) + 1)) ≤ ∑ u ∈ I, (G.degree u : ℤ) := by
        refine Finset.sum_le_sum fun u hu => ?_
        have h1 : (G.minDegree : ℤ) + 1 ≤ (G.degree u : ℤ) := by
          exact_mod_cast hIge u hu (hex u hu)
        exact h1
      have hcnt : (∑ u ∈ I, ((G.minDegree : ℤ) + 1))
          = (I.card : ℤ) * ((G.minDegree : ℤ) + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hIcard]
      nlinarith [hrest, hcnt, hKc]


/-- The complement neighbourhood of the minimum-degree vertices has at least `α(G) - 1` elements. -/
lemma indepNum_le_NS_card {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {S NS : Finset V}
    (hS : S = Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree)
    (hNS : NS = Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w)
    {I : Finset V} (hI : G.IsMaximumIndepSet I) :
    G.indepNum ≤ NS.card + 1 := by
  classical
  have hIcard : I.card = G.indepNum := maximumIndepSet_card_eq_indepNum I hI
  obtain ⟨s, hsmax⟩ := Gᶜ.exists_maximal_degree_vertex
  have hsS : s ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hsmax.symm⟩
  have hsubNS : Gᶜ.neighborFinset s ⊆ NS := by
    intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hw' : Gᶜ.Adj s w := hw
    rw [hNS, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, s, hsS, hw'⟩
  have h1 : (Gᶜ.neighborFinset s).card ≤ NS.card := Finset.card_le_card hsubNS
  have h2 : Gᶜ.degree s = Gᶜ.maxDegree := hsmax.symm
  rcases I.eq_empty_or_nonempty with hIe | ⟨u, hu⟩
  · rw [← hIcard, hIe]
    simp
  · have h3 : I.erase u ⊆ Gᶜ.neighborFinset u := by
      intro w hw
      have hwu : w ∈ I := Finset.mem_of_mem_erase hw
      have hne : w ≠ u := Finset.ne_of_mem_erase hw
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj]
      exact ⟨fun h => hne h.symm, fun h => hI.isIndepSet hwu hu hne h.symm⟩
    have h4 : (I.erase u).card ≤ (Gᶜ.neighborFinset u).card := Finset.card_le_card h3
    have h5 : (Gᶜ.neighborFinset u).card ≤ (Gᶜ.neighborFinset s).card := by
      rw [← SimpleGraph.degree, ← SimpleGraph.degree, h2]
      exact SimpleGraph.degree_le_maxDegree (G := Gᶜ) u
    have h6 : (I.erase u).card = I.card - 1 := Finset.card_erase_of_mem hu
    have h7 : I.card = G.indepNum := hIcard
    omega

/-- In a connected graph on at least two vertices every neighbourhood independence number is at
least one. -/
lemma one_le_indepNeighborsCard {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] [Nontrivial W] (h : H.Preconnected) (v : W) :
    1 ≤ indepNeighborsCard H v := by
  classical
  obtain ⟨y, hy⟩ : ∃ y : W, y ≠ v := exists_ne v
  obtain ⟨p⟩ := h v y
  obtain ⟨z, hz⟩ : ∃ z, H.Adj v z := by
    cases p with
    | nil => exact absurd rfl hy
    | cons h' _ => exact ⟨_, h'⟩
  refine le_trans ?_ (card_le_indepNeighborsCard (G := H) (v := v) (t := {z}) ?_ ?_)
  · simp
  · intro w hw
    rw [Finset.mem_singleton] at hw
    subst hw
    exact hz
  · intro a ha b hb hab
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) hab

set_option maxHeartbeats 2000000 in
/-- WOWII [Conjecture 111](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph `G`,
`α(G) ≤ ⌈1 + |N̄(S)| · (l(G) - 1)⌉`,
where `α(G)` is the independence number, `S` is the set of vertices of maximum degree in the
complement `Gᶜ`, `N̄(S)` is the set of vertices adjacent in `Gᶜ` to a vertex of `S`, and `l(G)` is
the average over `v` of the independence number of the subgraph of `G` induced by the open
neighbourhood of `v`. -/
theorem conjecture111 (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected) :
    let S := Finset.univ.filter fun v => Gᶜ.degree v = Gᶜ.maxDegree
    let NS := Finset.univ.filter fun w => ∃ v ∈ S, Gᶜ.Adj v w
    (G.indepNum : ℤ) ≤ ⌈1 + (NS.card : ℝ) * (l G - 1)⌉ := by
  classical
  dsimp only
  set S : Finset V := Finset.univ.filter (fun v => Gᶜ.degree v = Gᶜ.maxDegree) with hS
  set NS : Finset V := Finset.univ.filter (fun w => ∃ v ∈ S, Gᶜ.Adj v w) with hNS
  haveI : Nonempty V := h.nonempty
  set n : ℤ := (Fintype.card V : ℤ) with hn
  set m : ℤ := (NS.card : ℤ) with hm
  set T : ℤ := ∑ v, (indepNeighborsCard G v : ℤ) with hT
  have hnpos : 0 < n := by
    have h1 : 0 < Fintype.card V := Fintype.card_pos
    have h2 : (0 : ℤ) < (Fintype.card V : ℤ) := by exact_mod_cast h1
    simpa [hn] using h2
  have hcastT : ((T - n : ℤ) : ℝ) = (T : ℝ) - (n : ℝ) := by
    push_cast
    ring
  have hcastn : ((Fintype.card V : ℝ)) = (n : ℝ) := by
    rw [hn]
    push_cast
    ring
  have hl : l G - 1 = ((T - n : ℤ) : ℝ) / (n : ℝ) := by
    have h1 : (∑ v, (indepNeighborsCard G v : ℝ)) = (T : ℝ) := by
      rw [hT]
      push_cast
      simp
    have hn0 : ((Fintype.card V : ℝ)) ≠ 0 := by
      rw [hcastn]
      have h2 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
      exact ne_of_gt h2
    rw [l, averageIndepNeighbors]
    simp only [indepNeighbors]
    rw [h1, hcastn, hcastT]
    field_simp
  rcases eq_or_ne (Fintype.card V) 1 with hn1 | hn1
  · -- one vertex: `|N̄(S)| = 0` and `α(G) ≤ 1`
    haveI : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hn1)
    have hNS0 : NS.card = 0 := by
      rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
      rintro ⟨w, hw⟩
      rw [hNS, Finset.mem_filter] at hw
      obtain ⟨-, v, -, hadj⟩ := hw
      exact hadj.ne (Subsingleton.elim v w)
    have hα : G.indepNum ≤ 1 := by
      obtain ⟨t, ht⟩ := G.exists_isNIndepSet_indepNum
      have h1 : G.indepNum = t.card := ht.card_eq.symm
      have h2 : t.card ≤ 1 := le_trans (Finset.card_le_univ t) (le_of_eq hn1)
      omega
    have hzero : (NS.card : ℝ) = 0 := by rw [hNS0]; simp
    rw [hzero, zero_mul, add_zero]
    have : (G.indepNum : ℤ) ≤ 1 := by exact_mod_cast hα
    have hceil : ⌈(1 : ℝ)⌉ = 1 := by simp
    calc (G.indepNum : ℤ) ≤ 1 := this
      _ = ⌈(1 : ℝ)⌉ := hceil.symm
  · -- at least two vertices
    have hn2 : 2 ≤ Fintype.card V := by omega
    haveI : Nontrivial V := ⟨Fintype.one_lt_card_iff.mp (by omega)⟩
    have hpos : ∀ v : V, 1 ≤ indepNeighborsCard G v :=
      fun v => one_le_indepNeighborsCard h.preconnected v
    obtain ⟨I, hI⟩ := G.maximumIndepSet_exists
    have hIcard : I.card = G.indepNum := maximumIndepSet_card_eq_indepNum I hI
    -- (A) the averaging estimate
    have hA : (G.indepNum : ℤ) - 1 ≤ T - n := by
      have h1 := sum_lam_ge (H := G) h I hI.isIndepSet
      rw [hIcard] at h1
      have h2 : (∑ x : V, ((indepNeighborsCard G x : ℤ) - 1)) = T - n := by
        rw [hT, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_one, ← hn]
      linarith
    -- (B) the double count
    have hB : (∑ u ∈ I, (G.degree u : ℤ)) + (G.indepNum : ℤ) ≤ T := by
      have h1 := sum_lam_ge_degsum (H := G) hI hpos
      rw [hIcard] at h1
      rw [hT]
      exact h1
    -- (C) degree counting against the complement neighbourhood
    have hC : (G.indepNum : ℤ) * (n - m) - 1 ≤ ∑ u ∈ I, (G.degree u : ℤ) := by
      have h1 := degsum_ge (G := G) hS hNS hI
      rw [hIcard, ← hn, ← hm] at h1
      exact h1
    -- (D) the complement neighbourhood is large
    have hD : (G.indepNum : ℤ) - 1 ≤ m := by
      have h1 := indepNum_le_NS_card (G := G) hS hNS hI
      have h2 : (G.indepNum : ℤ) ≤ (NS.card : ℤ) + 1 := by exact_mod_cast h1
      rw [hm]
      linarith
    by_cases ha1 : (G.indepNum : ℤ) ≤ 1
    · -- `α(G) ≤ 1`: the right-hand side is at least one
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := by
        have : (0 : ℤ) ≤ m := by rw [hm]; positivity
        exact_mod_cast this
      have hl1 : (1 : ℝ) ≤ l G := by
        have h3 : ∀ v : V, (1 : ℤ) ≤ (indepNeighborsCard G v : ℤ) := fun v => by
          exact_mod_cast hpos v
        have h4 : (n : ℤ) ≤ T := by
          rw [hT, hn]
          calc ((Fintype.card V : ℤ)) = ∑ _v : V, (1 : ℤ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            _ ≤ ∑ v : V, (indepNeighborsCard G v : ℤ) := Finset.sum_le_sum fun v _ => h3 v
        have h5 : (n : ℝ) ≤ (T : ℝ) := by exact_mod_cast h4
        have h6 : (∑ v, (indepNeighborsCard G v : ℝ)) = (T : ℝ) := by
          rw [hT]; push_cast; simp
        have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
        rw [l, averageIndepNeighbors]
        simp only [indepNeighbors]
        rw [h6]
        have hden : ((Fintype.card V : ℝ)) = (n : ℝ) := by
          rw [hn]
          push_cast
          ring
        rw [hden, le_div_iff₀ hn0, one_mul]
        linarith
      have h1 : (1 : ℝ) ≤ 1 + (m : ℝ) * (l G - 1) := by
        have h2 : (0 : ℝ) ≤ (m : ℝ) * (l G - 1) := mul_nonneg hm0 (by linarith)
        linarith
      have h3 : (G.indepNum : ℤ) ≤ 1 := ha1
      have h1' : (1 : ℝ) ≤ 1 + ((NS.card : ℝ)) * (l G - 1) := by
        rw [hm] at h1
        exact h1
      have h4 : (1 : ℤ) ≤ ⌈1 + ((NS.card : ℝ)) * (l G - 1)⌉ := by
        rw [Int.le_ceil_iff]
        push_cast
        linarith
      exact le_trans h3 h4
    · -- `α(G) ≥ 2`: the main estimate
      have ha2' : (2 : ℤ) ≤ (G.indepNum : ℤ) := by omega
      -- work over the reals
      set A : ℝ := ((G.indepNum : ℤ) : ℝ) with hAdef
      set M : ℝ := (m : ℝ) with hMdef
      set N : ℝ := (n : ℝ) with hNdef
      set tR : ℝ := (T : ℝ) - (n : ℝ) with htRdef
      have hNpos : (0 : ℝ) < N := by
        rw [hNdef]
        exact_mod_cast hnpos
      have hA2 : (2 : ℝ) ≤ A := by
        rw [hAdef]
        exact_mod_cast ha2'
      have htR : ((T - n : ℤ) : ℝ) = tR := by
        rw [htRdef, hcastT]
      have hlR : l G - 1 = tR / N := by
        rw [hl, htR, hNdef]
      have hAreal : A - 1 ≤ tR := by
        have h1 : ((G.indepNum : ℤ) : ℝ) - 1 ≤ ((T - n : ℤ) : ℝ) := by
          have h2 : ((G.indepNum : ℤ) - 1 : ℤ) ≤ T - n := hA
          exact_mod_cast h2
        rw [htR] at h1
        rw [hAdef]
        linarith
      have hMreal : A - 1 ≤ M := by
        have h1 : ((G.indepNum : ℤ) : ℝ) - 1 ≤ (NS.card : ℝ) := by
          have h2 : ((G.indepNum : ℤ) - 1 : ℤ) ≤ (NS.card : ℤ) := by
            have h3 := hD
            rw [hm] at h3
            exact h3
          exact_mod_cast h2
        rw [hAdef, hMdef, show (m : ℝ) = ((NS.card : ℤ) : ℝ) from by rw [hm]]
        exact h1
      have hCreal : A * (N - M) - 1 ≤ (∑ u ∈ I, (G.degree u : ℤ) : ℝ) := by
        have h1 : ((G.indepNum : ℤ) * (n - m) - 1 : ℤ) ≤ ∑ u ∈ I, (G.degree u : ℤ) := hC
        have h2 : (((G.indepNum : ℤ) * (n - m) - 1 : ℤ) : ℝ)
            ≤ ((∑ u ∈ I, (G.degree u : ℤ) : ℤ) : ℝ) := by exact_mod_cast h1
        have h3 : (((G.indepNum : ℤ) * (n - m) - 1 : ℤ) : ℝ) = A * (N - M) - 1 := by
          rw [hAdef, hNdef, hMdef]
          push_cast
          ring
        have h4 : ((∑ u ∈ I, (G.degree u : ℤ) : ℤ) : ℝ) = (∑ u ∈ I, (G.degree u : ℤ) : ℝ) := by
          push_cast
          rfl
        rw [h3, h4] at h2
        exact h2
      have hBreal : (∑ u ∈ I, (G.degree u : ℤ) : ℝ) + A ≤ tR + N := by
        have h1 : ((∑ u ∈ I, (G.degree u : ℤ)) + (G.indepNum : ℤ) : ℤ) ≤ T := hB
        have h2 : (((∑ u ∈ I, (G.degree u : ℤ)) + (G.indepNum : ℤ) : ℤ) : ℝ) ≤ (T : ℝ) := by
          exact_mod_cast h1
        have h3 : (((∑ u ∈ I, (G.degree u : ℤ)) + (G.indepNum : ℤ) : ℤ) : ℝ)
            = (∑ u ∈ I, (G.degree u : ℤ) : ℝ) + A := by
          rw [hAdef]
          push_cast
          ring
        have h4 : (T : ℝ) = tR + N := by
          rw [htRdef, hNdef]
          ring
        rw [h3, h4] at h2
        exact h2
      have hkey : A * M ≥ (A - 1) * N - (tR - A + 1) := by
        have h1 : (∑ u ∈ I, (G.degree u : ℤ) : ℝ) ≤ tR + N - A := by linarith
        nlinarith
      rw [Int.le_ceil_iff, hlR]
      have hsum1 : (1 : ℝ) + M * (tR / N) = (N + M * tR) / N := by
        field_simp
      have hAconv : ((G.indepNum : ℤ) : ℝ) = A := hAdef.symm
      have hMconv : ((NS.card : ℝ)) = M := by
        rw [hMdef, show (m : ℝ) = ((NS.card : ℤ) : ℝ) from by rw [hm]]
        simp
      by_cases htn : N ≤ tR
      · -- `t ≥ n`: the estimate is at least `m + 1`
        have hM0 : (0 : ℝ) ≤ M := by linarith
        rw [hAconv, hMconv, hsum1, lt_div_iff₀ hNpos]
        nlinarith [hMreal, hM0, htn]
      · -- `t < n`
        push Not at htn
        have ht0 : (0 : ℝ) < tR := by linarith
        have hA0 : (0 : ℝ) < A := by linarith
        have hshift : (0 : ℝ) ≤ tR - A + 1 := by linarith
        -- `A * M * tR ≥ N * (A - 1)^2 > A * (A - 2) * N`
        have s1 : A * M * tR ≥ ((A - 1) * N - (tR - A + 1)) * tR := by
          have := mul_le_mul_of_nonneg_right hkey (le_of_lt ht0)
          linarith
        have s2 : tR * (tR - A + 1) ≤ N * (tR - A + 1) :=
          mul_le_mul_of_nonneg_right (le_of_lt htn) hshift
        have s3 : (A - 1) * N * tR ≥ (A - 1) * N * (A - 1) := by
          refine mul_le_mul_of_nonneg_left hAreal ?_
          exact mul_nonneg (by linarith) (le_of_lt hNpos)
        have s4 : (A - 1) * (A - 1) > A * (A - 2) := by nlinarith
        have s5 : N * ((A - 1) * (A - 1)) > N * (A * (A - 2)) :=
          mul_lt_mul_of_pos_left s4 hNpos
        have s6 : A * M * tR ≥ N * ((A - 1) * (A - 1)) := by nlinarith [s1, s2, s3, hAreal, hA2]
        have s7 : A * M * tR > A * ((A - 2) * N) := by nlinarith [s5, s6]
        have hkey6 : M * tR > (A - 2) * N := by nlinarith [s7, hA0]
        rw [hAconv, hMconv, hsum1, lt_div_iff₀ hNpos]
        have h4 : ((A - 1) * N) = (A - 2) * N + N := by ring
        linarith

end ProofGen.Conjecture111
