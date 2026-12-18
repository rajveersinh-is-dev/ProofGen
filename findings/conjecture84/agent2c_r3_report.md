# WOWII Conjecture 84 (δ=1): `tree(G) ≥ 2·rad(G)`

Subagent 2c report.  This file concerns only:

1. a clean mathematical proof, suitable as a skeleton for Lean 4 formalization, that
   when `δ(G)=1` and `rad(G) ≤ 2`, always `tree(G) ≥ 2·rad(G)`; and
2. an empirical investigation of the radius-3 case `δ(G)=1`, `rad(G)=3`:
   can such a connected graph have `tree(G) ≤ 5` (i.e. fall short of `tree(G) ≥ 6 = 2·rad(G)`)?

No `sorry`, `admit`, custom axioms, or soundness bypasses are used.  The
mathematical proof below is not asserted to be Lean-machine-checked; no Lean
file was created or built for this report.  The Node.js search is empirical,
not a proof of non-existence.

--------------------------------------------------------------------------------
## 0. Definitions (normalized for Lean)

Let `G = (V,E)` be a finite simple undirected connected graph, `|V| = n ≥ 1`.

* `dist_G(x,y)` = length (number of edges) of a shortest `x–y` path; `dist(x,x)=0`.
* `ecc_G(v) = max_{w∈V} dist_G(v,w)`.
* `rad(G) = min_{v∈V} ecc_G(v)`.  For connected `G`, `rad(G)` is finite.
* `δ(G) = min_{v∈V} deg_G(v)`.  Condition `δ(G)=1` means **minimum degree exactly 1**;
  in particular `G` has a leaf and `n ≥ 2`.
* `tree(G) = max{ |S| : S ⊆ V, G[S] is connected and acyclic }`, the order of a
  largest induced tree.  A single vertex counts as an induced `K1`; an edge counts
  as induced `K2`.  (This matches the hints `K2` for radius 1 and induced `P4`
  for radius 2.)
* A subgraph `H` is **induced** if for `x,y ∈ V(H)`, `xy ∈ E(H)` iff `xy ∈ E(G)`.
* `P_k` = path on `k` vertices; `K_{1,r}` = star with `r` leaves; `K_n` = complete graph.

**Target theorem (part 1).** If `G` connected, `δ(G)=1`, and `rad(G) ≤ 2`, then
`tree(G) ≥ 2·rad(G)`.

--------------------------------------------------------------------------------
## 1. Reusable lemmas

### Lemma 1 — `leaf_of_minDegree_one`

If `G` connected, `n ≥ 2`, and `δ(G)=1`, then there exist distinct `u,v ∈ V` such
that `N_G(u) = {v}` (`u` is a **leaf**, `deg(u)=1`).

*Proof.* `δ(G)=1` says every vertex has degree `≥1`, and some vertex `u` has
degree exactly `1`.  `G` connected with `n≥2` forces `u`'s unique neighbor `v`
to exist and `v ≠ u`. ∎

For Lean this is the leaf-extraction step; `δ(G)=1` already rules out isolated
vertices and the one-vertex graph.

### Lemma 2 — `no_rad_zero_of_minDegree_one`

If `G` connected and `δ(G)=1`, then `rad(G) ≥ 1`.  In fact `rad(G)=0 ⇔ n=1`,
which contradicts `δ(G)=1`.

*Proof.* `ecc(v)=0` iff `v` is the only vertex.  `δ(G)=1` requires `n≥2`.
Every vertex in a connected `n≥2` graph has eccentricity `≥1`, so `rad(G)≥1`. ∎

### Lemma 3 — `edge_K2_induced`

If `uv ∈ E`, then `G[{u,v}]` is induced `K2`, hence `tree(G) ≥ 2`.

*Proof.* The only possible edge on `{u,v}` in a simple graph is `uv`, which is
present.  Two vertices plus one edge form a tree. ∎

### Lemma 4 — `shortestPath_induced`

If `dist(a_0,a_k)=k` and `a_0-a_1-…-a_k` is a shortest path, then
`G[{a_0,…,a_k}]` is an induced `P_{k+1}`.  In particular there are **no chords**
`a_i a_j` with `|i-j| ≥ 2`, because such a chord would give a shorter
`a_0–a_k` path.  (Also `a_0 a_k ∉ E` for `k≥2`.)

*Proof.* `a_{i}a_{i+1} ∈ E`.  If `a_i a_j ∈ E` for `j > i+1`, then
`a_0…a_i a_j…a_k` has length `k-(j-i)+1 < k`, contradicting `dist=k`. ∎

### Lemma 5 — `leaf_extension_induced`

Let `u` be a leaf with `N(u)={v}`, and let `v-a_1-…-a_k` be a shortest path
(`k≥1`, `a_k = w`, `dist(v,w)=k`).  Then
`S = {u,v,a_1,…,a_k}` induces a tree `P_{k+2}` (indeed `P_{k+2}` with leaf `u`
attached to `v`, and no chords on `v,a_1,…,a_k`).

*Proof.* `uv ∈ E`; `u` has no other incident edges, so `u` is adjacent only to
`v` in `G[S]`; in particular no `u a_i`, `u w` for `i≥1`.  The path
`v-a_1-…-a_k` is shortest, so by Lemma 4 it is induced.  No `v w` for `k≥2`;
for `k=1`, `v-a_1` is the only edge on `{v,a_1}`.  Vertices are distinct:
`u≠v`, `u≠a_i`, `u≠w`, `v≠a_i`, `v≠w`, `a_i≠a_j`, `a_i≠w`.  Connected, `|S|=k+2`,
`k+1` edges. ∎

--------------------------------------------------------------------------------
## 2. Part 1 proof: `δ=1`, `rad ≤ 2` ⇒ `tree(G) ≥ 2·rad(G)`

**Theorem `tree_ge_two_rad_of_delta_one_rad_le_two`.**
Let `G` be connected simple, `δ(G)=1`, `rad(G) ≤ 2`.  Then `tree(G) ≥ 2·rad(G)`.

*Proof.* By Lemma 2, `rad(G) ≥ 1`.  Combined with `rad(G) ≤ 2`, there are two
cases.  `tree(G)` is monotone in the target: it suffices to exhibit an induced
tree of order `2·rad(G)`.

### Case `rad(G) = 1`  (target `tree(G) ≥ 2`)

By Lemma 1 pick a leaf `u` with neighbor `v`.  By Lemma 3, `G[{u,v}]` is induced
`K2`.  Hence `tree(G) ≥ 2 = 2·rad(G)`.

*Optional strengthening.* `rad(G)=1` for a connected graph means every vertex has
eccentricity `≤1`, i.e. `G` is complete `K_n`; `δ(G)=1` forces `n=2`, so `G=K2`.
But the edge `K2` argument already suffices. ∎

### Case `rad(G) = 2`  (target `tree(G) ≥ 4`)

By Lemma 1 pick a leaf `u`, `N(u)={v}`.  (The interior vertex of the length-2
shortest path below is named `x`; it is **not** required to be the radius-2
center.)

1. `ecc(v) ≥ rad(G) = 2`, because `rad(G)=min_z ecc(z)`.  (Note `rad` is a
   **minimum**, not a bound `ecc(v)≤rad`; `ecc(v)` itself can be `2`, `3`, or `4`.
   Since `rad(G)=2`, no vertex has `ecc=1`, but `rad(G)=2` does not by itself
   cap `ecc(v)` at `2`.)  We do **not** need `ecc(v)=2`.
2. `ecc(v)=1` is impossible here anyway: `ecc(v)≥rad(G)=2`.  (It would mean `v`
   adjacent to every other vertex, giving `rad(G)≤1`, contradicting `rad(G)=2`.)
3. `ecc(v) ≥ 2`, so pick `X ∈ V` with `dist(v,X) ≥ 2`; let `L=dist(v,X)≥2`
   and let `v-p_1-p_2-…-p_L` be a shortest `v–X` path (`p_L=X`).  Since `L≥2`,
   `p_1` and `p_2` exist, `p_1≠p_2`, `p_1` adjacent `v`, `p_1` adjacent `p_2`,
   and `p_2` has `dist(v,p_2)=2`.  (If `L=2`, `p_2=X`; if `L>2`, `p_2` is
   internal; no `v-p_2` edge exists since the path is shortest.)  Rename
   `x=p_1`, `w=p_2`.  `w` has distance **exactly `2`** (not necessarily `X`,
   not necessarily a farthest vertex).  The subpath `v-x-w` is shortest, hence
   induced `P3`.  No vertex repeats; `dist(v,w)=2` forbids a length-1 shortcut
   `vw`.
4. Verify `x` is distinct and the edge pattern of `S={u,v,x,w}` is exactly `P4`:
   * `x ≠ u`,`x ≠ v`,`x ≠ w`; `w ≠ u`,`w ≠ v`; `u ≠ v`.
   * Present: `uv`, `vx`, `xw`.
   * **No `u-x`:** `u` is a leaf, `N(u)={v}`.
   * **No `u-w`:** `u` is a leaf, `N(u)={v}`, and `w≠v`.
   * **No `v-w`:** `dist(v,w)=2`, not `1`.
   * No other edges inside `S`.
   Equivalently, Lemma 5 with `k=2`, `a_1=x`, `a_2=w`, gives induced `P4`.
5. `S` has 4 vertices, connected, acyclic.  Hence `tree(G) ≥ 4 = 2·rad(G)`. ∎

### Combined

```
δ(G)=1, rad(G)≤2
  → rad(G)≥1                         (Lemma 2)
  → rad(G)=1 or rad(G)=2             (case split)
  → induced K2   when rad=1          (Lemma 1+3)
  → induced P4   when rad=2          (Lemma 1+4+5, ecc(v)≥2, shortest path
                                      contains w with dist(v,w)=2; x=predecessor)
  → tree(G) ≥ 2·rad(G).              ∎
```

--------------------------------------------------------------------------------
## 3. Lean 4 formalization notes (no placeholders)

A Lean-ready statement shape (names are suggestions; adjust to the project's
Mathlib API).  The proof obligations are exactly Lemmas 1–5 above.

```lean
-- target theorem (mathematical proof in §2; not machine-checked here)
theorem tree_ge_two_rad_of_delta_one_rad_le_two
    (G : SimpleGraph V) (hconn : G.Connected)
    (hδ : G.minDegree = 1)               -- δ(G)=1
    (hrad : G.radius ≤ 2) :               -- rad(G)≤2
    G.treeNumber ≥ 2 * G.radius
-- proof obligations: §2 (cases radius=1 vs radius=2; exhibit induced K₂ / induced P₄)
-- this block is a *statement shape*, not a Lean-syntax-checked proof term
```

Suggested helper lemma shapes (arguments omitted; argued in §1; not Lean-checked):

* `leaf_of_minDegree_one` : `∃ u v, N(u) = {v} ∧ u ≠ v`
* `no_rad_zero_of_minDegree_one` : `1 ≤ G.radius`
* `induced_K2_of_edge` : `uv ∈ E → induced K₂ on {u,v}`
* `induced_of_shortestPath` : `dist=k → induced P_{k+1}`
* `induced_P4_rad_two` : `δ=1 → rad=2 → ∃ S, |S|=4 ∧ induced P₄`

Formalization requirements aligned with project rules: prove by exhibiting the
induced subgraph; use `dist` shortest-path facts; do **not** weaken the statement
`tree(G) ≥ 2·rad(G)`; introduce no axioms; after any real Lean edit run
`lake build`, check zero errors / zero `declaration uses 'sorry'`, and run
`#print axioms <name>` allowing only `propext`, `Classical.choice`, `Quot.sound`.
None of that machine verification is claimed in this markdown-only report.  As a
baseline check, `lake build` was attempted in `C:\Users\davea\OneDrive\Desktop\ProofGen`;
it exited `1` with `lake : The term 'lake' is not recognized as the name of a
cmdlet, function, script file, or operable program`, i.e. no Lean/Lake tool is
available in this environment, and no Lean project was modified.

--------------------------------------------------------------------------------
## 4. Part 2: radius 3, `δ=1`, can `tree(G) ≤ 5`?

### Restatement

`rad(G)=3` would require `tree(G) ≥ 6`.  Ask: does there exist a connected
simple graph `G` with `δ(G)=1`, `rad(G)=3`, and `tree(G) ≤ 5` (equivalently no
induced tree on 6 vertices; a fortiori no induced `P6`, and `tree(G)≤5`)?

### Partial reduction for radius 3 (always induced `P5`; `P6` when possible)

**Lemma R3 (`induced_P5_rad_three`).** Suppose `δ(G)=1`, `rad(G)=3`, leaf `u`,
`N(u)={v}`.  Then `ecc(v) ≥ 3`.  Choose `w` with `dist(v,w)=3` (take `w` at
distance `3` along a shortest path to a farthest vertex from `v`; existence uses
only `ecc(v)≥3`).  A shortest `v–w` path has form `v-a-b-w`, induced by
Lemma 4.  By Lemma 5 with `k=3`, `S={u,v,a,b,w}` induces `P5`.  Hence
`tree(G) ≥ 5` automatically; radius 3 alone does **not** give `P6`, so `P5` is
not enough for `tree(G) ≥ 6`.

**Remark (extra `P6` when `ecc(v)≥4`).** If `ecc(v) ≥ 4`, pick `w` with
`dist(v,w)=4` on a shortest path `v-a-b-c-w`; Lemma 5 with `k=4` gives induced
`P6`, so `tree(G) ≥ 6`.  Thus any hypothetical `tree(G)≤5`, `rad(G)=3`,
`δ(G)=1` graph forces, for the chosen leaf `u-v`, `ecc(v)=3` (it cannot be
`≤2` since `rad=3`, cannot be `≥4` since that would induce `P6`), plus no
additional induced-tree extension of the `P5`.  (`rad(G)=3` itself does not
bound `ecc(v)` above by `3`; the `tree(G)≤5` hypothesis is what excludes
`ecc(v)≥4`.)  Lemma R3 is only a reduction; it is **not** a full proof of
`tree(G)≥6`, and none is claimed here.

--------------------------------------------------------------------------------
## 5. Empirical test: `check_r3.js`

Script written to:

```
C:/Users/davea/.gemini/antigravity/brain/2c1a6e4e-49f1-41c8-bde9-bd299dc1fd4e/scratch/check_r3.js
```

Run (Node.js `v26.14.0`):

```
node C:/Users/davea/.gemini/antigravity/brain/2c1a6e4e-49f1-41c8-bde9-bd299dc1fd4e/scratch/check_r3.js
```

Full machine output written to `check_r3_results.json` in the same scratch
directory.  The script does **not** read `agent1_search_report.md` or
`problems.yaml`.

### Exact predicates

* `isConnected`, `minDegree`, `eccentricities`, `radius`, `diameter`: BFS.
* `isTarget(G) = isConnected(G) && minDegree(G)===1 && radius(G)===3`.
* `hasInducedTreeSize(G,k)`: brute-force `k`-subsets; induced connected +
  `edgeCount = k-1`.
* `tree(G) = largestInducedTree(G)`: `k` descending from `n`.
* **hot path:** `tree(G) ≤ 5 ⇔ !hasInducedTreeSize(G,6)`.
* `P6-free`: `!hasInducedP6` (induced tree on 6 vertices, max degree ≤2).
* `K_{1,4}-free`: `!hasInducedK14` (center + 4 pairwise nonadjacent neighbors).
* **2-branch (interpreted):** `isTwoBranch = no induced tree with ≥3 leaves`
  (induced trees are paths / at most two branch ends).  Also reports
  `twoBranchVertex = no induced tree with ≥3 vertices of degree ≥3`.  Because
  the `2-branch` term is ambiguous without the source database, both stricter
  and weaker readings are reported; the key test `tree(G)≤5` is independent.

Sanity checks run separately: `C6` → tree 5, no size-6; `P6` → tree 6, not
P6-free; `K_{1,4}` → tree 5, not K_{1,4}-free, not 2-branch; `C5+leaf` (n=6,
radius 2, tree 5, P6-free, K_{1,4}-free) is **not** a radius-3 target;
`C6+leaf` (n=7, radius 3, tree 6, not P6-free) has `tree(G)=6`, not `≤5`.

### Search space (n=10..20)

For every `n ∈ {10,11,…,20}`:

* deterministic constructions: clique + pendant path (lengths 1,2,3);
  `C6` + pendant leaf + chord `2-5` padded to `n`; two cliques joined by one
  edge + pendant leaf;   (none happened to satisfy `rad=3`);
* random connected graphs: random spanning tree on `n-1` core vertices +
  forced pendant leaf on a random core vertex + extra core edges with
  `p ∈ {0.1,0.15,0.2,0.3,0.45}`; 200 iterations per `p` per `n`;
  deterministic seed `0xC0FFEE`.  Filter to `isTarget`.
* Additional informal random check for `n=4..9` (not part of script output)
  also found no radius-3 `δ=1` target with `tree≤5`.

### Filters requested

The candidate stream is tested for `P6-free`, `K_{1,4}-free`, `2-branch`,
and `tree(G)≤5`, in combination.  `hasInducedTreeSize6` is exactly `!tree≤5`.

### Observed output (this run)

```
{
  "totalTargetsSeen": 3674,
  "totalTargetsTreeGe6": 3674,
  "totalTargetsTreeLe5": 0,
  "numFoundAnyTreeLe5": 0,
  "numFoundAnyTreeLe4": 0,
  "numFoundTargetP6freeK14freeTwoBranchTreeLe5": 0
}
n=10 targetsSeen=205 treeGe6=205 treeLe5=0 constructiveTargets=0 minTreeAmongTreeLe5=null
n=11 targetsSeen=251 treeGe6=251 treeLe5=0 constructiveTargets=0 minTreeAmongTreeLe5=null
n=12 targetsSeen=275 treeGe6=275 treeLe5=0 constructiveTargets=0 minTreeAmongTreeLe5=null
n=13 targetsSeen=317 treeGe6=317 treeLe5=0 constructiveTargets=0 minTreeAmongTreeLe5=null
n=14 targetsSeen=336 treeGe6=336 treeLe5=0 constructiveTargets=0 minTreeAmongTreeLe5=null
n=15 targetsSeen=363 treeGe6=363 treeLe5=0 constructiveTargets=0 minTreeAmongTreeLe5=null
n=16 targetsSeen=372 treeGe6=372 treeLe5=0 constructiveTargets=0 minTreeAmongTreeLe5=null
n=17 targetsSeen=392 treeGe6=392 treeLe5=0 constructiveTargets=0 minTreeAmongTreeLe5=null
n=18 targetsSeen=374 treeGe6=374 treeLe5=0 constructiveTargets=0 minTreeAmongTreeLe5=null
n=19 targetsSeen=385 treeGe6=385 treeLe5=0 constructiveTargets=0 minTreeAmongTreeLe5=null
n=20 targetsSeen=404 treeGe6=404 treeLe5=0 constructiveTargets=0 minTreeAmongTreeLe5=null
```

Total `totalTargetsSeen = 205+251+275+317+336+363+372+392+374+385+404 = 3674`.
Every one of the 3674 radius-3 `δ=1` targets had `hasInducedTreeSize6 = true`,
hence `tree(G) ≥ 6`, hence `tree(G) ≤ 5` **did not occur**.  No tree-4 case
either.  No `P6-free` + `K_{1,4}-free` + `2-branch` + `tree≤5` combination.
No constructive candidate satisfied `rad=3` in this version.

--------------------------------------------------------------------------------
## 6. Answer to part 2

**Can a connected graph with `δ(G)=1`, `rad(G)=3` have `tree(G) ≤ 5`?**

* Proven here for `rad ≤ 2`: no need; part 1 covers `rad=1,2`.  For radius 3 we
  give only a reduction (`tree≥5` always; `P6` excluded if `tree≤5`; `ecc(v)=3`
  forced for the leaf-neighbor), **not** a full proof.
* **Empirically (this search):** no.  Across 3674 radius-3 `δ=1` targets for
  `n=10..20` (plus deterministic constructions and an informal `n=4..9` random
  check), zero had `tree(G) ≤ 5`; in particular no `P6-free` + `K_{1,4}-free` +
  `2-branch` + `tree≤5` example, and no `tree(G)≤4`.  The conjectured bound
  `tree(G) ≥ 2·rad(G)` i.e. `tree(G) ≥ 6` held in every tested case.
* **Honesty boundary:** the script is a finite empirical test, not exhaustive
  enumeration and not a Lean proof.  It does not establish `tree(G)≥6` for all
  `δ=1`, `rad=3` graphs; it only reports that no `tree(G)≤5` counterexample was
  found in the tested classes (`P6-free`, `K_{1,4}-free`, `2-branch`,
  `n=10..20`, plus small-`n` random checks).  Radius-3 mathematical proof is
  left as the open next step; part 1 (`rad≤2`) has a complete mathematical
  proof in §2 (not Lean-machine-verified; see §3).

--------------------------------------------------------------------------------
## 7. Artifacts

* This report: `.../scratch/agent2c_r3_report.md`
* Script: `.../scratch/check_r3.js`
* Raw results: `.../scratch/check_r3_results.json`
* (Absolute base `C:/Users/davea/.gemini/antigravity/brain/2c1a6e4e-49f1-41c8-bde9-bd299dc1fd4e/scratch/`.)
* Did not read `agent1_search_report.md`; did not read `problems.yaml`.
