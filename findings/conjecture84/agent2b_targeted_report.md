# Subagent 2b — Targeted search + proof analysis, WOWII Conjecture 84 (δ=1 case)

**Claim under test.** Every finite simple **connected** graph `G` with minimum degree
`δ(G) = 1` satisfies

```
tree(G)  ≥  2 · rad(G).
```

**Exact definitions** (taken verbatim from `ProofGen/Conjecture84.lean` in this repo, not invented):

- `rad(G)` = **radius** = min over `v` of eccentricity `max_w dist(v,w)`, graph-theoretic distance on a connected graph
  (`SimpleGraph.edist`, `Finset.inf` over `univ`). `rad(G) = 0` only for a single vertex; connected `n ≥ 2` ⇒ `rad ≥ 1`.
- `tree(G)` = `largestInducedTreeSize` = **maximum number of vertices of an induced subtree**: max `S.card` over `S`
  such that `(G.induce S).IsTree`, i.e. induced subgraph is **connected and acyclic** (a tree; singletons count, `tree ≥ 1`).
  Equivalently max `k` with an induced `S`, `|S|=k`, induced-edge-count `= k-1`, and `S` connected inside `G`.
- The Lean theorem is stated as `2 * rad / δ ≤ tree`; the `δ=1` case is exactly `2·rad ≤ tree`. Conjecture remains
  **unproved** in `ProofGen/Conjecture84.lean`; this report does **not** claim a Lean proof, does not touch the repo,
  adds no `sorry`/axiom, and runs no `lake build` (nothing in the Lean project was modified).

**Artifact.** Fast dependency-free Node.js search script written to

```
C:\Users\davea\.gemini\antigravity\brain\2c1a6e4e-49f1-41c8-bde9-bd299dc1fd4e\scratch\targeted_conj84.js
```

Ran with **Node v26.14.0**. Logs: `conj84_run_full.log`, `conj84_run.log`. Seeded PRNG (mulberry32); deterministic.
Reproduce:

```powershell
$env:ANNEAL_ITERS=4000; $env:ANNEAL_RESTARTS=6; $env:RANDOM_SAMPLES=4000
node C:\Users\davea\.gemini\antigravity\brain\2c1a6e4e-49f1-41c8-bde9-bd299dc1fd4e\scratch\targeted_conj84.js
```

---

## 1. Reduction: which graphs can possibly be counterexamples

Let `r = rad(G)`, `d = diam(G)`. (Connected `n ≥ 2`.) All lemmas below are proved; several are also re-checked
numerically in the script's self-tests.

- **Lemma A (tree ≥ diam+1).** A *diametral* shortest path has `d+1` vertices. A shortest path is **chordless**
  (any chord `x_i–x_j`, `j ≥ i+2`, would give a shorter `x_0…x` path, contradicting shortestness; it cannot replace a
  consecutive edge because `G` is simple), hence it is an **induced path**, hence an induced tree on `d+1` vertices.
  Therefore `tree(G) ≥ d + 1`. *(Self-test `automatic case … OK`, and `tree(P_k)=k`.)*
- **Lemma B (automatic region).** If `d ≥ 2r − 1`, then `tree ≥ d+1 ≥ 2r`. No counterexample can have `d ≥ 2r − 1`.
  *(Self-test `automatic case diam>=2r-1 => tree>=2r … OK`.)*
- **Lemma C (rad = 1).** `rad=1` ⇒ center `c` adjacent to all; `n ≥ 2`. `δ=1` ⇒ some **leaf** `u` (deg 1). `u≠c`;
  `u`'s only neighbour is `c`. Edge `c–u` ⇒ `tree ≥ 2 = 2·rad`. ∎
- **Lemma D (rad = 2 ⇒ P₄).** `rad=2`, `δ=1`. Let `u` be a leaf, `v` its unique neighbour. `v` is **not** adjacent to
  everyone (else `rad ≤ 1`); since `rad ≤ 2`, `ecc(v)=2`, so `∃ x` with `dist(v,x)=2`, `x ≠ v`, `x ≠ u`. Then `x` has a
  neighbour `y` with `v–y–x`, `y≠u`, `y≠v`, `y≠x`. `u–v–y–x` is an **induced `P₄`**: `u` (leaf) is adjacent only to
  `v`; `v≮x` (dist 2); `u≮x`, `u≮y`; `v–y`, `y–x` are the only other edges. `tree ≥ 4 = 2·rad`. ∎
  *(Matches task note “leaf u-v plus dist-2 vertex from v gives P4”; self-test `delta=1 & rad<=2 => tree>=2r … OK`.)*
- **Lemma E (center is not a leaf).** If `c` has `ecc(c)=r` and is a leaf with neighbour `w`, then `dist(c,x)=1+dist(w,x)`
  for `x≠c`, so `ecc(c)=1+ecc(w)=r`, i.e. `ecc(w)=r−1`, so `rad ≤ r−1`, contradicting `rad=r`. Hence **`c` is not a
  leaf**, `c ≠ u`, and `w ≠ c`. ∎ (Empirically confirmed on the tight example `C₆+leaf`.)

**Consequence (the hard region).** By Lemmas B, C, D, any counterexample must satisfy

```
δ(G) = 1,   rad(G) ≥ 3,   diam(G) ≤ 2·rad(G) − 2,   n ≥ 2.
```

This is exactly the filter the script applies. Note `diam ≤ 2r−2` (not just `diam ≤ 2r−1`): `diam ≥ 2r−1` is Lemma B.
Two subcases inside the hard region: **`diam = 2r−2`** (then `tree ≥ diam+1 = 2r−1`, need **+1** more) and
**`diam < 2r−2`** (`tree ≥ diam+1 ≤ 2r−2`, need **≥2** more); Lemma A alone never finishes in the hard region.

---

## 2. What was searched (n = 7…16), and correctness of the invariant

Scope requested: `n ∈ [7,16]`, `δ=1`, `rad ≥ 3`, `diam ≤ 2·rad − 2`. We searched this hard region **and** the full
`δ=1 ∧ rad≥3` scope (unfiltered `diam`), because any `diam ≥ 2r−1` case is already proved (Lemma B). We separately
**exhaustively** verified `n ≤ 6`. `rad ≤ 2` is handled analytically (Lemmas C/D) and sampled numerically.

**(A) Targeted constructions** (`1175` generated for `n=7..16`, `261` in scope, `178` in hard region):
- **clique blowups + leaf**: lexicographic `H[K_{s_i}]` (replace each vertex of a base `H` by a clique, all cross-edges
  where `H` has an edge), then add a **leaf**; uniform `s=|H|`-split `n-1=|H|·s` and **single-vertex blowup** variants;
  attach leaf at first/last vertex. Bases: `K_k`, `C_k`, `P_k`, stars, `K_{a,b}`, **Petersen**, **Q_d**.
  δ=1 comes from the added leaf; we still **filter** on `δ=1 ∧ rad≥3 ∧ diam≤2r−2`.
- **Petersen + leaf**: Petersen `K` (n=10, 3-regular, rad=diam=2) + leaf on every attach vertex, `n=11`.
  *(Observed: Petersen+leaf has `rad=2`, so it falls outside `rad≥3`; still evaluated. `tree(Petersen)=7`, self-tested
  against brute force.)*
- **hypercube + leaf**: `Q_d` + leaf; `Q₃+leaf`, `n=9`. *(Observed `rad=3, diam=4, tree=6`, margin `0`; `tree(Q₃)=5`,
  self-tested. `Q₃` itself is `δ=3`.)*
- **circulant + leaf**: `C_m(S)` on `m=n-1`, offsets incl. `{1}`, `{1,2}`, `{1,2,3}`, `{1,3}`, `{2}`, `{1,2,3,4}`,
  `{1,2,4}`, `{1,4}`, all single offsets `C_m(s)`, `s=1..⌊(m-1)/2⌋`, + leaf. δ=1 filter applied.

**(B) Random baseline.** `4000` random connected graphs per `n` (`n=7..16`, edge prob `p ∈ {0.15,0.3,0.5,0.7}`),
then filtered. `2214` in scope, `961` in hard region, min margin `0`.

**(C) Simulated annealing.** Objective (exactly as requested):

```
energy(G) =  ( tree(G) − 2·rad(G) )  +  P·[ δ(G) ≠ 1 ]  +  P·[ rad(G) < 3 ] ,   P = 1000.
```

(Base spec has penalty **only** for `rad<3` or `δ≠1`. A separate optional `--diamPenalty` variant can add `+P·[diam > 2rad−2]`
to target the hard region; **it is OFF in the reported run**, since `diam > 2rad−2` is already proved safe. We track
hard-region best **separately**, unpenalised.) Connectedness is **maintained**: edge-toggle moves that disconnect are
rejected. Per `n`: `4000` iterations × `6` restarts, geometric cooling `T0=4 → Tend=0.02`, seeded. We minimise
`tree−2rad + penalties`; the quantity we report is the **unpenalised margin `tree−2rad`** in the filtered region.

**Correctness of `tree(G)`.** Exact maximum induced tree, computed by branch & bound (order fixed; **cycle-pruning**:
a partial set inducing a cycle can never extend to a tree; bound `chosen + remaining ≤ best` prunes; leaf check
`induced edges = k−1 ∧ connected`). **Cross-checked** vs an independent brute-force `2^n` scan (`maxInducedTreeBrute`):
`[selftest] maxInducedTree vs brute force on 200 random graphs (n<=9): OK`, `tree(Petersen) opt=7 brute=7 OK`,
`tree(Q3) opt=5 brute=5 OK`, `tree(K5)=2`, `tree(P6)=6`, `tree(C6)=5`. Known metrics self-tested: Petersen `2/2`, `Q3`
`3/3`, `Q4` `4/4`, `C5` `2/2`, `C6` `3/3`, `C7` `3/3`, `K5` `1/1`, `P6` `3/5`, star `1/2`, `K3,3` `2/2`. (No `native_decide`
concerns here — this is a standalone Node checker, not Lean; but every reported number comes from an actually executed
deterministic run, and the two independent checkers agree.)

---

## 3. Results (actual run; `conj84_run_full.log`)

| measure | value |
|---|---|
| graphs considered (all sources, incl. n≤16 + annealing outputs) | **41,251** |
| in conjecture scope `δ=1 ∧ rad≥3` | **2,551** |
| in **hard region** `δ=1 ∧ rad≥3 ∧ diam≤2rad−2` | **1,178** |
| **minimum margin `tree−2rad` over scope** | **0** |
| **minimum margin over hard region** | **0** |
| **counterexamples (`margin < 0`)** | **0** |
| exhaustive `n ≤ 6`, all connected `δ=1` graphs | `27,475` checked, min margin `0`, **0** counterexamples, **0** in hard region |

Per-`n` annealing (hard region, unpenalised margin; best over restarts): `n=7→0, 8→0, 9→0, 10→0, 11→0, 12→0, 13→1,
14→1, 15→2, 16→n/a`, global `0` at `n=7`. Random baseline min `0`. Construction min `0`.

**Tight examples (margin 0).** The argmin is **`C₆ + leaf`, `n=7`, `rad=3, diam=4, tree=6, δ=1`** (adjacency
`[98,5,10,20,40,17,1]`; `C₆` `0-1-2-3-4-5-0`, leaf `6` on vertex `0`; centers `{0,1,2,4,5}`, leaf `6` not a center).
Other `margin=0` hard-region members: `C₈+leaf` (`n=9`, `rad=4,diam=5,tree=8`), **`Q₃+leaf`** (`n=9`, `rad=3,diam=4,
tree=6`), `singleBlowup(C6,s=2)+leaf`, `cliqueBlowup(C6,s=1)+leaf`, circulant-`C₆`+leaf, etc. Margin can be `0` but,
in this sample, **never `< 0`**.

**Margin histogram** on `1,178` collected hard-region graphs (`tree−2rad`): `{0:113, 1:139, 2:112, 3:203, 4:232, 5:234,
6:126, 7:19}`. Support `diam==2r−2`: `1075`; `diam<2r−2`: `103`.

---

## 4. Honest verdict on the proposed proof shape

**Question.** Does a proof of `tree(G) ≥ 2·rad(G)` go through by *taking a center `c`, a leaf `u`, and two
disjoint/geodesic branches from `c`*?

### 4.1 The scaffolding is sound; the naive assembly is not a complete proof

**What is genuinely true (proved above):**
1. **Split works.** `tree ≥ diam+1` (Lemma A) + automatic region (Lemma B) reduces everything to the **hard region**
   `δ=1, rad≥3, diam≤2r−2`. This part is rigorous.
2. **`rad=1,2` closed** (Lemmas C/D). This part is rigorous; counterexample needs `rad ≥ 3`.
3. **Center `c` exists** (`ecc(c)=r`) and **`c` is not a leaf** (Lemma E); `c≠u`.
4. **There is at least one `r`-length geodesic from `c`.** `ecc(c)=r` ⇒ `∃ a`, `dist(c,a)=r`, and a shortest `c→a`
   path `P₁` of `r` edges, which is **induced/chordless**. So *one* geodesic branch of full length `r` always exists.
5. **A geodesic branch is induced.** Each shortest path from `c` is chordless internally.
6. **`δ=1` gives a leaf `u`, and leaves attach safely.** A degree-1 vertex `u` has exactly one incident edge `u–w`. If
   `T` is an induced tree with `w ∈ T` and `u ∉ T`, then `T ∪ {u}` is an induced tree (no chord can use `u`, since its
   only neighbour `w` is already in `T`; no new cycle). So **a leaf can always upgrade an induced tree `T` by +1 iff
   `u∉T` and `w∈T`.** This is the real workhorse of the `+1` needed in the `diam=2r−2` subcase.
7. **Hard-case target size.** We only need `2r`; in `diam=2r−2`, `tree≥2r−1`, need `+1`; in `diam<2r−2`, `tree≥diam+1`,
   need `≥ +2`.

### 4.2 Where the naive version **fails** (no completeness; honest gaps)

The claim “center `c` + leaf `u` + **two disjoint geodesic branches from `c`** ⇒ induced tree on `≥2r` vertices” is
**not automatic**. None of the following are implied by `rad=r` + `δ=1`, and each is a real obstruction:

- **(G1) Second branch may not exist / may not be disjoint.** `ecc(c)=r` guarantees **one** `r`-length geodesic, not
  **two**. Two shortest `c→a`, `c→b` paths can **share internal vertices**, merge, or end at the **same** vertex `a=b`.
  Only being geodesic prevents *within-branch* chords, **not cross-branch** chords. (Instrumentation below.)
- **(G2) Cross-chords break inducedness.** Two shortest paths from `c` are individually induced, but edges **between**
  branches can occur. Since both are shortest from `c`, a cross-edge `a_i–b_j` forces `|i−j| ≤ 1`, but it can exist
  (e.g. `a_i–b_i`, `a_i–b_{i+1}`, …). A 2-cycle/triangle or extra edge then makes the **union not a tree**, so its
  induced size drops below `2r`. Counting `2r+1` vertices ≠ induced tree; need **induced edges = vertices−1 ∧
  connected**. **Trimming to restore chordlessness can fall below `2r`.**
- **(G3) Union can be a cycle.** Two internally-disjoint geodesics `c→a` that share endpoint `a` (or cross once) can
  form a **cycle** (e.g. `C₆+leaf`, `c=0`, `a=3`: branches `0-1-2-3`, `0-5-4-3`, union `C₆`, `6` vertices but `6` edges,
  **not** induced tree). Here `tree=6=2r` anyway, but via a **different** induced tree (uses leaf `u`, drops one `C₆`
  vertex), not the naive union. So “union of two branches is the witness” is false; witness must be extracted.
- **(G4) Leaf availability.** `δ=1` guarantees *a* leaf `u`, but **not** that `u ∉ T`, `w∈T`, and `w` chosen to avoid
  new chords in whatever `T` we built; and `u` may itself lie on a diametral path / inside `T`. `w≠c` is not `w∈T`.
  **`u` need not help at all.** Adding `u` to a *maximum* induced tree is impossible (a maximum can't grow); the correct
  question is whether **some** `2r−1`-tree (not necessarily maximum) admits leaf extension.
- **(G5) Specific cheap sub-constructions are insufficient.** Two **natural strengthenings fail numerically** (see §4.3):
  (i) “two disjoint geodesic `r`-branches + chordless union” is **not always** an induced `2r+1`-tree; (ii) “diametral
  induced `2r−1`-path + extra leaf” reaches `2r` in **only part** of the `diam=2r−2` cases. **Failing a sufficient
  construction does not disprove** `tree≥2r`, but it **does** disprove *those constructions as proofs*.
- **(G6) `diam<2r−2` subcase.** `tree≥diam+1≤2r−2`; two-branch-from-`c` must supply `≥+2`; the leaf trick gives `+1`;
  need a **second** independent extension or a non-geodesic extra vertex; not supplied by the naive statement.
- **(G7) “Disjoint” vs “geodesic” order.** Disjointness of two geodesics from `c` plus chordlessness are **extra
  conditions to prove**, not consequences; and in `diam=2r−2`, `c` need not be a midpoint of a diametral path, etc.
  Choosing `c`, `a`, `b`, `u` **adversarially** is required.

### 4.3 Measured evidence on `1,178` hard-region graphs (script instrumentation)

Sufficient-condition checks (NOT necessary; failure ⇏ `tree<2r`, only ⇏ *that construction* proves it):

- ∃ center `c` with **two internally-disjoint geodesic `r`-branches** (share only `c`; endpoints may coincide):
  **1176 / 1178** (2 fail).
- …and **union is an induced tree** (then `2r`- or `2r+1`-vertex induced tree): **919 / 1178**. → naive union **fails ~22%**.
- **`diam=2r−2`** subcase: **1075**; among them, diametral **induced `2r−1`-path + an extra leaf ⇒ `2r`**: **502 / 1075**.
  → diametral-path-plus-leaf **fails ~53%** of this subcase (yet `tree≥2r` still holds by other structure).
- **Yet `tree≥2r` holds in 100%** (margin histogram min `0`, no negatives).

### 4.4 What a correct proof would still need

The empirical robustness (`margin ≥ 0`, tight `C_{2r-1}+leaf`-type examples at `margin=0`, no `n≤16` counterexample)
**strongly supports** the conjecture but is **not** a proof. A rigorous proof in this shape would require, at least:
(a) **choosing `c` and targets `a,b`** so a second internally-disjoint `r`- or `(r−1)`-length branch exists (use
hard-case `diam≤2r−2`, or pick a center maximising disjointness); (b) a **chordlessness/trimming lemma** proving the
selected subset has induced-edges `= vertices−1` and stays `≥2r`; (c) a **precise leaf-extension lemma** (find `T`,
`2r−1`, `w∈T`, `u∉T`, no new chord — noting `u` might itself be an endpoint), or a **second** `+1` for `diam<2r−2`;
(d) handling `c` vs `u` attachments (incl. leaf-on-center, as in `C₆+leaf`). **As literally stated, the sketch is
incomplete.** The automatic-diam split and rad=1,2 base cases are solid; the hard-region core needs the above.

### 4.5 Alternative angles worth trying (honest suggestions, not claims)

- Prove `tree ≥ 2r−1` in hard region **and** separately prove a leaf can always be added (some `2r−1` tree has a
  free leaf / free neighbour). 
- Use **maximum induced tree `T`**: `|T|≥2r−1`; show in hard case `|T|≥2r` directly, e.g. `T` not spanning ⇒ a vertex
  `x∉T` attachable without chord (needs care: adding `x` can create a cycle in general; **leaf** outside `T` is the
  safe case — a **maximum** tree can't grow, so look at non-maximum `2r−1` trees).
- Consider **`diam=2r−2`** separately (Lemma A leaves exactly `+1`): exploit that a diametral pair forces extra
  structure near the midpoint; our data shows this is the tight subcase (`1075/1178`) yet `margin≥0`.
- Look for a **slightly larger induced tree** than two geodesics: branching trees, `2r` via `r`-path + `r−1`-path +
  leaf, or trimming one chord.

---

## 5. Limitations / honesty

- **Not a proof.** No counterexample in `n=7..16` + exhaustive `n≤6`, plus targeted constructions, annealing, and
  random sampling; minimum margin `0`, tight family `C_{2r−1}+leaf` / `Q₃+leaf`. This is strong computational evidence
  **for** the conjecture, not a theorem. `ProofGen/Conjecture84.lean` still has it as an unproved `Conjecture84Statement`.
- `tree(G)` is **NP-hard**; we compute it **exactly** but only for `n ≤ 16`, cross-checked against brute force.
- Annealing/random sampling can miss structure; constructions are hand-picked families, not exhaustive. The
  `diam`-filter and `rad≥3` restriction are justified by Lemmas A–D, but the **`n=7..16` scope** is what the task asked;
  combined with exhaustive `n≤6`, all `n ≤ 16` are covered here, not `n > 16`.
- Proof-sketch instrumentation tests **sufficient** conditions; a failed check means *that construction* doesn't prove
  it, **not** that `tree < 2r`. The `rad=1,2` proofs (Lemmas C/D) are separate from the `rad≥3` search.
- No Lean/mathlib claims, no `sorry`/axiom/`native_decide`, no `lake build` run (no Lean files changed); all numeric
  claims above are from the executed deterministic script (two independent `tree` checkers agree; metrics self-tested).
