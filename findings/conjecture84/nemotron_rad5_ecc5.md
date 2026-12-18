# WOWII Conjecture 84 — the rad = 5, ecc(v) = 5 case (diam in {6, 7, 8})

**Status.** This note gives a complete reduction of the subcase to one explicitly described
residual configuration `R`, proves that the `C_10`-core alone can never satisfy the
hypotheses (exact finite enumeration, verified with Node.js), proves a new structural
lemma narrowing `R`, and isolates the single missing lemma whose proof would complete
the subcase. No counterexample is known; the subcase is **not yet completely proved**.

```
G finite, simple, connected,   delta(G) = 1,   rad(G) = 5,
u is a leaf, N(u) = {v},       ecc(v) = 5,
diam(G) in {6, 7, 8}.
```
Goal: `tree(G) >= 10 = 2 * rad(G) / delta(G)`.

`tree(G)` = maximum number of vertices of an induced subtree of `G`.
Notation: `d` = graph distance, `ecc(x)` = eccentricity, a geodesic is a shortest path
(hence induced), `P = x_0 x_1 ... x_m` a longest induced path (`m` edges, `m+1` vertices).

## 0. Executive summary

| Step | Result | Method |
|------|--------|--------|
| Lemma A (rad = 5) | every longest induced path has >= 9 vertices (`m >= 8`) | proved (savant §3) |
| `m >= 9` | `tree(G) >= 10` immediately (`P` is an induced 10-tree) | trivial |
| `m = 8`, `u in P` or `v in P` | `tree(G) >= 10` | proved (savant §5.3–5.4) |
| `m = 8`, middle witness has a single P-neighbour | `tree(G) >= 10` | proved (savant §5.2) |
| `m = 8`, Case 2, two middle-witnesses | `tree(G) >= 10` | proved (savant §6.2) |
| `m = 8`, Case 2, `|N_P(v)| <= 4` | `tree(H_N) >= 10` | proved + **exactly verified** (§A) |
| **Residual `R`** | Case 2, `v notin P`, `|N_P(v)| >= 5`, unique witness `z`, `rad(G) = 5` | **OPEN** |

Everything except residual `R` is settled. In `R` the graph contains an induced
`C_10` core `z x_0 ... x_8 z` plus `v` adjacent to `|N| >= 5` path-vertices (including
`x_4`) and the leaf `u`; the core alone has `tree = 9` and `rad <= 4`, so radius 5 must
be supplied by vertices outside the core. The missing step is to show that whatever
outside structure forces `ecc(v) = 5` and `rad(G) = 5` necessarily creates an induced
10-tree. A new structural lemma (Theorem 3) narrows `R` considerably.

All finite computations below were run with Node.js (v26.14.0); scripts:
`findings/nemotron_rad5_ecc5_check.js`, `findings/nemotron_d4_check.js`,
`findings/nemotron_d4one_check.js`.

---

## 1. Setup and elementary facts

Throughout `G` is finite, simple, connected, `delta(G) = 1`, `rad(G) = 5`, `u` a leaf
with `N(u) = {v}`, `ecc(v) = 5`, `diam(G) in {6,7,8}`.

**(F1)** Triangle inequality.
**(F2)** (Longest-path bound, savant §1.) If `P = x_0 ... x_m` is a longest induced path,
`z notin P`, `j = d(z, P) >= 2` with closest point `x_i`, then `j <= i` and `j <= m - i`,
so `d(z, P) <= min(i, m - i)`. Proof: the geodesic from `z` to `x_i` concatenated with
the longer side of `P` would otherwise be a longer induced path.
**(F3)** `d(z, x_k) <= j + |k - i|`.
**(F4)** If `j = 1`, every P-neighbour of `z` is at distance 1 and `d(z, x_k) <= 1 + |k - i|`.
**(F5)** `ecc(x) >= 5` for every vertex `x` (since `rad(G) = 5`).
**(F6)** A geodesic is induced.
**(M1)** Assumption `tree(G) <= 9` (proof by contradiction) implies: no vertex outside an
induced 9-vertex tree has exactly one neighbour in it (else adding it gives a 10-tree);
in particular there is no induced `P_10`.

## 2. Reduction to the longest induced path

**Lemma A (savant §3, proved).** `rad(G) = 5` implies every longest induced path
`P = x_0 ... x_m` has `m >= 8`.
*Sketch.* If `m <= 7`, put `M = x_floor(m/2)`. Every vertex `z` satisfies `d(z, M) <= 4`
(vertices on `P` by direct distance; `z notin P` by (F2)–(F4); the `j = 1`, `|i - k| = 4`
boundary case uses that a unique P-neighbour would extend `P` to 9 vertices, contradicting
maximality of `m = 7`). So `ecc(M) <= 4`, contradicting (F5). Hence `m >= 8`. ∎

**Case `m >= 9`.** `P` is an induced path on `m + 1 >= 10` vertices, hence an induced
tree on >= 10 vertices. `tree(G) >= 10`. Done.

It remains: `m = 8`. `P = x_0 ... x_8` is a longest induced path on 9 vertices. By
Lemma A applied to `P` there is a vertex `z` with `d(z, x_4) = 5` (ecc(x_4) = 5), and
Lemma 5.1 (savant §5.1) shows every such `z` is outside `P`, has `d(z, P) = 1` with
closest point `x_0` or `x_8`, and every P-neighbour of `z` is `x_0` or `x_8`.

**Lemma 5.2 (savant).** If some `z` with `d(z, x_4) = 5` has exactly one P-neighbour,
then `P + z` is an induced 10-tree ⇒ `tree(G) >= 10`. Done.

So we are in **Case 2**: a witness `z` adjacent to both `x_0` and `x_8`. Then
`C := G[{z, x_0, ..., x_8}]` is an induced `C_10`. Savant §6.1–6.4 reduce further:
- `v in P` ⇒ done (§5.4 / §6.1). Hence in the residual `v notin P` (and `u notin P`).
- Lemma 5.5: `d(v, P) = 1` with closest point `x_4`, so `x_4 in N := N_P(v)`.
- If `|N| = 1` then `P + v + u` is an 11-tree (§5.6). Hence `|N| >= 2`.
- Lemma 6.3: `|N| = 2` ⇒ `C - {x_s} + v` is a 10-tree ⇒ done. Hence `|N| >= 3`.
- §6.4 (shifted longest paths `P_t = C - {x_t}`): forces, for each `t = 1..7`, a fresh
  witness `w_t` adjacent to both ends of `P_t` (§3 below strengthens this).

**Lemma 6.3 exact computation (savant §6.3, reproduced and verified in §A below).** For
every `N subseteq {0..8}` with `4 in N`, the core `H_N = C_10 + v(N) + u` was searched
exactly:
- 93 sets (exactly `|N| <= 4`): `tree(H_N) >= 10` — settled.
- 163 sets (exactly `|N| >= 5`): `tree(H_N) = 9` and `rad(H_N) <= 4` — these are the
  residual candidates.

Hence the **only** unsettled configuration is:

### Residual configuration `R`
`G` contains an induced `C_10 = z x_0 x_1 ... x_8 z` such that
1. `P = x_0 ... x_8` is a longest induced path (no induced `P_10`);
2. `z` is the unique vertex with `d(z, x_4) = 5`;
3. `v notin P`, `x_4 in N_P(v) = N`, `|N| >= 5` (by §A, `|N| <= 4` is settled);
4. `u` is a leaf, `N(u) = {v}`;
5. `ecc(v) = 5`, `rad(G) = 5`.

**Missing lemma.** No graph satisfies `R` (equivalently: `R` forces `tree(G) >= 10`).
This is the entire gap for the subcase. The rest of this note proves everything around
`R`, verifies the core exhaustion exactly, and narrows `R` with a new structural lemma.

---

## 3. New structural lemma for `R`

**Theorem (three-consecutive lemma).** Assume `R` and assume `tree(G) <= 9` (for
contradiction). For each `t in {1, ..., 7}`, let `P_t = C - {x_t}`. Then there is a
vertex `w_t` (a middle-witness of `P_t`) adjacent to the three consecutive path vertices
`x_{t-1}, x_t, x_{t+1}`.

*Proof.*
- `P_t` is an induced path on 9 vertices (a 10-cycle minus one vertex). Since `m = 8`
  (no induced `P_10`), `P_t` is a longest induced path. Let `mid_t` be its middle vertex
  (the 5th vertex). The bound argument of Lemma 5.1 is generic for any longest induced
  9-path, so `ecc(mid_t) <= 5`; by (F5) `ecc(mid_t) >= 5`, hence `ecc(mid_t) = 5`.
  Choose a witness `w_t` with `d(w_t, mid_t) = 5`; `w_t notin P_t`.
- Apply Lemma 5.1 to `P_t`: every `P_t`-neighbour of `w_t` lies in the two ends of
  `P_t`, namely `{x_{t-1}, x_{t+1}}`. If `w_t` had exactly one `P_t`-neighbour then
  `P_t + w_t` would be an induced 10-tree (Lemma 5.2 argument), contradicting
  `tree(G) <= 9`. So `w_t` is adjacent to **both** ends `x_{t-1}` and `x_{t+1}`.
- Consider `S_t = (C - {x_{t-1}}) + w_t`. `C - {x_{t-1}}` is an induced `P_9` (a
  10-cycle minus one vertex) on 9 vertices. The only possible neighbours of `w_t` inside
  `C - {x_{t-1}}` are:
  - `x_{t+1}` (present, an end of `P_t`; `w_t ~ x_{t+1}`),
  - possibly `x_t` (note `x_t notin P_t`, so Lemma 5.1 does not restrict `w_t ~ x_t`);
  - `z` is internal to `P_t`, not an end, so `w_t` is not adjacent to `z`;
  - no other `P_t`-vertex (its `P_t`-neighbours are exactly the two ends).
  Thus `w_t` has exactly one neighbour (`x_{t+1}`) in `C - {x_{t-1}}` unless `w_t ~ x_t`,
  in which case it has two. If `w_t` were not adjacent to `x_t`, then `S_t` would be an
  induced tree on `9 + 1 = 10` vertices (`P_9` plus a leaf `w_t` at `x_{t+1}`),
  contradicting `tree(G) <= 9`. Hence `w_t ~ x_t`. ∎

So under `tree(G) <= 9`, residual `R` must contain, for every `t = 1..7`, a vertex
`w_t` adjacent to `x_{t-1}, x_t, x_{t+1}`:

```
w_1 ~ x_0,x_1,x_2       w_4 ~ x_3,x_4,x_5       w_7 ~ x_6,x_7,x_8
w_2 ~ x_1,x_2,x_3       w_5 ~ x_4,x_5,x_6
w_3 ~ x_2,x_3,x_4       w_6 ~ x_5,x_6,x_7
```

This is a genuine narrowing: it forces a dense "ladder" of external vertices each
adjacent to a consecutive triple of the path, and each `w_t` additionally satisfies
`d(w_t, mid_t) = 5` (e.g. `d(w_4, z) = 5` since `mid_4 = z`). The missing lemma must
show this ladder, together with `ecc(v) = 5` and `rad(G) = 5`, creates an induced
10-tree (or contradicts uniqueness of `z` / `m = 8`).

## 4. Exact finite enumeration of the C10 core (verified with Node.js)

**Script:** `findings/nemotron_rad5_ecc5_check.js` (Part A).
For every `N subseteq {0..8}` with `4 in N` (256 sets), build
`H_N = C_10 + v(N) + u` (vertices `x_0..x_8`, `z`, `v`, `u`; `v` adjacent to `N`,
`u` leaf at `v`) and compute the exact maximum induced-tree size and the radius by
exhaustive subset enumeration (no sampling).

**Result (exact, complete):**

| | count | `tree(H_N)` | `rad(H_N)` |
|---|-------|-------------|------------|
| `|N| <= 4` | 93 | `>= 10` | — |
| `|N| >= 5` | 163 | `= 9` | `<= 4` |
| **total** | **256** | | |

All 163 sets with `tree(H_N) = 9` have `rad(H_N) <= 4`; none has `rad >= 5`. This
exactly reproduces savant §6.3 (the script prints `Match savant §6.3: true`).

**Corollary.** In residual `R`, `ecc` within the core is bounded:
```
max over residual N of ecc_core(v) = 4
```
(verified in the script, Part B). So every residual graph needs an **external** vertex
at distance exactly 5 from `v` to achieve `ecc(v) = 5`; the core alone supplies radius
at most 4. Hence `R` cannot be closed by the core `H_N` alone — outside vertices are
essential, which is precisely where the missing lemma must operate.

**Reproduction.** `node findings/nemotron_rad5_ecc5_check.js` (Part A) prints the full
table and the `Match: true` line.

## 5. Further finite checks (external-extension probes)

**Script:** `findings/nemotron_d4_check.js`.
For each of the 163 residual sets, compute `D4 = { core vertices at distance exactly 4
from v }`. For every nonempty `S subseteq D4`, add one external vertex `w` adjacent
exactly to `S` (among the core); then `d(v, w) = 5`, so `ecc(v) = 5` exactly. Compute
`tree(H_N + w)` and `rad(H_N + w)`.

**Result:**
- `D4` is empty for 158 of the 163 residual sets (`ecc_core(v) <= 3`); for those, a
  single external vertex cannot even achieve `ecc(v) = 5` — a length-5 geodesic from `v`
  must pass through external vertices.
- For the 5 sets with `|D4| = 1`
  (`N = {0,1,2,3,4}`, `{1,2,3,4,5}`, `{2,3,4,5,6}`, `{3,4,5,6,7}`, `{4,5,6,7,8}`),
  the single-vertex extension `w` adjacent to the `D4` vertex gives `ecc(v) = 5` only in
  the `N = {2,3,4,5,6}` case (where `D4 = {z}`), and there `tree(H_N + w) = 10`
  (`rad = 4`). For the others `ecc(v)` stays `< 5`.
- **No** choice of `(N, S)` yields `tree <= 9` together with `rad = 5`. (0 counterexamples.)

**Script:** `findings/nemotron_d4one_check.js` — prints the 5 `|D4| = 1` sets and the
`+w` metrics (see above).

**Independent project evidence.** The `r >= 5` core hunt
(`findings/tinsel_r5_hunt.md`) examined 10,295 core graphs (`n <= 30`,
`rad >= 5`, `rad+1 <= diam <= 2rad-3`, all leaf-neighbour eccentricities `<= 2rad-3`)
and found **0 counterexamples** to `tree(G) >= 2 rad(G)`, all refuted heuristically or
exactly. No counterexample with `tree(G) <= 9` is known in this subcase.

These computations are evidence, not a proof: the external structure in `R` is not
bounded by a fixed vertex count, so they do not close `R`.

## 6. Why the core cannot close `R` (numerics)

The `C_10` core `H_N` (12 vertices) for `|N| >= 5` has `tree(H_N) = 9` and `rad(H_N) <= 4`.
Radius 5 requires every vertex to have eccentricity >= 5. Within the core this already
fails (some vertex has ecc <= 4), and `ecc_core(v) <= 4 < 5 = ecc(v)`. So the hypotheses
`ecc(v) = 5` and `rad(G) = 5` are carried entirely by vertices and paths outside `H_N`.
Any proof of `tree(G) >= 10` in `R` must use that outside structure — in particular the
long geodesic witnessing `ecc(v) = 5` and the witnesses witnessing `rad = 5` — together
with the `m = 8` (no induced `P_10`) constraint. This is the same "spare-arm / blocked
phenomenon" identified in `findings/tinsel_rad5_general.md` §7–§8: the local graph `H`
has `tree(H) = 2r - 1 = 9` and cannot by itself yield a contradiction; the missing step
is a through-vertex / spare-arm lemma showing the outside vertices forced by `rad = 5`
create the 10-tree.

## 7. The missing lemma (what remains to prove)

To complete the subcase one must prove:

> **Missing lemma.** Residual configuration `R` is empty: every graph satisfying R.1–R.5
> has `tree(G) >= 10`.

Equivalent formulations (from `tinsel_rad5_general.md`):
- **Restricted (C′).** For every leaf pair `(u, v)`, `G - u` contains an induced tree on
  9 vertices containing `v`; then `+ u` gives the 10-tree immediately. (Unproved.)
- **Isometric Deficit Lemma.** For a (near-)diametral path, either the segment trees
  reach 10, or there is a spare arm attached at a window disjoint from the attachment,
  long enough to make up the deficit. (Unproved.)
- **Leaf-induction (E1)/(E2).** The through-`v` tree in `G - u` when `delta(G - u) >= 2`
  or `rad(G - u) = 4`. (Unproved.)

The three-consecutive lemma (Theorem 3) is the strongest structural statement currently
available for `R`; it shows `R` (if nonempty) contains a rigid external ladder. Closing
`R` requires showing this ladder, combined with `ecc(v) = 5` and `rad(G) = 5`, forces an
induced 10-tree — or contradicts the uniqueness of `z` / the `m = 8` bound.

## 8. Conclusion

- **Proved:** the `rad = 5`, `ecc(v) = 5`, `diam in {6,7,8}` subcase holds except for
  the explicit residual configuration `R` (induced `C_10`, `v notin P`, `|N_P(v)| >= 5`,
  radius 5 supplied from outside). All other branches (`m >= 9`, `u in P`, `v in P`,
  single-neighbour witness, two witnesses, `|N| <= 4`) yield `tree(G) >= 10`.
- **New:** exact verification that all 163 residual core patterns have `tree = 9` and
  `rad <= 4`, with `max ecc_core(v) = 4`; and the three-consecutive structural lemma
  forcing `w_t ~ x_{t-1}, x_t, x_{t+1}` for all `t = 1..7` under `tree <= 9`.
- **Not proved:** that `R` is empty. No counterexample is known (project hunts:
  0 counterexamples, `n <= 30`). Proving `R` empty (the missing lemma above) completes
  the subcase and gives `tree(G) >= 10` for the whole `rad = 5`, `ecc(v) = 5` case.

**Reproduction commands.**
```
node findings/nemotron_rad5_ecc5_check.js    # Part A: exact 256-set core enumeration
node findings/nemotron_d4_check.js            # D4 / single-extension probe
node findings/nemotron_d4one_check.js         # the 5 |D4| = 1 sets in detail
```

---
*This note makes no Lean claim. All theorems stated as "proved" here have been
checked either by hand (reduction lemmas, Theorem 3) or by exact exhaustive
computation (Part A, D4 probes). The missing lemma in §7 is explicitly unproved.*
