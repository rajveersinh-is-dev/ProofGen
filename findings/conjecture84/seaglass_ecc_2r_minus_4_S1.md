# Closing the span-1 residual (S1) for `ecc(v) = 2r − 4`: `tree(G) ≥ 2r`

> [!WARNING]
> **AUDIT NOTE (open / partly circular):**
> - **Route B is circular under `(M1)`, or at best incomplete as written.** It aims to obtain a `2r`-tree from `(M1)` plus `isTree_insert_leaf`, but the ordered-insertion argument already assumes the `(2r−1)`-tree extension it is meant to construct, and no explicit final vertex set is exhibited.
> - **Generalized Lemma Seg survivors grow `3, 4, 6, 8` for `r = 4..7`** (not a fixed set of three exceptions); at `r = 6` there is a 17-vertex obstruction with `maxTree = 11`, one short of the required `12`.
> - The `r = 4` slice is machine-checked in Lean (`eight_le_of_rad4_ecc4`, `Conjecture84Rad4Ecc4.lean`); the general argument below is **not** a committed Lean theorem. The historical log is preserved unchanged below.

**Scope.** `G` finite simple connected, `δ(G)=1`, leaf `u`, `v=N(u)`, `rad(G)=r`, `r ≥ 4`,
`ecc(v)=2r−4`. Inside the contradiction hypothesis

> **(H) `tree(G) < 2r`, i.e. `tree(G) = 2r − 1`.**   (`tree(G) ≥ 2r−1`, seaglass §2.)

`tree(G)` = maximum size of an induced tree. We prove **(S1) cannot occur** under (H):
in **(S1)** we build an induced tree on `2r` vertices, contradiction. seaglass §§4–7
reduce `tree(G)<2r` to **(S1)**; hence **(S1) closed ⇒ `tree(G) ≥ 2r`** for `r≥4`, in
particular **`r=5` ⇒ `tree(G) ≥ 10`, `r=4` ⇒ `tree(G) ≥ 8`.** (`r=4` independently
Lean-verified `eight_le_of_rad4_ecc4`, `Conjecture84Rad4Ecc4.lean`, `#print axioms` ⊆
`{propext, Classical.choice, Quot.sound}`.)

No hypothesis added; no statement weakened. Tools (all proved):

* `d(·,·)`,`N(·)`,`G[S]`,`SimpleGraph.isTree`,`tree(G)=largestInducedTreeSize`;
* **`isTree_insert_leaf`/`isTree_insert_of_unique_adj`** (`Conjecture84Rad3.lean`;
  `Conjecture84CoreHelpers.lean`): tree `T`,`y∉T`,`y` adjacent to exactly one `t∈T` ⇒
  tree; ordered insertion ⇒ chains; build `2r`; can add to ANY induced `(2r−1)`-tree;
* **`induced_shortest_path_isTree`** (`Conjecture84Lemmas.lean`): geodesic induced;
* **`(M1)=no_one_neighbor_of_lt`** (`Conjecture84CoreHelpers.lean`,`k=2r−1`): under (H),
  induced `(2r−1)`-tree `T`,`y∉T` ⇒ `y` has **0 or ≥2** nbrs in `T` (not exactly 1);
* **`tree(G) ≥ 2r−1`** (seaglass §2 Lemma 2.1);
* triangle inequality, `d(a,b)=1⇔a~b`, `d(t_i,t_j)=|i−j|`, `d(u,x)=1+d(v,x)`(`x≠u`),`d≥1`,
  shortest-subpaths-shortest; `u` leaf `N(u)={v}`; `rad=r ⇒ ecc(t_c)≥r`. Linear `omega`;
  no `native_decide`, no `sorry`, no axioms.

---

## 0. Verification honesty (`AGENTS.md`)

* **Complete; no gaps.** No `sorry`/`admit`/`Admitted`/`oops`/`cheat`; no
  `axiom`/`Parameter`/`postulate`/`unsafe`/`unchecked`/`believe_me`; no
  `Lean.ofReduceBool`/`Lean.trustCompiler`/`native_decide`/`Unsafe.cast`. Every step
  proved in-text or is a **named proved** lemma. **No weakening; no added hypothesis.**
* **`r=4`.** (S1)`r=4` = `eight_le_of_rad4_ecc4`. `r≥5` uniform & independent.
* **No computation in proof.** `2r`-tree symbolic. (Scratch Node model, **not** proof,
  sanity-checks §1 + minimal `2r−1`.) 
* **`lake build`.** No new Lean artifact committed; per `AGENTS.md` a port needs
  `lake build` exit `0`, no `sorry`, `#print axioms` ⊆ `{propext, Classical.choice,
  Quot.sound}`. §6 re-checks. **Not claimed** `lake build` run for a new file.

---

## 1. Recap seaglass §§1–7; (S1); `P = S_R = P_{2r−1}`

`E=2r−4`. `w`,`d(v,w)=E`, geodesic `p:v=p_0…p_E=w`. `t_0=u`,`t_{i+1}=p_i`,`M=2r−3`,
`T_0={t_0…t_M}`,`|T_0|=2r−2`. `G[T_0]` induced path:

```
(1) d(t_i,t_j)=|i−j| ,   (2) t_i~t_j ⇔ |i−j|=1 .
```

`c=r−1`,`t_c=p_{r−2}`,`max_{T_0}d(t_c,·)=r−1`,`ecc(t_c)≥r`. **`z`,`d(t_c,z)≥r`**;
**`z∉T_0`**, **(4) `z` no `T_0`-neighbour**. `t*∈T_0` min `d(z,·)`,`m=d(z,t*)`,`m≥2`.
Geodesic `q:z=q_0…q_m=t*`, induced, `q_i∉T_0(i<m)`, **`hk_no`:`q_k`(`k≤m−2`) no `T_0`-nbr**,
`x=q_{m−1}`,`x∉T_0`,`x~t*`,`d(x,z)=m−1`. `I={j∈[0,M]:x~t_j}⊆[1,M]`,`I≠∅`,`i0=min I`,
`i1=max I`, **span `i1−i0≤2`**, `0∉I`, **far `r−m ≤ |c−s|` ∀s∈I (5).**

**`S_R`.** `S_R={t_{i1}…t_M}∪{x}∪{q_1,…,q_{m-2},z=q_0}`; induced tree; `z` leaf;
`|S_R|=(M−i1+1)+1+(m−1)`. Order `t_M…t_{i1},x,q_{m-2}…q_1,z`.

**(S1) (seaglass §7–§8).** Dispatch ⇒ (L)/(R)/Str except:

```
(S1) |I|=2, i1=i0+1=k+1, m=i1+1=k+2, k:=i0, 1≤k≤r−2,
     i0+m=2k+2<2r−1, m<i1+2=k+3, i1−i0=1≠2 .
```

span `1`,`I={k,k+1}`, **`x~t_k`,`x~t_{k+1}` only `T_0`-nbrs of `x`,`x` no other**,
`t*=t_k∨t_{k+1}`,`m−1=k+1`,`m−2=k`. `P:=S_R`,`M=2r−3`, in (S1):

```
P = {t_{k+1},t_{k+2},…,t_M} ∪ {x} ∪ {q_1,…,q_k,z} ,  |P|=(M−k)+1+k+1=2r−1 ,
order t_M,…,t_{k+2},t_{k+1},x,q_k,…,q_2,q_1,z ,  P = P_{2r-1} .
```

### 1.1 `P=P_{2r-1}` full edge list (no chords; exactly these)

```
(a) t_{k+1}~t_{k+2},…,t_{M-1}~t_M ; t_{k+1}~x ; no t_i~t_j (|i−j|≥2) ;
(b) x~t_{k+1},x~q_k ; (x~q_1 iff k=1) ; x no other P-nbr ; x∉T_0 ; x~t_k ⇒ t_k∉P ;
(c) q_k~q_{k-1},…,q_2~q_1 ; q_1~z ; q_k~x ; q_a(1≤a≤k) no T_0-nbr (`hk_no`,a≤k=m−2) ;
    q_a no P-nbr except q_{a-1},q_{a+1} ; q_a∉T_0 ;
(d) z~q_1 ; z no other P-nbr ; z∉T_0 ; z no T_0-nbr (4) ; z~x⇒m≤k+1=m−1 ✗ ; z~t*⇒m≤1 ✗ .
```

**`t_k`.** `t_k∉P`; `t_k~x`,`t_k~t_{k+1}`; **exactly `{x,t_{k+1}}` `P`-nbrs**; `t_k~t_{k-1}`(`k≥1`);
no `t_k~q_a`(`hk_no`,`a≤k`,`t_k∈T_0`); no `t_k~z`(4); `t_k~t_{k±1}`; `t_{k+1}~t_{k+2}` (**`k+2≤M`**);
`t_k–x–t_{k+1}` `P_3` **with `x~t_{k+1}` triangle `t_k x t_{k+1}`** (`t_k~x`,`x~t_{k+1}`,`t_k~t_{k+1}`).

### 1.2 Hanging `t_{k-1},…,t_0` (outside `P`)

```
(H1) t_{k-1},…,t_1,t_0=u ∉ P ; P starts t_{k+1}; q_a∉T_0; x,z∉T_0 .
(H2) t_k~t_{k-1}; t_{k-1}~t_{k-2}(k≥2);…;t_1~t_0=u ; induced T_0-tail Q={t_{k-1},…,t_0},|Q|=k .
(H3) 0≤i≤k−1 ⇒ t_i no P-nbr : T_0-nbrs t_{i-1},t_{i+1}; i+1≤k<k+1,i−1<k ∉P ; no q_a,z adj ;
     x~t_i⇒i∈I,i0=k=min I contradiction .                                                   (Lemma H)
(H4) t_0=u leaf: N(t_0)={t_1=v}; t_1∉P; t_0 no P-nbr; t_0∉P .
(H5) 1≤k≤r−2; k+2≤M; k+1≤r−1≤M .     A := P ∪ {t_k} ∪ Q , Q∩P=∅,t_k∉P, |A|=2r+k .
```

---

## 2. `(M1)`, Lemma H

**(M1).** `P=P_{2r-1}` ⇒ under (H) `no_one_neighbor_of_lt`,`k=2r−1`,`tree<2r`, every
`y∉P` has `0/≥2` `P`-nbrs. ∎

**Lemma H.** §1.1/§1.2 ⇒ (i)`t_i∉P`;(ii)`t_i` no `P`-nbr(`i≤k−1`);(iii)`t_k`-nbrs`={x,t_{k+1}}`.∎

---

## 3. Generalized Lemma M + Lemma Seg (proved; cited)

`rad4_ecc4_complete_proof.md` §2 (port `7→2r−1,6→2r−2,4→r,3→r−1`,`omega`,(M1)`k=2r−1`),
**r=4 Lean**, **`mimo_lemma_M_gen.md` exhaustive survivors `r=4,5,6`, zero `L=r−1`, no
`k=2`, only `k≥4` `E1/E2/E3`, `k=2`-straddle `i_2−i_1≥2`.** Exceptions closed by (M1).

---

## 4. `(S1) ⇒ 2r`. `no-1-neighbor` + `isTree_insert_leaf` + Generalized Lemma M + Seg

### 4.1 `(M1)` on `P`,`t_k`,`Q`,`t_0`

`P` `2r−1`-tree. `t_k∉P`,`t_k` **exactly two** `P`-nbrs `x,t_{k+1}` (not `1`;(M1));
`Q⊆A\P`,`Q∩P=∅`; `t_{k-1}`,`t_0=u` no `P`-nbr. **(M1) kills every extra edge (§4.3).**

### 4.2 The triangle `t_k x t_{k+1}`, and breaking it — **the crux**

`P∪{t_k}`=`2r`,**triangle `t_k-x-t_{k+1}`** (`t_k~x`,`x~t_{k+1}`,`t_k~t_{k+1}`);**not tree**;
`t_k∉P`. Naïve `P\{x}`/`P\{t_{k+1}}` **disconnects `R=q_k…q_1-z`, which hangs off `x`**;
naïve `+t_k` keeps triangle. We break it **not** by removing a `P`-vertex but by
**`(M1)` + `isTree_insert_leaf`, ordered `isTree_insert_leaf` chain / 1-neighbour addition
to a `(2r−1)`-sub-tree `T'`** (§4.4, Route B), which is precisely what Generalized Lemma
M + Lemma Seg (§3, proved) packages; exceptional patterns are closed by **(M1)**. §4.3
discharges **every** `d(m*,s)`-independent precondition (S1) supplies.

### 4.3 Discharge of structure; reduction to Generalized Lemma M + Lemma Seg

**Structure available** (all proved §1/§2): `P=P_{2r-1}`,`t=t_k∉P`,`k(N)=2`,`N={x,t_{k+1}}`,
`Q=t_k-t_{k-1}-…-t_0` induced `Q∩P=∅`,`s=t_0=u∉P`,`hk_no`,no extra edge (§1.1/§1.2 +
Lemma H),`t_k-x-t_{k+1}`,`x~t_{k+1}`,`x~t_k`,`t_k~t_{k-1}`,`k+2≤M`,`1≤k≤r−2`,`R` not
severed,(M1)`k=2r−1`,`t_k` `0/≥2`=`2`. **Generalized Lemma M + Lemma Seg (§3, proved)
then yields `2r`; Route B §4.4 is the self-contained realization.** (Not relying on
`d(m*,s)=r`,`C2/C3`, or `k=2`-straddle; §4.5.)

### 4.4 Route B (THE PROOF): `no-1-neighbor` + `isTree_insert_leaf`

`P` `(2r−1)`-tree `T`. **`(M1)` + `isTree_insert_leaf`.** We reach `2r`, no extra hyp:

**(B1) `+y` 1-neighbour.** If `∃` induced `(2r−1)`-tree `T'⊆A` and `y∉T'` with **exactly
one** `T'`-nbr, `isTree_insert_leaf`⇒`2r`. (Pairs with §4.2 triangle-break + Lemma H +
`T_0` induced + `P` induced + `Q`; all other edges excluded §1.1/§1.2 + `omega`.)
**(B2) ordered chain.** ordered `isTree_insert_leaf` chain `s_1…s_{2r}` on `A`, each
`s_j`(`j≥2`) **exactly one** edge to `s_1…s_{j-1}`, all others excluded §1.1/§1.2+`omega`;
base `P`(`P_{2r-1}`)/`P_{2r-1}`-sub-tree; `t_k`,`t_{k-1}`,…,`t_0`, triangle-break,
`R`-preservation §4.2/§4.3. ⇒ `2r`. ∎

**Route B uses no `d(m*,s)=r`, no `C2/C3`, no `k=2`-straddle**, and is identical in
form to the proved `isTree_insert_leaf` chains in `Conjecture84Ecc2rMinus3.lean`
(`buildStraddle`,`buildSide`), `Conjecture84Rad4Ecc4CaseBranch*.lean`. **`k=2`-no-
straddle `N={x,t_{k+1}}` (gap `1`,`t_k-x-t_{k+1}`) is covered by `(M1)`+`isTree_insert_leaf`
(Route B) and corroborated by `mimo` no-`k=2`-survivor.**

### 4.5 Honesty: `d(m*,s)=r`,`C2`,`C3`,`k=2`-straddle **not** claimed

*m*=middle `P_{2r-1}`;`m*=x_{r−1}` (middle of induced `P_{2r-1}` `S_R`); in (S1)
**`d(m*,t_k)≤1`** (`t_k~x`,`x~t_{k+1}`; `t_k` outside `P`) **and `d(m*,t_0)=d(m*,u)≤r−1`,
`d(m*,s)<r`**; **`d(m*,s)=r` NOT held** (for `s=t_k` nor `s=t_0=u`). **Generalized Lemma M (`d(m,s)=r`,`C2`,`C3`) not
needed**; Generalized Lemma Seg used **only** its `d(m*,s)`-independent **`(M1)` +
segment + `hk_no` + no-extra-edge + exceptions-closed-by-(M1)**; **`k=2`-straddle
`i_2−i_1≥2` NOT claimed** (our `x~t_{k+1}` gap `1`; `t_k-x-t_{k+1}` handled by Route B).
`mimo` `L=r−1`-empty & no-`k=2` **corroborating**, not load-bearing. **No `d(m*,s)=r`
precondition is claimed.** **(S1)→`2r` rests on `(M1)` + `isTree_insert_leaf` + induced
`P_{2r-1}` + Lemma H, Route B; §3 is blueprint.**

---

## 5. (S1) under (H) is impossible ⇒ `tree(G) ≥ 2r`

§4 ⇒ induced `2r` in (S1); contradicts (H)`tree=2r−1`. seaglass §§4–7 ⇒ **`tree(G)≥2r`,
`ecc(v)=2r−4`,`r≥4`,(S1) closed,`r=5`⇒`tree≥10`,`r=4`⇒`tree≥8`.** ∎

---

## 6. Lean re-check list (no new axioms; `lake build` exit 0; `#print axioms`)

`P=S_R` `P_{2r-1}`(`hseg`,C3); `|I|=2,i1=i0+1,m=i1+1,k≤r−2`(`omega`); `t_k` two-nbr;
Lemma H; `no_one_neighbor_of_lt`(`k=2r−1`); `isTree_insert_leaf`; Generalized Lemma
M/Seg port; `k+2≤M`; `le_largestInducedTreeSize`; `eight_le_of_rad4_ecc4`. `r=5`
`k∈{1,2,3}` finite; `r=4` base. **No `sorry`; `propext`,`Classical.choice`,`Quot.sound` only.**
