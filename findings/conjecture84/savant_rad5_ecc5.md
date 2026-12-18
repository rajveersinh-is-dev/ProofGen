# The `rad = 5`, `δ = 1`, `ecc(v) = 5` subcase of WOWII Conjecture 84

**Scope.** This note analyses one exact subcase of

> **Conjecture 84 (WOWII).** For every finite simple connected graph $G$ with $\delta(G)>0$,
> $$\operatorname{tree}(G)\ \ge\ \frac{2\cdot\operatorname{rad}(G)}{\delta(G)},$$
> where $\operatorname{tree}(G)$ is the maximum number of vertices of an induced subtree of $G$.

**Subcase analysed.**

```
G finite, simple, connected,   δ(G) = 1,   rad(G) = 5,
u is a leaf with unique neighbour v,   and   ecc(v) = 5,
diam(G) ∈ {6, 7, 8}.
```

Since $\operatorname{rad}(G)=5$, $v$ is a center. Goal: $\operatorname{tree}(G)\ge 10 = 2\cdot 5/1$.

**Notation.** $d(x,y)$ is graph distance, $\operatorname{ecc}(x)=\max_y d(x,y)$,
$\operatorname{rad}=\min_x\operatorname{ecc}(x)$, $\operatorname{diam}=\max_x\operatorname{ecc}(x)$.
A **geodesic** is a shortest path; it is automatically induced.
$P=x_0x_1\dots x_m$ denotes a **longest induced path** ($m$ edges, $m+1$ vertices).
An induced tree is a vertex set $S$ with $G[S]$ connected and acyclic.

---

## 0. Summary of results

| Item | Status |
|---|---|
| $T_0 = u\,v\,a_1a_2a_3a_4\,w$ is an induced path on 7 vertices ($w$ at distance 5 from $v$) | **PROVED** (§2) |
| **Lemma A.** $\operatorname{rad}(G)=5$ $\Rightarrow$ every longest induced path has $\ge 9$ vertices ($m\ge 8$) | **PROVED** (§3) |
| If $m\ge 9$ then $\operatorname{tree}(G)\ge 10$ | **PROVED** (§4) |
| $m=8$: a witness $z$ with $d(z,x_4)=5$ has all its $P$-neighbours in $\{x_0,x_8\}$ (Lemma 5.1) | **PROVED** (§5) |
| $m=8$ and some witness has exactly one $P$-neighbour $\Rightarrow \operatorname{tree}\ge 10$ | **PROVED** (§5.2) |
| $m=8$ and $u\in P$ $\Rightarrow \operatorname{tree}\ge 10$ | **PROVED** (§5.3) |
| $m=8$ and $v\in P$ $\Rightarrow \operatorname{tree}\ge 10$ | **PROVED** (§5.4) |
| $m=8$, $v\notin P$, $|N_P(v)|=1$ $\Rightarrow \operatorname{tree}\ge 10$ | **PROVED** (§5.5) |
| $m=8$, $v\notin P$, witness adjacent to both $x_0,x_8$: $|N_P(v)|\le2$ or two witnesses $\Rightarrow \operatorname{tree}\ge 10$ | **PROVED** (§6) |
| **Residual configuration R** (§6.5): the single configuration not excluded | **OPEN** |
| Counterexample with $\operatorname{tree}(G)\le 9$ | **NONE FOUND** (project hunts, $n\le30$) |

**Status.** The subcase is settled except for one explicitly described configuration
(§6.5). In that configuration the graph must contain an induced $C_{10}$ and the elementary
$C_{10}$-core alone provably cannot have radius 5 (§6.3); a proof must use the vertices
witnessing radius 5 outside that core. The subcase is therefore **not yet completely proved**,
and no counterexample is known.

---

## 1. Setup and elementary facts

Throughout $G$ is finite, simple, connected, $\delta(G)=1$, $\operatorname{rad}(G)=5$,
$u$ is a leaf, $N(u)=\{v\}$, $\operatorname{ecc}(v)=5$.

**(F1) Triangle inequality.** $d(x,z)\le d(x,y)+d(y,z)$.

**(F2) Longest-path bounds.** Let $P=x_0\dots x_m$ be a longest induced path, $z\notin P$,
$x_i$ a closest vertex of $P$ to $z$, and $j=d(z,P)$. Then for $j\ge 2$
$$j\le i \quad\text{and}\quad j\le m-i,\qquad\text{hence}\qquad d(z,P)\le\min(i,\,m-i).$$
*Proof.* No vertex $y_k$ ($k\le j-1$) of the geodesic $z=y_0y_1\dots y_{j-1}y_j=x_i$ is adjacent
to $x_l$ with $l\ne i$: otherwise $d(z,x_l)\le k+1\le j$, and since $x_i$ is closest this forces
$k=j-1$, $l=i$. Also $z$ has no neighbour on $P$ (else $j\le1$). Hence
$z\,y_1\dots y_{j-1}\,x_i\,x_{i+1}\dots x_m$ is an induced path of length $j+(m-i)$; since $P$
is longest, $j+(m-i)\le m$, i.e. $j\le i$. The same argument at the other end gives $j\le m-i$. ∎

**(F3) Distance to a fixed $P$-vertex.** With the notation of (F2),
$d(z,x_k)\le j+|k-i|$ for every $k$ (triangle inequality through $x_i$).

**(F4)** If $j=1$ then every $P$-neighbour $x_l$ of $z$ satisfies $d(z,x_l)=1$ and
$d(z,x_k)\le 1+|k-i|$ for every $k$.

**(F5) Radius.** $\operatorname{ecc}(x)\ge 5$ for every vertex $x$.

**(F6) A geodesic is induced.** If $v=a_0a_1\dots a_5$ is a shortest path from $v$ to a
vertex $w$ with $d(v,w)=5$, then $a_0\dots a_5$ is induced, the vertices are distinct, and
$d(v,a_t)=t$ for all $t$.

---

## 2. The base configuration

Fix $w$ with $d(v,w)=5$ (exists because $\operatorname{ecc}(v)=5$) and a geodesic
$$v-a_1-a_2-a_3-a_4-w.$$
Set $T_0=\{u,v,a_1,a_2,a_3,a_4,w\}$.

**Lemma 2.1.** $G[T_0]$ is the induced path $u-v-a_1-a_2-a_3-a_4-w$ on $7$ vertices.

*Proof.* The geodesic $v\,a_1\dots w$ is induced (F6). The leaf $u\notin\{v,a_1,\dots,w\}$:
$u\ne v$; $u\ne w$ since $d(v,u)=1\ne5=d(v,w)$; $u\ne a_t$ because $a_t$ has two neighbours on
the geodesic while $u$ has one neighbour $v$. And $u$ is adjacent only to $v$. ∎

Distances from $a_2$ in $T_0$:
$$d(a_2,\cdot):\quad a_2\,0,\quad a_1\,1,\ a_3\,1,\quad v\,2,\ a_4\,2,\quad u\,3,\ w\,3. \tag{2.1}$$

---

## 3. Lemma A: a longest induced path has at least 9 vertices

**Lemma A.** If $\operatorname{rad}(G)=5$, then every longest induced path $P=x_0\dots x_m$
satisfies $m\ge 8$.

*Proof.* Suppose $m\le7$. Put $k=\lfloor m/2\rfloor$ and $M=x_k$. We show
$\operatorname{ecc}(M)\le4$, contradicting (F5).

Let $z$ be any vertex.

- **$z\in P$.** $d(z,M)\le\max(k,m-k)=\lceil m/2\rceil\le4$.
- **$z\notin P$, $j=d(z,P)\ge2$.** By (F2), $j\le\min(i,m-i)$, so by (F3)
  $$d(z,M)\le \min(i,m-i)+|i-k|.$$
  If $i\le k$ then $\min(i,m-i)\le i$ and the expression is $\le k\le3$; if $i\ge k$ then
  $\min(i,m-i)\le m-i$ and it is $\le m-k\le4$. Hence $d(z,M)\le4$.
- **$z\notin P$, $j=1$.** By (F4), $d(z,M)\le1+|i-k|$. If $|i-k|\le3$ this is $\le4$.
  Otherwise $|i-k|=4$, which forces $m=7$, $k=3$, $i=7$: $z$ is adjacent to $x_7$.
  If $z$ has another neighbour $x_l$ on $P$ ($l\le6$), then
  $d(z,M)\le1+|l-3|\le4$. If $x_7$ is the only $P$-neighbour of $z$, then
  $z\,x_7\,x_6\dots x_0$ is an induced path on $9$ vertices, contradicting the maximality
  of $m=7$. Hence $d(z,M)\le4$.

Therefore $\operatorname{ecc}(M)\le4<5=\operatorname{rad}(G)$, contradiction. Hence $m\ge8$. ∎

---

## 4. The case $m\ge9$

$P$ is then an induced path on $m+1\ge10$ vertices, hence an induced tree on at least
$10$ vertices, so $\operatorname{tree}(G)\ge10$. $\square$

It remains to consider $m=8$: $P=x_0x_1\dots x_8$ is a longest induced path on $9$ vertices.

---

## 5. The case $m=8$

### 5.1 The middle witness

**Lemma 5.1.** $\operatorname{ecc}(x_4)=5$. Moreover, every vertex $z$ with
$d(z,x_4)=5$ satisfies:

1. $z\notin P$ and $j:=d(z,P)=1$; the closest index $i$ of $P$ to $z$ lies in $\{0,8\}$;
2. every $P$-neighbour of $z$ is $x_0$ or $x_8$.

*Proof.* For every vertex $z$:

- $z\in P$: $d(z,x_4)\le4$.
- $z\notin P$, $j\ge2$: by (F2)–(F3), $d(z,x_4)\le\min(i,8-i)+|i-4|\le4$ (the maximum of
  $\min(i,8-i)+|i-4|$ over $0\le i\le8$ is $4$, attained at $i=0,4,8$).
- $z\notin P$, $j=1$: by (F4), $d(z,x_4)\le1+|i-4|\le5$.

So $\operatorname{ecc}(x_4)\le5$; by (F5) it equals $5$. A vertex $z$ with $d(z,x_4)=5$
therefore falls in the last case with $|i-4|=4$, i.e. $i\in\{0,8\}$, and $z\notin P$.

For any $P$-neighbour $x_l$ of $z$: $5=d(z,x_4)\le d(z,x_l)+d(x_l,x_4)\le1+|l-4|$, hence
$|l-4|\ge4$, i.e. $l\in\{0,8\}$. ∎

### 5.2 A witness with a single $P$-neighbour

**Lemma 5.2.** If some vertex $z$ with $d(z,x_4)=5$ has exactly one $P$-neighbour, then
$\operatorname{tree}(G)\ge10$.

*Proof.* By Lemma 5.1 that neighbour is $x_0$ or $x_8$. Then $P\cup\{z\}$ is an induced path
on $10$ vertices (a $P_9$ with a pendant vertex at an end), hence an induced tree. ∎

### 5.3 The case $u\in P$

**Lemma 5.3.** If $u\in P$, then $\operatorname{tree}(G)\ge10$.

*Proof.* The leaf $u$ is an endpoint of the induced path $P$; say $u=x_0$ (the case $u=x_8$
is symmetric) and $v=x_1$. Let $z$ be a witness with $d(z,x_4)=5$ (Lemma 5.1). If $z$ were
adjacent to $x_0=u$, then $z=v$ (unique neighbour of $u$), so
$d(z,x_4)=d(v,x_4)\le3$, a contradiction. Hence by Lemma 5.1(2) the only $P$-neighbour of
$z$ is $x_8$, and Lemma 5.2 applies. ∎

### 5.4 The case $v\in P$

**Lemma 5.4.** If $v\in P$ and $u\notin P$, then $\operatorname{tree}(G)\ge10$.

*Proof.* $u$ has the unique neighbour $v\in P$, so $P\cup\{u\}$ is an induced tree on
$10$ vertices. ∎

(Note: $u\in P$ is Lemma 5.3, so $v\in P$ is always settled.)

### 5.5 The case $v\notin P$

Assume from now on $v\notin P$ (hence also $u\notin P$: if $u\in P$ we are in Lemma 5.3).

**Lemma 5.5.** $d(v,P)=1$ and the closest point of $P$ to $v$ is $x_4$.

*Proof.* Let $j=d(v,P)$ with closest point $x_i$. Then
$d(v,x_0)\le j+i\le5$ and $d(v,x_8)\le j+8-i\le5$; adding, $2j+8\le10$, so $j\le1$.
Since $v\notin P$, $j=1$; then $i\le4$ and $i\ge4$, so $i=4$. ∎

Let $N=N_P(v)\subseteq\{x_0,\dots,x_8\}$; $x_4\in N$.

**Lemma 5.6.** If $|N|=1$, then $\operatorname{tree}(G)\ge10$.

*Proof.* $N=\{x_4\}$: then $P\cup\{v,u\}$ is an induced tree on $11$ vertices. ∎

Hence assume $|N|\ge2$.

---

## 6. The case $m=8$, $v\notin P$, $|N_P(v)|\ge2$

### 6.1 The two-witness alternatives

Fix a witness $z$ with $d(z,x_4)=5$ (Lemma 5.1). We distinguish:

- **Case 1:** $z$ has exactly one $P$-neighbour. Then Lemma 5.2 gives a $10$-tree.
- **Case 2:** $z$ is adjacent to both $x_0$ and $x_8$ (Lemma 5.1(2)).

From now on we are in Case 2, so
$$C:=G[\{z,x_0,x_1,\dots,x_8\}]\ \cong\ C_{10},$$
an induced $10$-cycle: the $P$-segment is induced and $z$ is adjacent exactly to $x_0$ and
$x_8$.

**Lemma 6.1.** In Case 2, if $v\in P$, then $\operatorname{tree}(G)\ge10$.

*Proof.* First $u\notin P$: if $u\in P$, then $u$ is an endpoint, and $z$ (adjacent to both
$x_0$ and $x_8$) would be adjacent to $u$, forcing $z=v$ and $d(z,x_4)=d(v,x_4)=3$, a
contradiction. Now $C-x_t$ is an induced path on $9$ vertices containing $v$ for
$t\notin\{4,\text{index}(v)\}$; adding the pendant $u$ gives a $10$-tree. ∎

**Lemma 6.2.** In Case 2, if there are two distinct witnesses $z,z'$, then
$\operatorname{tree}(G)\ge10$.

*Proof.* $C=z x_0x_1\dots x_8z$ is an induced $C_{10}$ and $z'$ is adjacent to $x_0$ and
$x_8$. The set $C-\{x_0\}$ induces a $P_9$ ending at $z$ and containing $x_8$; the only
$P_9$-neighbour of $z'$ there is $x_8$ (Lemma 5.1 applied to $z'$ says its $P$-neighbours are
$x_0,x_8$, and $x_0$ was removed). Hence $C-x_0+z'$ is an induced tree on $10$ vertices. ∎

Hence, in Case 2 we may assume from now on: **$z$ is the unique vertex at distance 5 from
$x_4$**, $v\notin P$, and $|N|\ge2$ with $x_4\in N$.

### 6.2 The $C_{10}$ core

Let $H=G[\{z,x_0,\dots,x_8,v,u\}]$ (12 vertices). All edges of $H$ are: the $C_{10}$ edges,
the edges $v x$ ($x\in N$), and $uv$. The remaining information is the set $N\subseteq
\{x_0,\dots,x_8\}$ with $x_4\in N$.

**Lemma 6.3.** If $|N|=2$, then $\operatorname{tree}(G)\ge10$.

*Proof.* Write $N=\{x_s,x_t\}$, $s<t$. The cycle $C$ has $10$ vertices; $C-\{x_s\}$ is an
induced path on $9$ vertices containing $x_t$. Adding $v$ (adjacent to $x_t$ only, among
$C-x_s$) gives an induced tree on $10$ vertices. ∎

So in the residual, $|N|\ge3$.

### 6.3 Exact behaviour of the $C_{10}$ core (finite check)

For every $N\subseteq\{0,\dots,8\}$ with $4\in N$, the exact largest induced tree of
$H_N = C_{10}+\{v,u\}$ (with $v$ adjacent to $N$) was computed by exhaustive search
(script `case2b.js`, §7). Of the $256$ sets $N$:

- $93$ give $\operatorname{tree}(H_N)\ge10$ (these are settled); they are exactly the sets
  with $|N|\le4$;
- $163$ give $\operatorname{tree}(H_N)=9$; they are exactly the sets with $|N|\ge5$, and for
  **all** of them $\operatorname{rad}(H_N)\le4$.

For example $N=\{0,1,2,3,4\}$ gives $\operatorname{tree}(H_N)=9$ and radius $\le4$.

Consequently, in the residual configuration the graph $G$ cannot equal $H$: since
$\operatorname{rad}(G)=5>\operatorname{rad}(H_N)$, additional vertices outside the
$C_{10}$-core are needed to make the radius $5$; the proof must use them.

A further check (script `case2c.js`): for each of the $163$ sets and $300$ random
neighbourhoods of one extra vertex $y$, no $H_N+y$ had radius $5$
($48\,900$ configurations checked, $0$ hits). A random search over graphs containing the
$C_{10}$-core with $1$–$3$ extra vertices (script `case2d.js`) found no graph with
$\operatorname{rad}=5$, $\operatorname{ecc}(v)=5$ and longest induced path $9$ vertices
among $60\,000$ trials.

### 6.4 Further reduction: shifted longest paths

In Case 2 we have $d(x_0,x_4)=d(x_8,x_4)=4$: indeed $5=d(z,x_4)\le d(z,x_0)+d(x_0,x_4)=1+d(x_0,x_4)$
and $d(x_0,x_4)\le4$ along $P$ (similarly for $x_8$).

For $t\notin\{0,8\}$ let $P_t=C-\{x_t\}$, an induced path on $9$ vertices with ends
$x_{t-1}$ and $x_{t+1}$ (indices modulo $10$). By Lemma A, $P_t$ is a longest induced path.
Apply Lemma 5.1 to $P_t$ and its middle vertex: for every witness $z_t$
($d(z_t,\text{middle})=5$), all $P_t$-neighbours of $z_t$ lie in $\{x_{t-1},x_{t+1}\}$.
If some witness has exactly one $P_t$-neighbour, $P_t+z_t$ is a $10$-tree. So in R:

- for every $t\notin\{0,8\}$ there is $z_t\notin H=C\cup\{v,u\}$ adjacent to **both**
  $x_{t-1}$ and $x_{t+1}$.

(Indeed $z_t\notin C$: the vertex $z$ is adjacent to both $x_0$ and $x_8$, and at most one of
those is an end of $P_t$; $v$ has $|N|\ge3$ $P$-neighbours, more than the two allowed;
$u$ has no $P_t$-neighbour.)

Then $z_1$ is adjacent to $x_0,x_2$ and $z_3$ to $x_2,x_4$. We have $z_1\ne z_3$ and
$z_1z_3\notin E$: a common vertex or an edge would give $d(x_0,x_4)\le2$ or $\le3$,
contradicting $d(x_0,x_4)=4$. Hence $C-\{x_2\}+z_1+z_3$ is a tree on $11$ vertices unless
$z_1x_1\in E$ or $z_3x_3\in E$ (the only possible extra chords, since $z_1$'s
$P_1$-neighbours lie in $\{x_0,x_2\}$ and $z_3$'s $P_3$-neighbours in $\{x_2,x_4\}$).
Therefore in R at least one of $z_1x_1$, $z_3x_3$ is an edge.

### 6.5 Residual configuration R and the missing lemma

**Residual configuration R.** $G$ contains an induced $C_{10}=z x_0x_1\dots x_8z$ such that

1. $P=x_0\dots x_8$ is a longest induced path (so no induced path has 10 vertices);
2. $z$ is the unique vertex with $d(z,x_4)=5$;
3. $v\notin P$, $x_4\in N_P(v)$, $|N_P(v)|\ge3$ (by §6.2); in fact $|N_P(v)|\ge5$, since the
   exact computation of the core in §6.3 rules out $|N_P(v)|\le4$;
4. $u$ is a leaf with $N(u)=\{v\}$;
5. $\operatorname{ecc}(v)=5$, $\operatorname{rad}(G)=5$.

**Missing lemma.** No graph satisfies R.

**Why it is not closed here.** The elementary core $H$ containing the $C_{10}$, $v$ and $u$
always has radius $\le4$ in the relevant $N$-cases, so the hypothesis
$\operatorname{rad}(G)=5$ is carried entirely by vertices and paths outside the core; the
interaction of those vertices with the $C_{10}$ (chords between an outside geodesic and the
cycle, exactly the phenomenon handled for $m\ge8$ in §5) has not been fully analysed.

---

## 7. Computational tools and evidence

All computations were performed with self-contained Node.js scripts in the session scratch
directory (`C:\Users\davea\AppData\Local\Temp\opencode`):

| script | purpose | outcome |
|---|---|---|
| `twoarm.js` | two geodesic arms of lengths $5$ and $q$ from a common vertex, all distance-consistent cross edges | shows arms alone do not force a large tree ($\min\operatorname{tree}=7$ at $q=3,4$) — motivates the case analysis |
| `centerpath.js` | random graphs with $\operatorname{rad}=5$, $\operatorname{diam}\le7$: is every center on an induced $P_9$ / induced $9$-tree? | induced $P_9$: **fails** ($5$ of $21\,216$ centers), induced $9$-tree: $0$ failures |
| `mdist.js` | longest induced path length for $\operatorname{rad}=5$, $\operatorname{diam}\le7$ | minimum $m=8$ over $3\,000$ graphs (consistent with Lemma A) |
| `case2.js`, `case2b.js` | $C_{10}$ core $+v(N)+u$, all $256$ sets $N\ni4$ | $93$ with $\ge10$-tree; $163$ with tree $9$, all of radius $\le4$ |
| `case2c.js` | one extra vertex added to the tree-$9$ cores | no configuration with radius $5$ |
| `case2d.js` | random graphs containing the $C_{10}$-core, extras, filtered to $\operatorname{rad}=5$, $\operatorname{ecc}(v)=5$, $m=8$ | $0$ graphs passed the filter |

Independent project evidence: the $r\ge5$ hunt (`findings/tinsel_r5_hunt.md`, $10\,295$ core
graphs, $n\le30$) and the quoted-core hunt found **no counterexample** to
$\operatorname{tree}(G)\ge2\operatorname{rad}(G)$.

These computations are evidence, not proof.

---

## 8. Discussion

1. **Why the subcase is close.** Lemma A is the key gain: for $\operatorname{rad}=5$ a
   longest induced path already has $\ge9$ vertices. The only situation not producing a
   $10$-tree from it is $m=8$ with a witness $z$ adjacent to both ends of $P$ (Case 2).
   In that situation $P$ together with $z$ is an induced $C_{10}$; cycles are
   exactly where induced trees can be much smaller than the graph.
2. **Relation to Lemma L.** Lemma L (`rad = r` and a center on an induced $P_{2r-1}$) is
   false in general (`findings/tinsel_lemma_L.md`). The $m=8$ analysis above shows that
   for $\operatorname{rad}=5$ the failure can only occur in the $C_{10}$ configuration of
   Case 2, matching the observed failure pattern (all recorded failures have
   $\operatorname{diam}=2r-1$; here $\operatorname{diam}\le8$ is an additional hypothesis
   that is not used in the proven part).
3. **Tightness.** $C_{10}$ plus a pendant vertex has $\operatorname{rad}=5$,
   $\delta=1$, $\operatorname{ecc}(v)=5$ for the support $v$, and
   $\operatorname{tree}=10$: the bound $\operatorname{tree}\ge10$ cannot be improved.

---

## 9. Honest conclusion

- **Proved:** $\operatorname{rad}(G)=5$ forces a longest induced path on at least
  $9$ vertices (Lemma A); consequently the subcase holds whenever that longest path has
  $\ge10$ vertices, whenever the leaf $u$ lies on it, whenever the support $v$ lies on it,
  and whenever a middle witness has a single $P$-neighbour.
- **Reduced:** everything else reduces to configuration R (§6.5): an induced $C_{10}$
  with a unique middle witness, $v\notin P$ with $|N_P(v)|\ge5$, and radius $5$
  supplied from outside the $C_{10}$-core.
- **Not proved:** that R is empty. No counterexample exists in the searched range
  ($n\le30$ over the whole $r\ge5$ core; dedicated searches of the $C_{10}$-core here),
  and the elementary core provably has radius $\le4$, so R (if nonempty) must use
  outside vertices in an essential way.
