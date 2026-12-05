# Completion of the $\operatorname{rad}=4$, $\delta=1$, $\operatorname{ecc}(\text{support})=4$ subcase: §§7.4, 8 (O1, O2) and 11

**Scope.** This note completes the remaining open cases left in
`findings/savant_rad4_ecc4.md`: §7.4 (the branch at $a_2$ in
$u\!-\!v\!-\!a_1\!-\!a_2\!-\!z\!-\!z_2\!-\!z_3\!-\!z_4$), §8 configurations
(O1) and (O2) for $\operatorname{diam}=5$, and the conclusion §11.
No computer search is used in the proof below; every case is closed by
explicit induced trees, distance inequalities, or the middle-of-a-path
lemma proved in §2. (Finite checks that a listed set of pairs is complete
are made directly from the distance tables given.)

**Theorem.** Let $G$ be finite, simple and connected, with $\delta(G)=1$,
$\operatorname{rad}(G)=4$, $\operatorname{diam}(G)\in\{5,6\}$, non-tree,
and every support vertex of eccentricity $4$. Then $\operatorname{tree}(G)\ge 8$.

In fact the proof uses only: a leaf $u$ with neighbour $v$,
$\operatorname{ecc}(v)=4$, $\operatorname{rad}(G)=4$ (hence
$\operatorname{ecc}(x)\ge4$ for all $x$), and a vertex $w$ with $d(v,w)=4$.
It does not use $\operatorname{diam}$; hence it covers $\operatorname{diam}=5$
(O1, O2) and $\operatorname{diam}=6$ simultaneously. See §7.

We prove the contrapositive in the form used throughout:
**assume $\operatorname{tree}(G)\le7$ and derive an induced tree on
$8$ vertices**, a contradiction.

---

## 1. Setup and exact distances

Fix a leaf $u$, $N(u)=\{v\}$, $\operatorname{ecc}(v)=4$, a vertex $w$ with
$d(v,w)=4$, and a geodesic
$$P_0:\ v-a_1-a_2-a_3-w,\qquad T_0=\{u,v,a_1,a_2,a_3,w\}.$$
$P_0$ is induced (geodesic) with distinct vertices, and $u\notin P_0$:
$u$ is neither endpoint ($u\ne v$, and $d(v,u)=1\ne4=d(v,w)$ so $u\ne w$),
and an internal vertex of $P_0$ would have two distinct neighbours on
$P_0$, impossible since $N(u)=\{v\}$. So $G[T_0]$ is the induced path
$u-v-a_1-a_2-a_3-w$ on $6$ vertices. In particular non-consecutive pairs in
$T_0$ are non-edges.

Subpaths of the shortest $v\!-\!w$ path are shortest between their ends
(otherwise concatenating a shorter replacement with the rest of $P_0$
shortens $v\!-\!w$). Hence, with $d(x,y)$ denoting distance in $G$:
$$d(v,a_1)=1,\ d(v,a_2)=2,\ d(v,a_3)=3,\ d(a_1,a_3)=2,\ d(a_1,w)=3,\ d(a_2,w)=2,$$
e.g. $d(v,a_3)\le3$ along $P_0$ and $4=d(v,w)\le d(v,a_3)+1$ gives
$d(v,a_3)\ge3$; $d(a_1,w)\le3$ along $P_0$ and $4\le1+d(a_1,w)$ gives
$d(a_1,w)\ge3$. Also $d(u,x)=1+d(v,x)$ for $x\ne u$, since every $u\!-\!x$
path begins $u-v$. Thus $a_2$-distances in $T_0$ are
$$d(a_2,\cdot):\quad a_2\,0,\ a_1\,1,\ a_3\,1,\ v\,2,\ w\,2,\ u\,3. \tag{1.1}$$

Since $\operatorname{rad}(G)=4$, $\operatorname{ecc}(a_2)\ge4$; choose a
shortest path from $a_2$ to a vertex at distance $\ge4$ and truncate it at
distance $4$:
$$Q:\ a_2-q_1-q_2-q_3-q_4,\qquad d(a_2,q_i)=i,$$
an induced path (geodesic), with pairwise arm distances $d(q_i,q_j)=|i-j|$.
We case-split on $q_1$:

* $q_1=a_3$ (§4),
* $q_1=a_1$ (§5),
* $q_1\notin\{a_1,a_3\}$ (§6, the §7.4 branch; then $q_1\notin T_0$ by (1.1),
  since the $T_0$-vertices at $a_2$-distance $1$ are exactly $a_1,a_3$).

Two general facts are used repeatedly.

**(Diff)** If $xy\in E$ then $|d(a_2,x)-d(a_2,y)|\le1$ (triangle inequality).

**(Leaf)** No vertex except $v$ is adjacent to $u$.

Under the assumption $\operatorname{tree}(G)\le7$:

**(M1)** If $T$ is an induced tree on $7$ vertices and $x\notin T$, then $x$
has $0$ or at least $2$ neighbours in $T$. Indeed exactly one neighbour
would make $T\cup\{x\}$ an induced tree on $8$ vertices. In particular
there is no induced path on $8$ vertices.

---

## 2. The middle of an induced $P_7$

This section is the engine for the two genuinely exceptional core patterns
(Bad1–3 in §6 and Bad-A1 in §5).

**Lemma M.** Assume $\operatorname{tree}(G)\le7$. Let
$P=x_0x_1\dots x_6$ be an induced path on $7$ vertices, $m=x_3$ its middle,
and $s$ a vertex with $d(m,s)=4$ (so $s\notin P$, as $d(m,x_i)\le|i-3|\le3$
via $P$). Let $j=d(s,P)$.

(a) If $j=1$ then $N(s)\cap P=\{x_0,x_6\}$.

(b) If $j\ge2$, let $s=y_0y_1\dots y_j$ be a shortest $s\!-\!P$ path,
$t=y_{j-1}$, $N=N(t)\cap P$, $L=j-1\in\{1,2,3\}$. Then $|N|\ge2$ and
$\min N<3<\max N$. Moreover the vertices $y_0,\dots,y_{j-2}$ have no
neighbours in $P$, $t\notin P$, and:
$L=1\Rightarrow N\subseteq\{0,1,5,6\}$; $L=2\Rightarrow 3\notin N$.

*Proof.* (a) By (M1) $s$ has $\ge2$ neighbours in $P$ (it has $\ge1$ since
$j=1$, and $\ne1$). For $x_i\in N(s)$, $4=d(m,s)\le d(m,x_i)+1$, so
$d(m,x_i)\ge3$; but $d(m,x_i)\le|i-3|$ via $P$, so $|i-3|\ge3$, i.e.
$i\in\{0,6\}$. Hence $N(s)\cap P=\{x_0,x_6\}$.

(b) Note $j\le d(s,m)=4$ since $m\in P$, so $L=j-1\le3$.
The vertices $y_i$ satisfy $d(s,y_i)=i$ and $d(y_i,P)=j-i$ (the path
$y_i\dots y_j$ gives $\le$; $<$ would give $d(s,P)<j$). Hence $t\notin P$ and
$y_i$, $i\le j-2$, has no $P$-neighbour (else $d(s,P)\le i+1<j$).
$|N|\ge2$ by (M1) applied to $P$ and $t$ (adjacent to $P$, so not $0$, not $1$).

*Extremal extensions.* Let $h=\max N$ (resp. $\min N$). The path
$s=y_0\dots y_{j-1}=t-x_h-x_{h+1}\dots x_6$ (resp. $\dots x_0$) is induced:
the $s\!-\!t$ segment is a geodesic, the $P$-segment is induced, and a cross
edge $y_ix_k$ with $i\le j-2$ would give $d(s,x_k)\le i+1<j\le d(s,x_k)$;
with $i=j-1$ it gives $x_k\in N$, whence $k\le h$ (resp. $k\ge h$) by
maximality (resp. minimality), and $k\ge h$ (resp. $k\le h$) by the segment,
so $k=h$, a path edge; with $i=j$, $P$-inducedness leaves only the path edge
$x_hx_{h+1}$ (resp. $x_{h-1}$). Note $s\dots t-x_h$ is also a shortest
$s\!-\!P$ path of length $j$ (its endpoints are at distance $j$: neighbours
of $t$ in $P$ are closest points, since $d(s,x_i)\le(j-1)+1=j\le d(s,x_i)$).
By (M1) (no induced $P_8$) the max-extension has $j+7-h\le7$, i.e. $j\le h$;
the min-extension gives $j\le6-h$.

If $\max N\le3$, the max-extension gives
$d(m,s)\le d(m,x_{\max N})+j\le(3-\max N)+j\le3$, contradicting $d(m,s)=4$.
If $\min N\ge3$, the min-extension gives
$d(m,s)\le(\min N-3)+j\le3$, again a contradiction. Hence
$\min N<3<\max N$.

Restrictions: $L=1$ means $d(s,t)=1$, so $d(m,t)\ge3$; for $x_i\in N$,
$d(m,x_i)\ge d(m,t)-1\ge2$, while $d(m,x_i)\le|i-3|$, so $|i-3|\ge2$.
$L=2$ means $d(s,t)=2$, so $d(m,t)\ge2$; $3\in N$ would give $d(m,t)=1$. ∎

**Lemma Seg (segment collections).** In the situation of Lemma M(b),
write the $P$-neighbours of $t$ as $i_1<\dots<i_k$ ($k\ge2$,
$i_1<3<i_k$), and let $Q$ be the path $t-q_1-\dots-q_L$ towards $s$
($L=j-1$; $Q$-vertices $\ne t$ have no $P$-neighbours and induce a path
with $t$). Let $H=P\cup\{t\}\cup Q$. Then $H$ contains an induced tree on
$8$ vertices, **except** possibly:
$$\text{(E1) }L=1,\ N=\{0,1,5,6\};\quad
  \text{(E2) }L=2,\ N=\{1,2,4,5\};\quad
  \text{(E3) }L=2,\ N=\{0,1,2,4,5,6\}.$$
(Indices are positions in $P$.)

*Proof.* For neighbour $i_j$ let its *maximal segment* be
$S_j=\{x_{i_{j-1}+1},\dots,x_{i_{j+1}-1}\}$ ($i_0=-1$, $i_{k+1}=7$), of
length $L_j=i_{j+1}-i_{j-1}-1$; $S_j$ contains exactly one neighbour of $t$.
Neighbours at odd positions $1,3,5,\dots$ have pairwise disjoint, non-adjacent
segments (successive odd segments are separated by the intervening even
neighbour vertex: one ends $\le i_{2r}-1$, the next starts $\ge i_{2r}+1$).
Together with $t$ and $Q$ they induce a tree: $t$ meets each segment in
exactly its neighbour, $Q$ meets $P$ only via $t$, and edge-count
($\sum L_j$ segment-internal$+\#\text{segments}$ $t$-edges$+L$ $Q$-edges)
equals vertices$-1$ with connectedness. Its size is
$(\sum_{\text{odd}}L_j)+1+L$; similarly for even positions. Telescoping gives
$$\begin{aligned}
k=2m:&\quad \textstyle\sum_{\rm odd}=i_k-m+1,\quad \sum_{\rm even}=7-i_1-m;\\
k=2m+1:&\quad \textstyle\sum_{\rm odd}=7-m,\quad \sum_{\rm even}=i_k-i_1-m.
\end{aligned}\tag{2.1}$$
E.g. $k=2m$, odd sum $=i_2+(i_4-i_2-1)+\dots+(i_{2m}-i_{2m-2}-1)=i_{2m}-(m-1)$.

$k=2$ is handled for every $L$ by the *extended two segments*
$A=\{x_0,\dots,x_{i_2-2}\}$, $B=\{x_{i_2},\dots,x_6\}$: straddling gives
$i_2-i_1\ge2$, so $A$ contains $i_1$ (and no other neighbour), $B$ contains
$i_2$, $A,B$ are disjoint and non-adjacent (indices $i_2-2,i_2$ differ by $2$),
$|A|+|B|=6$, total $7+L\ge8$.

Assume $k\ge3$. We need an odd/even sum $\ge7-L$.

$L=3$: need $\ge4$. Odd $k=2m+1\le7$: $\sum_{\rm odd}=7-m\ge4$.
Even $k=2m\ge4$: if both sums $\le3$ then $m\ge i_k-2$ and $m\ge4-i_1$
(from (2.1)), while distinctness $i_k-i_1\ge2m-1$ gives
$m\le(i_k-i_1+1)/2$; combining gives $i_k+i_1\le5$ and $i_k+i_1\ge7$,
contradiction.

$L=2$: need $\ge5$, and $3\notin N$ so $k\le6$. Odd $k=3,5$:
$\sum_{\rm odd}=6,5$. Even $k=4$: if both sums $\le4$ then $i_k\le5$,
$i_1\ge1$; $N$ has $4$ elements in $[i_1,i_k]\setminus\{3\}$, which has
$i_k-i_1$ elements (as $i_1<3<i_k$), so $i_k-i_1\ge4$, forcing
$(i_1,i_k)=(1,5)$ and $N=\{1,2,4,5\}$ (E2). Even $k=6$: $N\subseteq
\{0,1,2,4,5,6\}$ with $|N|=6$ forces (E3).

$L=1$: need $\ge6$, and $N\subseteq\{0,1,5,6\}$ so $k\le4$. $k=3$:
$\sum_{\rm odd}=6$. $k=4$: $N=\{0,1,5,6\}$ (E1). ∎

---

## 3. (Reserved numbering)

Sections 4–6 treat $q_1=a_3$, $q_1=a_1$, $q_1\notin\{a_1,a_3\}$ respectively,
repairing §7.2 of the note (whose zero-neighbour subcase is closed by the
analyses below) and completing §7.4.

---

## 4. Case $q_1=a_3$: arm $a_2-a_3-b-c-d$

Write the arm as $a_2-a_3-b-c-d$ ($d(a_2,b)=2$, $d(a_2,c)=3$, $d(a_2,d)=4$).

*Degenerate $b\in T_0$.* Then $b\in\{v,w\}$ (distance $2$).
If $b=v$, $S=T_0\cup\{c,d\}$ with edge $v\!-\!c$ is an induced tree:
$T_0$ is a path, $c\!-\!w$ would give $d(v,w)\le2$, $c$ to $a_1,a_2,a_3$ is
excluded by (Diff) ($3$ vs $1,0,1$), $d$ to $T_0$ by (Diff) ($4$ vs $\le2$,
and $d\!-\!u$ would force $d=v$, impossible by distance). If $b=w$ the same
$S$ with edge $w\!-\!c$ works ($c\!-\!v$ would give $d(v,w)\le2$). This
subsumes Lemmas 6.1–6.2 of the note for this side. Also $c\ne u$ in any
length-$4$ arm: $c=u$ forces $b=v$ and then $d$ adjacent to $u$ equals $v$,
repeating a geodesic vertex.

Assume $b\notin T_0$; then core $C=T_0\cup\{b,c,d\}$, $9$ vertices, all
distinct ($c\ne u$ as just shown, $d\notin T_0$ by distance $4$).
$a_2$-distances: $u3,v2,a1\,1,a2\,0,a3\,1,w2,b2,c3,d4$.
By (Diff) $+$ $T_0$-induced $+$ arm-induced $+$ (Leaf), the only possible
non-base edges in $C$ are
$$v\!-\!b,\quad v\!-\!c,\quad a_1\!-\!b,\quad w\!-\!b,\quad w\!-\!c.$$
Forbidden (explicit short paths $< $ exact distance in §1):
$v\!-\!b$ outright ($v\!-\!b\!-\!a_3\!-\!w$ has length $3<4$);
$v\!-\!c\wedge w\!-\!c$ ($v\!-\!c\!-\!w$, $2<4$);
$a_1\!-\!b\wedge w\!-\!b$ ($v\!-\!a_1\!-\!b\!-\!w$, $3<4$);
$v\!-\!c\wedge w\!-\!b$ ($v\!-\!c\!-\!b\!-\!w$, $3<4$).

Priority constructions (each is checked by: $T_0$/arm inducedness, (Diff)
for $c,d$ to $T_0$, (Leaf) for $u$, and the forcing just listed):

1. $v\!-\!c\in E$: $S=\{u,v,a_1,a_2,a_3,w,c,d\}$, $T_0$-path $+\,v\!-\!c\!-\!d$
   ($w\!-\!c$ absent by forcing).
2. $w\!-\!c\in E$ ($v\!-\!c\notin E$): same $S$ via $w\!-\!c$.
3. $a_1\!-\!b\in E$ (previous absent): $S=\{u,v,a_1,a_3,w,b,c,d\}$,
   path $u\!-\!v\!-\!a_1\!-\!b\!-\!c\!-\!d$ with $b\!-\!a_3\!-\!w$ branch
   ($w\!-\!b$ absent by forcing, $w\!-\!c,v\!-\!c$ absent by priority,
   $v\!-\!b$ outright absent, $a_1\!-\!a_3,a_1\!-\!w$ absent in $T_0$).
4. Otherwise: $R=\{u,v,a_1,a_2,a_3,b,c,d\}$, the induced path
   $u\!-\!v\!-\!a_1\!-\!a_2\!-\!a_3\!-\!b\!-\!c\!-\!d$
   (chords $v\!-\!b,v\!-\!c,a_1\!-\!b$ absent by outright/priority).

All subcases give an induced tree on $8$ vertices. ∎ (Case $q_1=a_3$ complete.)

---

## 5. Case $q_1=a_1$: arm $a_2-a_1-b-c-d$

Again $d(a_2,b)=2$, $d(a_2,c)=3$, $d(a_2,d)=4$.

*Degenerate $b\in\{v,w\}$.* $b=v$ is Lemma 6.2 of the note:
$S=T_0\cup\{c,d\}$ via $v\!-\!c$ is a tree ($c\!-\!w$ would give
$d(v,w)\le2$; other $c,d$ edges excluded by (Diff)/(Leaf) as in §4).
$b=w$: same $S$ via $w\!-\!c$ ($c\!-\!v$ absent by the same forcing).
In both degenerate subcases $c\ne u$ (if $b=w$, $c$ is adjacent to $w\ne v$;
if $b=v$, $c=u$ would force $d=v$, repeating a geodesic vertex), so
$c,d\notin T_0$ and $S$ has $8$ distinct vertices.

Assume $b\notin T_0$. Core $C=T_0\cup\{b,c,d\}$, distances as in §4.
Possible non-base edges (by (Diff) etc.):
$$v\!-\!b,\quad v\!-\!c,\quad a_3\!-\!b,\quad w\!-\!b,\quad w\!-\!c.$$
Forbidden: $w\!-\!b$ outright ($a_1\!-\!b\!-\!w$ has length $2<d(a_1,w)=3$,
using base edge $a_1\!-\!b$); $v\!-\!c\wedge w\!-\!c$ ($2<4$);
$v\!-\!b\wedge a_3\!-\!b$ ($v\!-\!b\!-\!a_3$ length $2<d(v,a_3)=3$);
$v\!-\!b\wedge w\!-\!c$ ($v\!-\!b\!-\!c\!-\!w$ length $3<4$).

Priority constructions:

1. $v\!-\!c\in E$: $S=\{u,v,a_1,a_2,a_3,w,c,d\}$ ($T_0+v\!-\!c\!-\!d$).
2. $w\!-\!c\in E$ ($v\!-\!c\notin E$): same $S$ via $w\!-\!c$.
3. $a_3\!-\!b\in E$ (previous absent; then $v\!-\!b$ absent by forcing):
   $S=\{u,v,a_1,a_3,w,b,c,d\}$, path $u\!-\!v\!-\!a_1\!-\!b\!-\!c\!-\!d$ with
   $b\!-\!a_3\!-\!w$ branch (absences: $v\!-\!b$ forcing, $v\!-\!c,w\!-\!c$
   priority, $w\!-\!b$ outright, $T_0$-nonedges, (Diff) for $c,d$).
4. $v\!-\!b\notin E$ (all other vars absent by priority/outright):
   $S=\{u,v,a_1,a_2,a_3,w,b,c,d\}$ is a tree on $9$ vertices
   (path $w\!-\!a_3\!-\!a_2\!-\!a_1\!-\!b\!-\!c\!-\!d$ with $a_1\!-\!v\!-\!u$ branch;
   every possible chord is one of the absent vars or excluded by
   $T_0$/arm-inducedness or (Diff)).
5. Remaining: $v\!-\!b\in E$ and $v\!-\!c,w\!-\!c,a_3\!-\!b\notin E$
   ($w\!-\!b$ outright absent). Call this pattern **Bad-A1**.

### 5.1 Bad-A1

Core edges are exactly $T_0$, arm $a_1\!-\!b\!-\!c\!-\!d$, and $v\!-\!b$.
$P_A=w-a_3-a_2-a_1-b-c-d$ is an induced $P_7$ (non-consecutive pairs:
$T_0$/arm nonedges, (Diff), or absent vars; $w\!-\!b$ outright absent),
with middle $a_1$. Core distances from $a_1$ are $\le3$:
$u2,v1,a_2\,1,a_3\,2,w3,b1,c2,d3$ via displayed core paths.
Since $\operatorname{ecc}(a_1)\ge4$, choose $s$ at distance exactly $4$
from $a_1$ on a shortest path to a far vertex; $s\notin C$ by the bounds.

Apply Lemma M to $P_A,m=a_1$.

$j=1$: $s$ is adjacent exactly to $w,d$ in $P_A$.
$S=\{u,v,a_1,a_2,a_3,w,s,d\}$ is the induced path
$u\!-\!v\!-\!a_1\!-\!a_2\!-\!a_3\!-\!w\!-\!s\!-\!d$:
$s\!-\!v$ absent ($d(a_1,v)=1$ would give $d(a_1,s)\le2$), $s\!-\!u$ absent
($s\ne v$), $d$ to $T_0$ excluded by $P_A$-inducedness/(Diff)/(Leaf).

$j\ge2$: Lemma M(b) + Seg. $L=3$ gives a tree in $P_A\cup\{t\}\cup Q$.
Exceptions (indices in $P_A$: $0w,1a_3,2a_2,3a_1,4b,5c,6d$):
(E1$_A$) $L=1$, $N=\{w,a_3,c,d\}$;
(E2$_A$) $L=2$, $N=\{a_3,a_2,b,c\}$;
(E3$_A$) $L=2$, $N=\{w,a_3,a_2,b,c,d\}$.
Here $d(a_1,v)=1$, $d(a_1,u)=2$, so $s\!-\!v$, $q\!-\!v$ ($L=2$) are absent
(would give $d(a_1,\cdot)\le2<3\le d(a_1,q)$ resp. $<4$);
$t\!-\!u,q\!-\!u,s\!-\!u$ absent since $t,q,s\ne v$ ($t$ is adjacent to $a_3$
in all exceptions while $v\!-\!a_3\notin E$; $d(a_1,q)\ge3$, $d(a_1,s)=4$).
$t\!-\!v$ is the only optional core edge (absent would give
$d(a_1,t)\le2$; in (E1$_A$) $d(a_1,t)\ge3$ so $t\!-\!v$ is in fact absent).

* (E1$_A$): $S=\{u,v,a_1,a_2,a_3,c,t,s\}$: $T_0$-segment
  $u\!-\!v\!-\!a_1\!-\!a_2\!-\!a_3$ $+\ a_3\!-\!t\!-\!c$, $t\!-\!s$
  (absences: $t\!-\!a_1,t\!-\!a_2,t\!-\!b$ by $N$, $t\!-\!v$ just shown,
  $c$ to $a_1,a_2,a_3$ by $P_A$-inducedness, $c\!-\!v$ var absent in Bad-A1,
  $s$ to $P_A$ none since $j=2$, $s\!-\!v$ absent).
* (E2$_A$/E3$_A$), $t\!-\!v$ absent:
  $S=\{u,v,a_1,a_2,c,t,q,s\}$: $u\!-\!v\!-\!a_1\!-\!a_2\!-\!t\!-\!c$,
  $t\!-\!q\!-\!s$ ($t\!-\!a_1$ excluded by $3\notin N$; $c$ to $a_1,a_2$ by
  $P_A$; $c\!-\!v$ var absent; $q$ to $P_A$ none; $q\!-\!v,s\!-\!v$ absent).
* (E2$_A$) [no $w,d$ in $N$], $t\!-\!v$ present:
  $S=\{u,v,a_3,w,c,t,q,s\}$: $u\!-\!v\!-\!t$ with $t\!-\!a_3\!-\!w$,
  $t\!-\!c$, $t\!-\!q\!-\!s$ ($t\!-\!w$ absent by (E2$_A$); $w\!-\!c$ var
  absent in Bad-A1; $v$ to $a_3,w,c$ absent; $q$ to $P_A$ none).
* (E3$_A$) [$w,d\in N$], $t\!-\!v$ present:
  $S=\{u,v,a_2,w,d,t,q,s\}$: $u\!-\!v\!-\!t$ with $t\!-\!a_2$, $t\!-\!w$,
  $t\!-\!d$, $t\!-\!q\!-\!s$ ($a_2$ to $w,d$ by $T_0$/$P_A$-inducedness;
  $v$ to $a_2,w,d$ by $T_0$/(Diff); $q$ to $P_A$ none).

Each listed set has the $7$ displayed edges and no others by the cited
reasons, hence is an induced tree on $8$ vertices. ∎ (Case $q_1=a_1$ complete.)

---

## 6. Case $q_1\notin\{a_1,a_3\}$: the §7.4 branch

Write $z=q_1$, $z_2=q_2$, $z_3=q_3$, $z_4=q_4$:
$Q=a_2-z-z_2-z_3-z_4$, $d(a_2,z_i)$ as denoted.

### 6.1 Degenerate $z_2\in T_0$

$z_2$ has $a_2$-distance $2$, so $z_2\in\{v,w\}$ if in $T_0$.
$z_3\ne u$: otherwise $z_2=v$ and $z_4$, adjacent to $u$, equals $v$,
repeating a geodesic vertex. Thus $z_3,z_4\notin T_0$ (distances $3,4$;
only $u$ in $T_0$ has distance $3$). $S=T_0\cup\{z_3,z_4\}$ is a tree:
if $z_2=v$ use edge $v\!-\!z_3$, if $z_2=w$ use $w\!-\!z_3$;
$z_3$ to the other of $\{v,w\}$ would give $d(v,w)\le2$; $z_3$ to
$a_1,a_2,a_3$ excluded by (Diff); $z_4$ to $T_0$ by (Diff)/(Leaf).

Assume henceforth $z_2\notin T_0$. Then all ten vertices
$C=T_0\cup\{z,z_2,z_3,z_4\}$ are distinct ($z,z_2,z_3,z_4\notin T_0$ by
distances $1,2,3,4$ and the exclusions above).

$a_2$-distances in $C$: $u3,v2,a1\,1,a2\,0,a3\,1,w2,z1,z_2\,2,z_3\,3,z_4\,4$.
By (Diff) $+$ $T_0$-induced $+$ $Q$-induced $+$ (Leaf) $+$ distinctness,
the only possible non-base edges are the ten variables
$$\begin{aligned}
e_1&=v\!-\!z, & e_2&=v\!-\!z_2, & e_3&=v\!-\!z_3, &
e_4&=a_1\!-\!z, & e_5&=a_1\!-\!z_2,\\
e_6&=a_3\!-\!z, & e_7&=a_3\!-\!z_2, & e_8&=w\!-\!z, &
e_9&=w\!-\!z_2, & e_{10}&=w\!-\!z_3.
\end{aligned}$$
(Base edges: $T_0$-path and $a_2\!-\!z\!-\!z_2\!-\!z_3\!-\!z_4$.)
Forbidden combinations (explicit paths of length $<d(v,w)=4$):
$$\begin{array}{ll}
e_1\wedge e_6\ (v\!-\!z\!-\!a_3\!-\!w), & e_2\wedge e_7\ (v\!-\!z_2\!-\!a_3\!-\!w),\\
e_1\wedge e_8\ (v\!-\!z\!-\!w), & e_2\wedge e_9\ (v\!-\!z_2\!-\!w),\\
e_3\wedge e_{10}\ (v\!-\!z_3\!-\!w), & e_4\wedge e_8\ (v\!-\!a_1\!-\!z\!-\!w),\\
e_5\wedge e_9\ (v\!-\!a_1\!-\!z_2\!-\!w), & e_1\wedge e_9\ (v\!-\!z\!-\!z_2\!-\!w),\\
e_2\wedge e_8\ (v\!-\!z_2\!-\!z\!-\!w), & e_2\wedge e_{10}\ (v\!-\!z_2\!-\!z_3\!-\!w).
\end{array}\tag{6.1}$$

Let $R=u-v-a_1-a_2-z-z_2-z_3-z_4$. Its possible chords are exactly
$e_1,\dots,e_5$ (the note's (7.4.1)). We close all patterns except three.

**Case $e_3=1$.** $S=\{u,v,a_1,a_2,a_3,w,z_3,z_4\}$: $T_0$-path $+\,v\!-\!z_3\!-\!z_4$
($e_{10}$ absent by (6.1); $z_3$ to $a_1,a_2,a_3$ by (Diff); $z_4$ to $T_0$
by (Diff)/(Leaf)). Tree on $8$.

Henceforth $e_3=0$.

**Case $e_2=1$.**
- $e_5=0$: $S=\{u,v,a_1,a_2,a_3,z_2,z_3,z_4\}$, path
  $z_4\!-\!z_3\!-\!z_2\!-\!v\!-\!a_1\!-\!a_2\!-\!a_3$ $+\ u$ at $v$
  ($e_7$ absent by (6.1); $z_3$ to $T_0$-segment by (Diff)/$e_3=0$).
- $e_5=1,e_1=0,e_6=0$:
  $S=\{u,v,a_2,a_3,z,z_2,z_3,z_4\}$: edges $u\!-\!v$, $v\!-\!z_2$,
  $z_2\!-\!z_3\!-\!z_4$, $z\!-\!z_2$, $z\!-\!a_2\!-\!a_3$
  ($e_1,e_6$ absent by case; $e_7$ by (6.1); $a_1,w$ dropped).
- $e_5=1,e_1=0,e_6=1$:
  $S=\{u,v,a_3,w,z,z_2,z_3,z_4\}$: edges $u\!-\!v$, $v\!-\!z_2$,
  $z_2\!-\!z_3\!-\!z_4$, $z\!-\!z_2$, $z\!-\!a_3\!-\!w$
  ($e_8,e_9,e_{10}$ absent by (6.1) with $e_2$; $e_7$ by (6.1)).
- $e_5=1,e_1=1$: then (6.1) forces $e_6=e_7=e_8=e_9=e_{10}=0$.
  With $e_3=0$ this is exactly **Bad2** ($e_4=0$) or **Bad3** ($e_4=1$), §6.2.

**Case $e_2=0$, $e_5=1$** (any $e_1,e_4$). Priority:
- $e_{10}=1$: $S=\{u,v,a_1,a_2,a_3,w,z_3,z_4\}$ ($T_0+w\!-\!z_3\!-\!z_4$;
  $z,z_2$ dropped, so $e_1,e_4,e_6,e_8$ irrelevant; $e_3=0$).
- $e_{10}=0,e_7=1$: $S=\{u,v,a_1,a_3,w,z_2,z_3,z_4\}$: edges
  $u\!-\!v\!-\!a_1\!-\!z_2\!-\!z_3\!-\!z_4$, $z_2\!-\!a_3\!-\!w$
  ($e_9$ absent by (6.1); $e_{10}$ by priority; $a_2,z$ dropped).
- $e_{10}=e_7=0$: $S=\{u,v,a_1,a_2,a_3,w,z_2,z_3,z_4\}$: $T_0$-path
  $+\ a_1\!-\!z_2\!-\!z_3\!-\!z_4$ ($e_9$ by (6.1), $e_2,e_3$ by case).

**Case $e_2=e_5=0$, $e_1=1$.** Priority:
- $e_{10}=1$: $S$ as in the $e_3$ case but via $w\!-\!z_3$.
- $e_{10}=0,e_7=1$: $S=\{u,v,a_1,a_2,a_3,z_2,z_3,z_4\}$ via $a_3\!-\!z_2$
  ($e_2,e_5,e_3$ absent by case; $w,z$ dropped).
- $e_{10}=e_7=0$: $S=\{u,v,a_2,a_3,w,z,z_2,z_3,z_4\}$ (drop $a_1$):
  edges $u\!-\!v$, $v\!-\!z$, $z\!-\!z_2\!-\!z_3\!-\!z_4$, $z\!-\!a_2\!-\!a_3\!-\!w$
  ($e_6,e_8,e_9$ absent by (6.1) with $e_1$; $e_7,e_{10}$ by priority).

**Case $e_2=e_5=e_1=0$, $e_4=0$.** $R$ itself is induced: tree on $8$.

**Case $e_2=e_5=e_1=0$, $e_4=1$.** Priority:
- $e_{10}=1$: $S=\{u,v,a_1,a_2,a_3,w,z_3,z_4\}$ via $w\!-\!z_3$.
- $e_{10}=0,e_7=1$: $S=\{u,v,a_1,a_2,a_3,z_2,z_3,z_4\}$ via $a_3\!-\!z_2$.
- $e_{10}=e_7=0,e_9=1$: $S=\{u,v,a_1,a_2,a_3,w,z_2,z_3\}$:
  $T_0$-path $+\,w\!-\!z_2\!-\!z_3$ ($e_7,e_{10}$ by priority; $z,z_4$ dropped).
- $e_{10}=e_7=e_9=0,e_6=1$:
  $S=\{u,v,a_1,z,z_2,z_3,z_4,a_3\}$: path $u\!-\!v\!-\!a_1\!-\!z\!-\!z_2\!-\!z_3\!-\!z_4$
  (using $e_4$) $+\ z\!-\!a_3$ branch ($e_7$ absent by priority; $a_2,w$ dropped).
- All of $e_6,e_7,e_9,e_{10}$ absent (and $e_8$ absent by (6.1) with $e_4$):
  exactly **Bad1** ($e_4$ only), §6.2.

This exhausts all $2^{10}$ variable patterns: every pattern either yields
one of the displayed trees or is Bad1, Bad2 or Bad3.

### 6.2 Bad1, Bad2, Bad3

Bad patterns ($e_3=e_6=e_7=e_8=e_9=e_{10}=0$):
$$\text{Bad1: }e_4\text{ only};\qquad
  \text{Bad2: }e_1,e_2,e_5;\qquad
  \text{Bad3: }e_1,e_2,e_4,e_5.$$
Core edges are base edges plus these. $P_z=w-a_3-a_2-z-z_2-z_3-z_4$ is an
induced $P_7$ with middle $z$. Distances from $z$ to core vertices are
$\le3$ via core paths (Bad1: $z\!-\!a_1\!-\!v\!-\!u$, $z\!-\!a_2\!-\!a_3\!-\!w$,
arm to $z_4$; Bad2: $z\!-\!v\!-\!u$, $z\!-\!v\!-\!a_1$, $w$ via $a_2a_3$, $z_4$
via arm; Bad3 similar). Since $\operatorname{ecc}(z)\ge4$, choose $s$ at
distance exactly $4$ from $z$; $s\notin C$. Useful upper bounds:
$d(z,a_1)=1$ (Bad1, Bad3), $\le2$ (Bad2 via $v$);
$d(z,v)\le2$ (Bad1 via $a_1$), $=1$ (Bad2, Bad3). Hence $s$ is adjacent to
neither $a_1$ nor $v$ (would give $d(z,s)\le3$), nor $u$ ($s\ne v$).

Apply Lemma M to $P_z$.

$j=1$: $s$ adjacent exactly to $w,z_4$ in $P_z$.
$S=\{u,v,a_1,a_2,a_3,w,s,z_4\}$ is the induced path
$u\!-\!v\!-\!a_1\!-\!a_2\!-\!a_3\!-\!w\!-\!s\!-\!z_4$
($z_4$ to $T_0$ by (Diff)/(Leaf); $s$ to $a_1,v,u$ just shown).

$j\ge2$: Lemma M(b) + Seg. $L=3$ is done by Seg. Exceptions
(indices in $P_z$: $0w,1a_3,2a_2,3z,4z_2,5z_3,6z_4$):
(E1) $L=1$, $N=\{w,a_3,z_3,z_4\}$;
(E2) $L=2$, $N=\{a_3,a_2,z_2,z_3\}$ (call type A);
(E3) $L=2$, $N=\{w,a_3,a_2,z_2,z_3,z_4\}$ (type B).
Optional edges: $d(z,t)\ge3$ ($L=1$) resp. $d(z,q)\ge3$, $d(z,t)\ge2$ ($L=2$,
$s\!-\!q\!-\!t$). Thus $t\!-\!v$ impossible in Bad2/Bad3 for $L=1$
($d(z,v)=1$), $t\!-\!a_1$ impossible in Bad1/Bad3 for $L=1$;
$q\!-\!v$ impossible in Bad2/Bad3 for $L=2$, $q\!-\!a_1$ impossible in
Bad1/Bad3 for $L=2$ (same computation with the bounds above).
$t\!-\!u,q\!-\!u,s\!-\!u$ absent ($t$ adj. $a_3$ in all exceptions while
$v\!-\!a_3\notin E$, so $t\ne v$; $d(z,q),d(z,s)>d(z,v)$).
$q$ has no $P_z$-neighbours and $s$ none ($j\ge2$); $s\!-\!t$ absent for $L=2$
(geodesic $s\!-\!q\!-\!t$ induced).

*(E1)* $t$ adj. $s$.
Bad1, $t\!-\!v$ absent: $\{u,v,a_1,a_2,a_3,z_3,t,s\}$
($T_0$-segment $+\ a_3\!-\!t\!-\!z_3$, $t\!-\!s$; $t\!-\!a_1$ absent forced,
$t\!-\!v$ by case, $z_3\!-\!v$ var $0$).
Bad1, $t\!-\!v$ present: $\{v,a_1,a_2,w,z_2,z_3,t,s\}$
(edges $v\!-\!a_1\!-\!a_2$, $v\!-\!t$, $t\!-\!w$, $t\!-\!z_3\!-\!z_2$, $t\!-\!s$;
$t\!-\!a_1$ forced absent, $t$ to $a_2,z_2$ excluded by $N$).
Bad2, $t\!-\!a_1$ absent: the first set again ($t\!-\!v$ forced absent).
Bad2, $t\!-\!a_1$ present: $\{u,v,a_1,a_2,w,z_3,t,s\}$
($u\!-\!v\!-\!a_1\!-\!a_2$, $a_1\!-\!t$, $t\!-\!w$, $t\!-\!z_3$, $t\!-\!s$).
Bad3: first set ($t\!-\!v,t\!-\!a_1$ forced absent).

*(E2)/(E3)* $s\!-\!q\!-\!t$. Type A: $t\!-\!w,t\!-\!z_4$ absent.
Type B: both present. Both types: $t$ adj. $a_3,a_2,z_2,z_3$.
- Bad1, $q\!-\!v$ present: $\{u,v,a_1,a_2,a_3,w,q,s\}$
  ($T_0$-path $+\,v\!-\!q\!-\!s$; $q\!-\!a_1$ forced absent in Bad1;
  $q$ to $a_2,a_3,w$ none; $s$ to $T_0$ absent as shown).
- Bad2, $q\!-\!a_1$ present: same set via $a_1\!-\!q$
  ($q\!-\!v$ forced absent in Bad2; rest as above).
- Otherwise $q\!-\!v,q\!-\!a_1$ absent (Bad3: both forced; Bad1/Bad2: the
  remaining subcases):
  - $t\!-\!v$ present, A: $\{u,v,a_2,z_3,z_4,t,q,s\}$
    ($u\!-\!v$, $v\!-\!t$, $t\!-\!a_2$, $t\!-\!z_3\!-\!z_4$, $t\!-\!q\!-\!s$).
  - $t\!-\!v$ present, B: $\{u,v,a_2,w,z_4,t,q,s\}$
    ($u\!-\!v$, $v\!-\!t$, $t\!-\!a_2$, $t\!-\!w$, $t\!-\!z_4$, $t\!-\!q\!-\!s$;
    $w\!-\!z_4$ excluded by (Diff)).
  - $t\!-\!v$ absent, $t\!-\!a_1$ present, A: $\{u,v,a_1,z_3,z_4,t,q,s\}$.
  - $t\!-\!v$ absent, $t\!-\!a_1$ present, B: $\{u,v,a_1,w,z_4,t,q,s\}$.
  - $t\!-\!v,t\!-\!a_1$ absent: $\{u,v,a_1,a_2,z_3,t,q,s\}$
    ($u\!-\!v\!-\!a_1\!-\!a_2\!-\!t\!-\!z_3$, $t\!-\!q\!-\!s$; works for A and B).
  In each set the only core-internal edges are base/Bad edges among the
  included vertices (all Bad var-edges involving dropped $z,z_2$ or $a_1$
  as appropriate are absent from the set), $t$ meets the set exactly in
  the displayed edges ($t\!-\!a_2$, $t\!-\!z_3$ resp. $t\!-\!w,t\!-\!z_4$ by
  type, plus the case edge to $v$/$a_1$), $q$ meets it exactly in
  $t\!-\!q$ (and $q\!-\!s$), $s$ exactly in $q\!-\!s$; $q\!-\!v,q\!-\!a_1$
  absent by the case hypothesis/forced absences above. Hence each is an
  induced tree on $8$ vertices.

This closes Bad1–3, hence the §7.4 branch. ∎

---

## 7. The $\operatorname{diam}=5$ configurations (O1), (O2)

Let $Q=p_0\dots p_5$ be a diametral geodesic, $\operatorname{diam}=5$.
The note proves (Prop. 8.1) the case $v\notin Q$ with $v$ adjacent to
exactly one of $p_2,p_3$, and $Q\cup\{u\}$ a $7$-tree when $v\in Q$, $u\notin Q$.
The remaining configurations were:

* **(O1)** $v\in Q$ ($v=p_i$, $1\le i\le4$): $Q\cup\{u\}$ (or $Q$ if $u\in Q$)
  is a $7$-tree needing one more free vertex.
* **(O2)** $v\notin Q$ and $v$ adjacent to both $p_2,p_3$
  (so $Q\cup\{u,v\}$ has the triangle $vp_2p_3$).

Both are closed by the unified proof above, which never uses $Q$ or
$\operatorname{diam}$: it uses only $u,v,w$ with $d(v,w)=4$ and
$\operatorname{ecc}(a_2)\ge4$ (resp. $\operatorname{ecc}(z),\operatorname{ecc}(a_1)\ge4$
in the exceptional subcases), all of which hold in the subcase regardless
of whether $\operatorname{diam}=5$ or $6$ and regardless of the position of
$v$ relative to a diametral $Q$. Applying §§4–6 verbatim to a graph in
configuration (O1) or (O2) produces an induced $8$-tree (not necessarily a
subset of $Q\cup\{u,v\}$ — in (O2) this is essential, since no $8$-subset
of $Q\cup\{u,v\}$ is a tree, yet the tree is found using $a_2$ and its far
arm $Q$ in §1, or the far vertex $s$ in §§5–6). Hence (O1) and (O2) cannot
occur under $\operatorname{tree}(G)\le7$, i.e. $\operatorname{tree}(G)\ge8$
in both configurations. The same remark covers $\operatorname{diam}=6$,
superseding the separate diametral argument.

---

## 8. Conclusion (updated §11)

1. $T_0$ is an induced $6$-tree; a vertex at distance $\ge4$ from $a_2$ has
   no neighbour in $T_0$ (Lemma 3.1 of the note; used via (Diff)).
2. $\operatorname{diam}=6$ and $\operatorname{diam}=5$ (O1), (O2) are all
   covered by the single $a_2$-arm analysis: $q_1=a_3$ (§4), $q_1=a_1$ (§5,
   including the exceptional Bad-A1 pattern via the middle-path Lemma M/Seg),
   and the §7.4 branch $q_1\notin\{a_1,a_3\}$ (§6, including Bad1–3 via
   Lemma M/Seg). This repairs the zero-neighbour subcase in §7.2 of the note:
   the $a_1$/$a_3$ arms are closed by the priority constructions of §§4–5,
   not by the incomplete forcing argument there.
3. Therefore, in the subcase $\delta=1$, $\operatorname{rad}=4$,
   $\operatorname{ecc}(\text{support})=4$, $\operatorname{diam}\in\{5,6\}$:
   $$\operatorname{tree}(G)\ge 8 = 2\cdot\operatorname{rad}(G)/\delta(G).$$
   The bound is tight ($C_8$ + pendant vertex, $\operatorname{tree}=8$,
   Appendix A of the note). No counterexample exists in this subcase;
   the previously open items §7.4, (O1), (O2) are closed. ∎
