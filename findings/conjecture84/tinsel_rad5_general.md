# WOWII Conjecture 84 for \(\operatorname{rad}=r\ge 5\) in the open core: does the middle-of-\(P_{2r-1}\) + arm construction generalize?

**Question.** Let \(G\) be finite, simple, connected, non-tree, \(\delta(G)=1\),
\(\operatorname{rad}(G)=r\ge5\),
\[
r+1\le \operatorname{diam}(G)\le 2r-2,\qquad
\operatorname{ecc}(v)\le 2r-3\ \text{for every support }v .
\]
Does \(\operatorname{tree}(G)\ge 2r\) follow by generalizing the proof in
`findings/rad4_ecc4_complete_proof.md` (the \(r=4\), \(\operatorname{ecc}(\text{support})=4\)
case), in particular its Lemma M/Seg ("middle of an induced \(P_7\)") step, or by a new
inductive invariant? Where is the obstruction?

**Verdict (honest). No complete proof for all \(r\ge5\) is obtained here, and the
middle-of-\(P_{2r-1}\) + arm construction by itself does not close the remaining core.**
What does generalize completely is the *local* middle-of-a-path analysis
(§2–§3): under the assumption \(\operatorname{tree}(G)\le2r-1\) it reduces every case to an
explicit, classified list of *genuine* exceptional attachment patterns
(§3, families (GF)/(GS)) in which the path-plus-arm graph \(H\) really has
\(\operatorname{tree}(H)=2r-1\). Those patterns are not excluded by \(H\) alone; in the
\(r=4\) proof they were closed only because the ambient core \(T_0\cup\text{arm}\)
supplied three spare vertices with very special distances (§5). For \(r\ge5\) that spare
structure is not available in the worst case, for precise numerical reasons (§5, §7).

Two genuine improvements over the stated core are proved in §4:

* \(\operatorname{diam}=2r-2\) is closed for every \(r\ge3\) (hence only
  \(\operatorname{diam}\le2r-3\), as in `findings/tinsel_r5_hunt.md`, remains), by applying
  the generalized middle lemma to a *diametral geodesic* and using that its vertices'
  neighbours lie in an index window of diameter \(\le2\);
* consequently a support with \(\operatorname{ecc}(v)=2r-3\) also reduces to that case.

The remaining obstruction is isolated in §6–§8 as three equivalent-looking missing
lemmas: a restricted form of Lemma L / statement (C) from `findings/tinsel_lemma_L.md`
(universal Lemma L is false, with all computational failures at
\(\operatorname{diam}=2r-1\)); an "isometric deficit" spare-arm lemma for a diametral
path of length \(D\le2r-3\); and the essential cases of leaf-deletion induction.
No counterexample in the remaining core is known (prior hunts, §9); the genuine
patterns of §3 are local obstructions, not counterexamples, because
\(\operatorname{rad}(H)<r\) for them — extending them to \(\operatorname{rad}=r\) forces
spare vertices that the hunts suggest always create a \(2r\)-tree. Proving that
forcing is exactly the missing step.

No Lean claim is made anywhere in this note.

---

## 1. Setup, standing assumption, and the \(2r-1\) lower bound

Write \(r=\operatorname{rad}(G)\), \(D=\operatorname{diam}(G)\),
\(\operatorname{tree}(G)\) for the largest order of an induced tree.
We prove \(\operatorname{tree}(G)\ge2r\) by contradiction:

\[
\text{(A)}\qquad \operatorname{tree}(G)\le 2r-1 .
\]

Two consequences are used throughout.

**(M1\(_r\))** If \(T\) is an induced tree on \(2r-1\) vertices and \(x\notin T\), then
\(x\) has \(0\) or at least \(2\) neighbours in \(T\). (Exactly one neighbour would give
an induced \((2r)\)-tree.) In particular there is no induced \(P_{2r}\).

**(P\(_{2r-1}\))** Under (A), \(G\) has an induced path on exactly \(2r-1\) vertices.
Indeed the standard longest-induced-path argument
(`findings/savant_rad4_ecc4.md` §4, Theorem 4.1) gives
\(\operatorname{tree}(G)\ge2r-1\) for every connected \(G\): if
\(P=x_0\dots x_m\) is a longest induced path and \(M=x_{\lfloor m/2\rfloor}\), every
vertex is within \(\lceil m/2\rceil+1\) of \(M\), so
\(r\le\lceil m/2\rceil+1\), \(m+1\ge2r-1\). Under (A) the longest induced path therefore
has exactly \(2r-1\) vertices. This is the path to which §2 is applied in the abstract
route; in the isometric route (§4, §7) we instead use a diametral geodesic, which need
not be longest induced.

Notation: \(d(x,y)\) is distance in \(G\); a geodesic is an induced path; for a vertex
\(z\) and a path/set \(P\), \(d(z,P)=\min_{x\in P}d(z,x)\).

Already closed outside the core (for orientation): if \(D\ge2r-1\) a diametral geodesic
has \(\ge2r\) vertices. If some support has \(\operatorname{ecc}(v)\ge2r-2\), then with
leaf \(u\) at \(v\) and \(w\) at distance \(\operatorname{ecc}(v)\) from \(v\), the
geodesic \(v\dots w\) plus \(u\) is an induced path on
\(\operatorname{ecc}(v)+2\ge2r\) vertices. Hence in the remaining core we may assume
\(D\le2r-2\) and \(\operatorname{ecc}(v)\le2r-3\), as stated.

---

## 2. Generalized Lemma M and Lemma Seg (parity version) — complete for all \(r\)

This is a verbatim generalization of Lemma M + Lemma Seg in
`rad4_ecc4_complete_proof.md` §2 (there \(r=4\), \(2r-1=7\)).

### Lemma M\(_r\)

Assume (A). Let \(P=x_0x_1\dots x_{2r-2}\) be an induced path on \(2r-1\) vertices,
\(m=x_{r-1}\) its middle, and \(s\) a vertex with \(d(m,s)=r\) (such an \(s\) exists:
\(\operatorname{ecc}(m)\ge r\), and a geodesic from \(m\) to a farthest vertex truncated
at \(r\) steps gives one; then \(s\notin P\) since \(d(m,x_i)\le r-1\) via \(P\)).
Let \(j=d(s,P)\).

(a) If \(j=1\) then \(N(s)\cap P=\{x_0,x_{2r-2}\}\).

(b) If \(j\ge2\), let \(s=y_0y_1\dots y_j\) be a shortest \(s\)-\(P\) path,
\(t=y_{j-1}\), \(N=N(t)\cap P\), \(L=j-1\in\{1,\dots,r-1\}\). Then \(|N|\ge2\) and
\(\min N<r-1<\max N\). Moreover \(t\notin P\), the vertices \(y_0,\dots,y_{j-2}\) have no
neighbours in \(P\), and every \(i\in N\) satisfies \(|i-(r-1)|\ge r-L-1\). In
particular, for \(L\le r-2\),
\[
N\subseteq [0,L]\ \cup\ [2r-L-2,\,2r-2],
\tag{2.1}
\]
two blocks of \(L+1\) indices each; for \(L=r-1\) the restriction is vacuous.

*Proof.* (a) By (M1\(_r\)) \(s\) has \(\ge2\) neighbours in \(P\). For \(x_i\in N(s)\),
\(r=d(m,s)\le d(m,x_i)+1\) and \(d(m,x_i)\le|i-(r-1)|\), so \(|i-(r-1)|\ge r-1\), i.e.
\(i\in\{0,2r-2\}\). ∎

(b) \(j\le d(s,m)=r\), so \(L\le r-1\). The \(y_i\) satisfy \(d(s,y_i)=i\) and
\(d(y_i,P)=j-i\); hence \(t\notin P\) and \(y_i\), \(i\le j-2\), has no \(P\)-neighbour.
\(|N|\ge2\) by (M1\(_r\)) applied to \(P,t\).

*Extremal extensions.* Let \(h=\max N\). The path
\(s=y_0\dots t-x_h-x_{h+1}\dots x_{2r-2}\) is induced (the \(s\)-\(t\) segment is a
geodesic, the \(P\)-segment is induced, a cross edge \(y_ix_k\) with \(i\le j-2\) gives
\(d(s,x_k)\le i+1<j\le d(s,x_k)\), and with \(i=j-1\) gives \(x_k\in N\) so \(k\le h\) by
maximality and \(k\ge h\) by the segment; with \(i=j\), \(P\)-inducedness leaves only
the path edge \(x_hx_{h+1}\)). It has \(j+(2r-1-h)\) vertices, so by (M1\(_r\))
(no induced \(P_{2r}\)) \(j\le h\). Symmetrically \(j\le2r-2-\min N\).
If \(\max N\le r-1\) then
\(d(m,s)\le d(m,x_{\max N})+j\le(r-1-\max N)+j\le r-1\), contradiction; similarly
\(\min N\ge r-1\) is impossible. Hence \(\min N<r-1<\max N\).

*Restrictions.* \(d(s,t)=L\) (subpath of a shortest \(s\)-\(P\) path), so
\(d(m,t)\ge r-L\). For \(x_i\in N\), \(d(m,x_i)\ge r-L-1\) while
\(d(m,x_i)\le|i-(r-1)|\). ∎

### Lemma Seg\(_r\) (parity segment collections)

In the situation of Lemma M\(_r\)(b), write \(N=\{i_1<\dots<i_k\}\) (\(k\ge2\),
\(i_1<r-1<i_k\)) and let \(Q\) be the path \(t-q_1-\dots-q_L=s\).
Let \(H=P\cup\{t\}\cup Q\). For neighbour \(i_j\) let its *maximal segment* be
\(S_j=\{x_{i_{j-1}+1},\dots,x_{i_{j+1}-1}\}\) (\(i_0=-1\), \(i_{k+1}=2r-1\)), of length
\(\ell_j=i_{j+1}-i_{j-1}-1\); \(S_j\) contains exactly one neighbour of \(t\).
Neighbours at odd positions \(1,3,5,\dots\) have pairwise disjoint, non-adjacent
segments (successive odd segments are separated by the intervening even neighbour
vertex), and similarly for even positions. Together with \(t,Q\) each parity class
induces a tree of size \((\sum\ell_j)+1+L\) over its class. Telescoping,

\[
\begin{array}{ll}
k=2m: & \sum_{\rm odd}=i_k-m+1,\qquad \sum_{\rm even}=2r-1-i_1-m;\\[2pt]
k=2m+1: & \sum_{\rm odd}=2r-1-m,\qquad \sum_{\rm even}=i_k-i_1-m.
\end{array}
\tag{2.2}
\]

**Then \(H\) contains an induced tree on \(2r\) vertices, except possibly when
\(1\le L\le r-2\), \(k=2m\) with \(m\ge2\), and**
\[
\boxed{\;N=E_r(L,m):=\{\delta,\dots,L\}\cup\{2r-L-2,\dots,2r-2-\delta\},
\quad \delta:=L+1-m.\;}
\tag{E}
\]
For (E) both parity sums equal \(2r-2-L\) (one short of the required \(2r-1-L\)).

*Proof.* We need a parity sum \(\ge2r-1-L\) (then total \(\ge2r\)).

\(k=2\) is handled for every \(L\) by the *extended two segments*
\(A=\{x_0,\dots,x_{i_2-2}\}\), \(B=\{x_{i_2},\dots,x_{2r-2}\}\): straddling gives
\(i_2-i_1\ge2\), so \(A\) contains \(i_1\) and no other neighbour, \(B\) contains \(i_2\),
\(A,B\) are disjoint and non-adjacent, \(|A|+|B|=2r-2\), total \(2r-1+L\ge2r\).

Assume \(k\ge3\).

\(L=r-1\): need sum \(\ge r\). Odd \(k=2m+1\le2r-1\): \(\sum_{\rm odd}=2r-1-m\ge r\).
Even \(k=2m\ge4\): if both sums \(\le r-1\) then \(i_k\le r+m-2\) and \(i_1\ge r-m\)
(by (2.2)), so \(i_k-i_1\le2m-2\), contradicting distinctness \(i_k-i_1\ge2m-1\).

\(1\le L\le r-2\): use (2.1), so \(k\le2L+2\) and \(r-1\notin N\).
Odd \(k=2m+1\): \(2m+1\le2L+2\) gives \(m\le L\), so
\(\sum_{\rm odd}=2r-1-m\ge2r-1-L\).
Even \(k=2m\), \(m\ge2\): both sums \(\le2r-2-L\) iff (by (2.2))
\(i_1\ge L+1-m\) and \(i_k\le2r-2-(L+1-m)\). Put \(\delta=L+1-m\ge0\)
(\(m\le L+1\) since \(k\le2L+2\)). The number of neighbours \(\le L\) is at most
\((L+1)-i_1\le m\), and the number \(\ge2r-L-2\) is at most
\(i_k-(2r-L-2)+1\le m\); since the total is \(2m\), equality holds throughout:
\(i_1=\delta\), \(i_k=2r-2-\delta\), exactly \(m\) neighbours on each side, hence
\(N=E_r(L,m)\). Conversely for (E), \(i_1=\delta\), \(i_k=2r-2-\delta\), so both sums
in (2.2) are \(2r-1-\delta-m=2r-2-L\). ∎

*Remark.* The number of parity-exception patterns (E) is
\(\sum_{L=1}^{r-2}L=(r-1)(r-2)/2\): for \(r=4\) these are exactly (E1)–(E3) of the
\(r=4\) proof; for \(r=5\) there are \(6\), for \(r=6\) there are \(10\), etc.
Note \(L=r-1\) never gives an exception, for any \(r\) — the \(r=4\) proof's
"L=3 is done" is this case.

So far everything generalizes verbatim. The next section shows the parity
exceptions (E) are not all genuine, but a classified subfamily is.

---

## 3. Optimal segment selection: which parity exceptions are genuine?

The parity collections are two specific independent sets of neighbours. In \(H\) one
may choose *any* set of neighbours no two consecutive in the order
\(i_1<\dots<i_k\): their maximal segments are then pairwise disjoint and non-adjacent,
each contains exactly one \(t\)-neighbour, and with \(t,Q\) they induce a tree.
Hence \(H\) contains a \(2r\)-tree iff the maximum-weight independent set of the
weights \(\ell_j\) satisfies
\[
\alpha:=\max_{J\text{ independent}}\sum_{j\in J}\ell_j\ \ge\ 2r-1-L=:T .
\tag{3.1}
\]
(Conversely, any induced tree in \(H\) containing \(t\) restricts to P-intervals each
containing exactly one neighbour and contained in that neighbour's maximal segment;
for the patterns (E) below this gives \(\operatorname{tree}(H)\le\alpha+1+L\) — see the
territory remark at the end of this section. Trees not containing \(t\) lie in \(P\) or
in \(Q\) alone.)

### Weights in the parity-exception patterns

Fix \(N=E_r(L,m)\), \(2\le m\le L+1\), \(\delta=L+1-m\), \(G:=2r-2L-2\ge2\).
Left block \(i_j=\delta+j-1\) (\(1\le j\le m\)), right block
\(i_j=2r-L-2+(j-m-1)\) (\(m+1\le j\le2m\)). The weights are
\[
\ell=\bigl[\,\delta+1,\ \underbrace{1,\dots,1}_{m-2},\ G,\ G,\
\underbrace{1,\dots,1}_{m-2},\ \delta+1\,\bigr].
\tag{3.2}
\]
Indeed interior block neighbours have neighbours at distance \(1\) on both sides in
\(P\), so segment \(=\{\text{itself}\}\); the first segment is \(\{x_0,\dots,x_\delta\}\),
the last is \(\{x_{2r-2-\delta},\dots,x_{2r-2}\}\); the two inner neighbours
(\(x_L\), \(x_{2r-L-2}\)) have segments extending across the middle gap
\(\{x_{L+1},\dots,x_{2r-L-3}\}\), of length \(G\) each.

### Computing \(\alpha\) for (E)

\(m=2\): \(\ell=[\delta+1,G,G,\delta+1]\) with \(\delta=L-1\). The candidates are
"both ends" (\(2\delta+2=2L\)) and "one inner \(+\) far end" (\(G+\delta+1=2r-L-2=T-1\)).
Hence \(\alpha=\max(2L,\,T-1)\), and \(\alpha\ge T\) iff \(2L\ge2r-1-L\), i.e.
\(3L+1\ge2r\).

\(m\ge3\): an independent set either uses an inner \(G\)-position or not.
On a path of weights \([\delta+1,1,\dots,1]\) an optimal independent set picks the
first weight (it dominates: \(\delta+1\ge1\) exceeds the at-most-one extra \(1\) weight
gained by skipping it), giving \(\delta+1+\lceil(\text{length}-2)/2\rceil\) by the
obvious DP. Counting positions on each side of a chosen inner \(G\) (excluding the
adjacent position on the near side, and the other \(G\)) and simplifying by parity
(\(m=2t+1\) odd, \(m=2t\) even) gives the closed forms
\[
\alpha_G \;=\; G+2\delta+2+\Bigl\lceil\tfrac{m-3}{2}\Bigr\rceil
      +\Bigl\lceil\tfrac{m-4}{2}\Bigr\rceil \;=\;2r-m-1,
\qquad
\alpha_{\rm noG}\;=\;
\begin{cases}2L-m+1,&m\text{ odd},\\ 2L-m+2,&m\text{ even}.\end{cases}
\]
(For \(m\) odd the two ceilings are both \(t-1\); for \(m\) even they are
\(t-1,t-2\); \(\delta=L+1-m\) in both cases.) Now
\(\alpha_G\ge T\iff2r-m-1\ge2r-1-L\iff L\ge m\).
If \(m\le L\) (i.e. \(\delta\ge1\)) we are done via \(\alpha_G\).
If \(m=L+1\) (\(\delta=0\)) then \(\alpha_G=T-1\), and
\(\alpha_{\rm noG}\ge T\) would require \(2L+1\ge2r\) (\(m\) odd) or
\(2L+2\ge2r\) (\(m\) even), i.e. \(L\ge r\) resp. \(L\ge r-1\), impossible for
\(L\le r-2\). Hence for \(m\ge3\), \(\alpha<T\) iff \(\delta=0\).

### Genuine exceptions

Combining §2 and the above:

> **Theorem (genuine exceptions).** Under (A), with \(P,t,Q,s\) as in Lemma M\(_r\),
> either \(H\) contains an induced \(2r\)-tree, or \(j=1\) in Lemma M\(_r\)(a), or
> \(N\) is one of the following *genuine* patterns, in which \(\alpha=T-1\) and
> \(\operatorname{tree}(H)=2r-1\):
>
> * **(GF) full blocks:** \(m=L+1\) (\(\delta=0\)), any \(1\le L\le r-2\):
>   \(N=\{0,\dots,L\}\cup\{2r-L-2,\dots,2r-2\}\);
> * **(GS) small \(m=2\):** \(N=\{L-1,L\}\cup\{2r-L-2,2r-L-1\}\) with
>   \(3L+1<2r\) (note \(L=1\) is both (GF) and (GS): \(N=\{0,1,2r-3,2r-2\}\)).

*Territory bound (why \(\operatorname{tree}(H)\le\alpha+1+L\) for (E)).* Delete \(t\)
from an induced tree \(S\ni t\) in \(H\): the \(P\)-components are intervals, each
containing exactly one neighbour (two neighbours in one component would close a cycle
through \(t\)) and contained in that neighbour's maximal segment (the interval cannot
include any other neighbour vertex). Intervals for \(P\)-adjacent neighbours cannot
both occur (they would be joined by the \(P\)-edge between them). For (E) all maximal
segments are pairwise disjoint except the inner pair, whose union has size \(G+1\);
two disjoint non-adjacent subintervals of it have total size \(\le G\), the same bound
as a single inner segment. Hence the \(P\)-part of \(S\) has size at most the
independent-set optimum \(\alpha\) computed above, and the \(Q\)-part at most \(L\)
vertices beyond \(t\). For (GF)/(GS), \(\alpha=T-1\), so \(|S|\le2r-1\); \(P\) itself
achieves \(2r-1\). ∎ (sketch; the \(L=1\) case is a direct four-neighbour check:
territories \(\{0\},\{1,\dots,2r-4\},\{2,\dots,2r-3\},\{2r-2\}\), and the best
non-adjacent choice is one middle territory plus the far end, \(2r-3\) \(P\)-vertices.)

**Examples.** \(r=5\): genuine patterns (in \((L,m)\) notation) are
\((1,2),(2,2),(2,3),(3,4)\) — four. The parity exceptions \((3,2)\) and \((3,3)\) are
*not* genuine: for \((3,2)\), \(\ell=[3,2,2,3]\) and picking both end segments
\(\{x_0,x_1,x_2\},\{x_6,x_7,x_8\}\) gives \(\alpha=6=T\); for \((3,3)\),
\(\ell=[2,1,2,2,1,2]\) and \(\{1,3,6\}\) (positions) gives \(\alpha=6=T\).
\(r=6\): genuine \((1,2),(2,2),(2,3),(3,2),(3,4),(4,5)\) — six.
\(r=7\): add \((4,2),(5,6)\) — eight. In general the genuine count is
\((r-2)+\lfloor(2r-2)/3\rfloor-1\) (full blocks plus small-\(L\) \(m=2\) patterns,
\(L=1\) counted twice). These values were verified by exact subset enumeration of
\(\operatorname{tree}(H)\) for \(r\le7\) and by the weight DP for \(r\le12\)
(Appendix A); the classification above is proved analytically for (E), and §2 covers
all non-(E) \(N\).

**Conclusion of §§2–3.** The middle-of-\(P_{2r-1}\) + arm (\(s\)-\(Q\)-\(t\)) construction
closes *everything* except: (i) the \(j=1\) cycle case \(P\cup\{s\}\cong C_{2r}\), and
(ii) the genuine patterns (GF)/(GS), which are realized by an explicit graph \(H\)
with \(\operatorname{tree}(H)=2r-1\) and \(d(m,s)=r\). **No argument using only
\(P,t,Q,s\) can close (GF)/(GS).** In the \(r=4\) proof they were closed with spare
vertices from outside \(P\); §5 explains why that spare supply is a numerical
coincidence of \(r=4\). First, §4 shows the isometric (geodesic) version of the same
argument *does* eliminate (GF)/(GS) — at the boundary diameter only.

---

## 4. The isometric/diametral version: \(\operatorname{diam}=2r-2\) is closed

Replace the longest induced path by a **diametral geodesic**
\(P=x_0\dots x_D\) (\(D=\operatorname{diam}(G)\)). It is isometric:
\(d(x_i,x_j)=|i-j|\), and every vertex's neighbours on \(P\) lie in a short window:

**Window lemma.** If \(z\) is adjacent to \(x_i\) and \(x_j\) (\(i<j\)) on a diametral
geodesic, then \(j-i\le2\).
*Proof.* \(D=d(x_0,x_D)\le i+2+(D-j)\) (walk along \(P\) to \(x_i\), edge to \(z\),
edge to \(x_j\), along \(P\) to \(x_D\)), so \(j-i\le2\). ∎

**Theorem.** If \(r\ge3\) and \(\operatorname{diam}(G)=2r-2\) then
\(\operatorname{tree}(G)\ge2r\) (no \(\delta\)/leaf hypothesis needed).

*Proof.* Assume (A). The diametral geodesic \(P\) has \(2r-1\) vertices; apply
Lemma M\(_r\) with \(m=x_{r-1}\), \(s\) at distance \(r\) from \(m\).
Case \(j=1\): Lemma M\(_r\)(a) gives \(N(s)\cap P=\{x_0,x_{2r-2}\}\), spread
\(2r-2>2\) (as \(r\ge3\)), contradicting the window lemma.
Case \(j\ge2\): by Seg\(_r\), either \(H\) has a \(2r\)-tree (done, contradicting (A))
or \(N=E_r(L,m)\) for some \(L\le r-2\). But in (E),
\(\max N-\min N=(2r-2-\delta)-\delta=2r-2-2\delta\) with
\(\delta=L+1-m\le L-1\le r-3\), so the spread is \(\ge4>2\), contradicting the window
lemma applied to \(t\). (The case \(L=r-1\) has no (E) exceptions by §2.) ∎

*Corollaries for the stated core.* (1) The case \(\operatorname{diam}=2r-2\) in the
prompt's core is closed; the effective remaining core is
\(\operatorname{diam}\le2r-3\) (this matches the definition used in
`tinsel_r5_hunt.md`). (2) If any support has \(\operatorname{ecc}(v)=2r-3\), then for
leaf \(u\) at \(v\) and \(w\) at distance \(2r-3\) from \(v\),
\(d(u,w)=2r-2\le\operatorname{diam}\le2r-2\), so we are in the previous case.
Hence in the remaining core every support has \(\operatorname{ecc}(v)\le2r-4\).

Why this does not extend to \(D\le2r-3\) is §7: a diametral geodesic then has only
\(D+1\le2r-2\) vertices, (M1\(_r\)) no longer applies to it, and the deficit
\(k:=2r-1-D\ge2\) must be made up by spare vertices.

---

## 5. Direct generalization of the \(r=4\) core \(T_0\cup\text{arm}\): where the numerics break

Recall the \(r=4\) proof's primary construction. Fix a leaf \(u\) with support \(v\),
\(e:=\operatorname{ecc}(v)\), \(w\) at distance \(e\) from \(v\), geodesic
\(P_0:v=x_0-x_1-\dots-x_e=w\), \(T_0=\{u\}\cup P_0\) (an induced tree, \(e+2\) vertices).
Let \(m_0=x_\mu\), \(\mu=\lfloor e/2\rfloor\), be the middle of \(P_0\). The \(r=4\) proof
takes \(e=r=4\), so \(\mu=2\), \(a_2=m_0\), and an arm of length \(4\) from \(a_2\)
(\(\operatorname{ecc}(a_2)\ge4\)). The core \(C=T_0\cup\text{arm}\) has \(9\)–\(10\)
vertices, the chord variables between arm and \(T_0\) are \(5\)–\(10\) explicit edges,
priority constructions close all patterns except Bad1–3/Bad-A1, and those are closed
by Lemma M/Seg applied to a \(P_7\) *inside* \(C\), using the \(3\) spare core vertices
outside that \(P_7\) (e.g. for \(P_z=w\!-\!a_3\!-\!a_2\!-\!z\!-\!z_2\!-\!z_3\!-\!z_4\) the
spares are \(\{u,v,a_1\}\), forming a path attached to \(P_z\) at \(a_2\) and at
\(z\)/\(v\) in the Bad patterns, at \(m\)-distances \(\le3\), which forces almost all
\(t/q/s\)-to-spare edges absent (Diff) and allows the swap trees of
`rad4_ecc4_complete_proof.md` §6.2).

For general \(r\) with \(r\le e\le2r-3\) (by §4, effectively \(e\le2r-4\) in
the remaining core), the same setup gives:

* \(\max_{x\in T_0}d(m_0,x)=\lfloor e/2\rfloor+1\) (\(u\) at distance \(\mu+1\),
  \(w\) at distance \(\lceil e/2\rceil\)).
* An arm \(m_0=q_0q_1\dots q_r\) (geodesic, \(d(m_0,q_r)=r\)) meets \(T_0\) for
  \(i>\lfloor e/2\rfloor+1\) never, and meets \(u\) never (a geodesic of length
  \(r>\mu+1\) cannot pass through the leaf \(u\)). Hence it has **at least**
  \(r-\lceil e/2\rceil\) vertices outside \(T_0\), with equality for the *following*
  arm that runs along \(P_0\) to \(w\) and then exits. Worst-case core size:
  \[
  |C|\ \ge\ (e+2)+\bigl(r-\lceil e/2\rceil\bigr)\;=\;r+\lfloor e/2\rfloor+2,
  \qquad\text{shortfall }=2r-|C|\ \le\ r-\lfloor e/2\rfloor-2 .
  \tag{5.1}
  \]

Numerics:

| \(r\) | \(e\) | worst-case \(|C|\) | target \(2r\) | shortfall |
|---|---|---|---|---|
| 4 | 4 | 8 | 8 | 0 |
| 5 | 5 | 9 | 10 | 1 |
| 5 | 6,7 | 10 | 10 | 0 |
| 6 | 6,7 | 11 | 12 | 1 |
| 6 | 8 | 12 | 12 | 0 |
| \(r\) | \(r\) | \(r+\lfloor r/2\rfloor+2\) | \(2r\) | \(\approx r/2-2\) |

So the direct core has **zero slack iff \(\lfloor e/2\rfloor=r-2\)**
(\(e\in\{2r-4,2r-3\}\); the latter is §4-closed), and is *short* of the target in the
worst (following-arm) case whenever \(e\le2r-5\), increasingly so for small \(e\).
Three \(r=4\) coincidences are used simultaneously there and fail in general:

1. **\(e=r\) with \(\max_{T_0}d(m_0,\cdot)=r-1\).** At \(r=4\): \(\lfloor4/2\rfloor+1=3=r-1\),
   so the arm's last vertex is the *first* vertex forced outside \(T_0\), and
   \(T_0\) (\(6\) vertices \(=2r-2\)) plus two arm vertices already reaches \(8\).
   For \(r\ge5\), \(e=r\) gives \(\max_{T_0}d(m_0,\cdot)=\lfloor r/2\rfloor+1\ll r-1\):
   the arm spends \(\approx r/2\) steps inside/near \(T_0\) and the core is short
   by \(\approx r/2-2\) (5.1). A second arm iteration (from the middle of the extended
   path) would be needed; each iteration gains roughly \(r-\ell/2\) for a current
   geodesic length \(\ell\), and chords between arm and path are precisely the
   unresolved variables.

2. **Slack for priority swaps.** The \(r=4\) priority constructions (§§4–6 of that
   proof: \(4\)–\(5\) cases per branch, \(10\) chord variables \(e_1,\dots,e_{10}\) with
   \(10\) explicit forbidden combinations from \(d(v,w)=4\)) work because
   \(|C|=9\)–\(10>8\): when a chord is present one may drop an endpoint (\(a_1\), \(w\),
   \(z\), …) and still reach \(8\). When worst-case \(|C|=2r\) exactly, dropping any
   vertex falls short, so the same priority logic has no room; when \(|C|<2r\) it
   cannot reach the target at all from \(C\) alone. For general \(r\) the chord
   variables are all arm-\(T_0\) pairs at \(m_0\)-levels differing by \(\le1\)
   ((Diff)): \(O(e)\) variables (\(T_0\) has \(\le2\) vertices per \(m_0\)-level, plus
   \(u\)), but no uniform priority lemma (e.g. "take a chord closest to \(m_0\)" with a
   segment-counting proof à la §3) is proved here, and the \(r=4\) lists do not
   obviously lift: the forbidden combinations there are
   \(v\)-\(w\) walks of length \(<4\le e\) through two chords, which for general \(e\)
   forbid only chord pairs whose level-sum is \(<e-2\), a weaker/different pattern
   when \(e\approx r\ll2r\).

3. **Spare supply for Bad-pattern closing.** In \(r=4\), \(P_{\rm bad}\) (\(7\) vertices)
   inside \(C\) (\(9\)–\(10\) vertices) leaves \(3\) spares attached to \(P_{\rm bad}\)
   at vertices within distance \(1\)–\(2\) of its middle \(m\), at \(m\)-distances
   \(\le3\); the forced absences \(s\!-\!v\), \(s\!-\!a_1\), \(q\!-\!v\) (mostly) are what
   make the §6.2 swap trees induced. In general, a \(P_{2r-1}\) inside the worst-case
   core \(C\) exists only if \(|C|\ge2r-1\), i.e. \(\lfloor e/2\rfloor\ge r-3\)
   (\(e\ge2r-6\)); the spare count \(|C|-(2r-1)\) is then \(0\) or \(1\), attached
   wherever the arm happens to chord — there is no guarantee of a spare path of
   length \(3\) attached near the middle with controlled \(m\)-distances. Branching
   arms *do* supply spares, but the following-arm case (the worst case, and the one
   where \(C\) is essentially the geodesic \(u\!-\!v\!-\!\dots\!-\!w\!-\!\text{tail}\))
   supplies none: it is exactly the isometric deficit situation of §7 with
   \(D\approx r+\lfloor e/2\rfloor\).

**Conclusion on the direct route.** The \(T_0\)+arm core generalization closes, at
best, subcases where the arm branches enough that \(|C|\ge2r+1\) with spares near the
middle — but no uniform chord/priority lemma is established here for those subcases
either, and the following-arm/small-\(e\) case is a genuine obstruction (it recurses
to §7). The \(r=4\) proof is therefore not a template that scales by replacing
\(4\) by \(r\); it exploits \(e=r=4\), \(\max_{T_0}d(m_0,\cdot)=r-1\), and
\(|C|\ge2r\) simultaneously.

---

## 6. Lemma L, statement (C), and the restricted invariant that would close the core

`findings/tinsel_lemma_L.md` tested, for \(K=2r-1\):

* **(A)** every centre \(c\) lies on an induced \(P_K\);
* **(B)** every centre \(c\) lies in an induced tree on \(K\) vertices;
* **(C)** for every leaf pair \((u,v)\), \(G-u\) has an induced tree on \(K\) vertices
  containing \(v\) (then \(+u\) gives a \(2r\)-tree immediately).

Results: (A) has \(2{,}520\) failures in the exhaustive \(n\le7\) range (all
\(n=7,r=3,D=5\)) and \(14\) in the \(8\le n\le18\) structured/random pool;
(B) has \(2{,}520+5\) failures; (C) has **exactly one** failure in the whole tested
scope: the \(n=12,r=5,D=9\) layered graph (leaf \(7\), support \(5\)). **Every (A)/(B)
failure signature in that report has \(D=2r-1\)** (diam \(5,7,9\) for \(r=3,4,5\)
respectively), and the sole (C) failure also has \(D=2r-1\). Universal Lemma L is
therefore false, but its failures in the tested scope are confined to
\(\operatorname{diam}=2r-1\) — outside even the prompt's core (\(D\le2r-2\)), and a
fortiori outside the remaining core (\(D\le2r-3\), §4).

This suggests the candidate new invariant:

> **Restricted (C′) (unproved).** In the remaining core
> (\(D\le2r-3\), \(\delta=1\), non-tree, support eccentricities \(\le2r-4\)), every
> leaf pair \((u,v)\) satisfies: \(G-u\) contains an induced tree on \(2r-1\) vertices
> containing \(v\).

(C′) would close the conjecture in the remaining core in one line (\(+u\)).
It is *not* proved here. Evidence and the shape of a possible proof/obstruction:

*Computational evidence.* In the tinsel_lemma_L pool, the only (C) failure has
\(D=9>8\); no (C) failure with \(D\le2r-3\) was found there (exhaustive \(n\le7\):
none at all). New exact checks for \(r=5\) in the remaining core (Appendix A):
\(1500\) generated core graphs (\(n=12\)–\(20\), \(r=5\), \(D=6\)–\(8\), \(\delta=1\),
non-tree, support ecc \(\le7\); random-tree-plus-edges, layered-block, and
cycle-plus-chords generators, each with a pendant leaf) — (C) held for every leaf
pair tested; and in the first \(400\) of those graphs all \(2998\) centres lay on an
induced \(P_9\) (restricted Lemma L for centres, \(r=5\)). These are generator-limited
checks, not a proof, and only \(r=5\) — but they corroborate that \(D\le2r-3\) is the
right hypothesis to add.

*Why \(D=2r-1\) is essential — the triangle-block archetype.* The (C) failure graph
is a "triangle block" \( \{4,5,6\} \) in the middle of two tails: with
\(v=5\), neighbours \(a=4\), \(b=6\) joined by an edge, tail lengths
\(\alpha=d(a,\text{left end})\), \(\beta=d(b,\text{right end})\), plus leaf \(u\) at
\(v\). Then \(\operatorname{ecc}(v)=1+\max(\alpha,\beta)\), \(\operatorname{diam}
=\alpha+\beta+1\) (end to end via \(a\!-\!b\)), and any induced tree containing \(v\)
in \(G-u\) can use at most one of the two tails (using both closes the triangle
\(v\!-\!a\!-\!b\!-\!v\)), of size \(\le\max(\alpha,\beta)+2\). For
\(\alpha=\beta=r-1\): \(\operatorname{rad}=r\), \(D=2r-1\), max through-\(v\) tree
\(\le r+1<2r-1\) — (C) fails maximally. If instead \(\alpha+\beta+1\le2r-3\)
(\(D\le2r-3\) in this archetype, with both tails of length \(\ge1\)), then the middle
vertex of the end-to-end diametral path (on whichever tail it lies) has
\(\operatorname{ecc}=\lceil(\alpha+\beta+1)/2\rceil\le r-1\): its distances to the two
tail ends are \(\lfloor(\alpha+\beta+1)/2\rfloor\) and
\(\lceil(\alpha+\beta+1)/2\rceil\), and its distance to \(u\) is dominated by the
distance to the far tail end on the opposite side. Hence
\(\operatorname{rad}\le r-1\) and the archetype leaves the core. **This is the mechanism a proof of (C′) must generalize:**
a "blocking" configuration for through-\(v\) trees forces two vertices at distance
\(\ge2r-1\) *or* forces \(\operatorname{rad}\le r-1\) via the middle of a diametral
path — but in general the block need not be a triangle with two path tails; it can be
a general \(2\)-connected piece with several attachment windows, and off-path
branches can raise the diametral middle's eccentricity (as the other side of an even
cycle does in \(C_{2r}\)+pendant, where (C′) holds). Formalizing "blocking ⇒
\(D\ge2r-1\) or \(\operatorname{rad}\le r-1\)" is precisely the missing blocking lemma;
it is not proved here, and §3's genuine patterns show the analogous statement for
*paths* (without the diametral/rad hypotheses on all vertices) is false.

---

## 7. Isometric deficit route: residual cases for \(D\le2r-3\)

Let \(P=x_0\dots x_D\) be a diametral geodesic, \(k:=2r-1-D\ge2\) the deficit
(\(P\) has \(D+1=2r-k\) vertices). Let \(m=x_\mu\), \(\mu=\lfloor D/2\rfloor\), and
\(s\) with \(d(m,s)=r\) as before. The window lemma (§4) holds, but (M1\(_r\)) does not
apply to \(P\) (it is short), so \(t\) (penultimate vertex on a shortest \(s\)-\(P\)
path, \(L=d(s,P)-1\)) may have \(1\) neighbour in \(P\).

Segment constructions on \(P\) (as in §3, now with \(P\) isometric so \(P\) is induced
and neighbours of any vertex lie in a window of diameter \(\le2\)):

* **Spread-2 window** (\(N(t)\supseteq\{x_a,x_{a+2}\}\)): intervals
  \([0..a]\) and \([a+2..D]\) (drop \(x_{a+1}\)) each contain exactly one
  \(t\)-neighbour and are non-adjacent; with \(t,Q\) they induce a tree on
  \(D+L+1\) vertices. This reaches \(2r\) iff \(L\ge k\).
* **Consecutive window** (\(N(t)\subseteq\{x_i,x_{i+1}\}\)): only one side can be
  used (intervals containing both neighbours merge into a cycle with \(t\) — the
  window pair with \(t\) is a triangle). Best tree:
  \(\max(i+1,D-i)+L+1\) vertices (one side \(+t+Q\)). Since every neighbour
  \(p\in N(t)\) has \(d(s,p)=L+1\), \(r\le d(m,p)+L+1\); if the window is near \(m\)
  then \(L\) is forced large (\(\approx r\)), but \(\max(i+1,D-i)\approx D/2\), giving
  \(\approx r+D/2+1<2r\) for \(D\le2r-3\) (e.g. \(D=2r-3\), window
  \(\{x_{r-2},x_{r-1}\}\): best \(\ge2r-2\) by this construction, short by \(2\)).

Residual cases (precise obstructions for this route):

* **(R1) Close attachment, spread-2:** \(L<k\). The two-sided tree has
  \(D+L+1\le2r-1\) vertices, short by \(k-L\ge1\). Here \(s\) is close to \(P\) and
  the window is far from \(m\) (\(d(m,\text{window})\ge r-L-1\)); extremal extension
  paths \(s\!\dots\!t\!-\!x_h\!\dots\!x_D\) are induced but have
  \(\le D+L+1\) vertices.
* **(R2) Consecutive/singleton window near \(m\):** one-sided tree short as above,
  even though \(L\) is large. The long \(Q\)-arm attached at a middle window cannot
  be combined with both sides of \(P\) because of the triangle
  \(t\!-\!x_i\!-\!x_{i+1}\!-\!t\) (or the single neighbour).
* **(R3) \(j=1\):** \(s\) itself has \(1\) or \(2\) neighbours in \(P\), within a
  window far from \(m\); best trees are \(P\) plus \(s\) on one side, again
  \(\le D+2\) or \(D+1\) vertices.

In all three, a **spare arm** could close the deficit: a path attached to \(P\) in a
window disjoint from \(t\)'s window, of length at least the shortfall, whose internal
vertices have no other neighbours in the chosen segment tree. The leaf arm
\(u\!-\!v\!-\!\dots\!-\!P\) is the canonical spare (length \(d(v,P)+1\), window
\(\le2\) by the window lemma applied to \(v\)), and in the \(r=4\) proof the spares
were exactly of this type with windows forced near the middle. But there is no
guarantee here that \(v\)'s window is disjoint from \(t\)'s, nor that
\(d(v,P)+1\) exceeds the shortfall \(k-L\) (resp. the (R2) shortfall, which can be
\(\approx r-D/2\)). The missing statement is:

> **Isometric Deficit Lemma (unproved).** For a diametral geodesic \(P\) as above,
> either the segment trees reach \(2r\), or there is a spare arm attached to \(P\) at
> a window disjoint from the \(s\)-attachment window, of length at least the
> shortfall in (R1)–(R3).

Attempts to prove it via \(\operatorname{ecc}(x)\ge r\) for \(x\in P\) (each such \(x\)
with \(\operatorname{ecc}_H(x)<r\) in the local graph \(H=P\cup\{t\}\cup Q\cup\{s\}\)
needs an outside witness at distance \(\ge r\)) produce spare *paths*, but their
attachment windows and lengths are uncontrolled — this is the same difficulty as in
§3, now with the extra window constraint. Choosing \(P\) to maximize endpoint
distance / minimize deficit does not obviously help: in genuine pattern (GF) the
endpoints of the abstract longest path are at distance \(2\) in \(G\) (via \(t\)), and
maximality of endpoint distance is exactly what a second application of Lemma M\(_r\)
would need to exploit — an iteration whose potential (e.g. \(L\), or \(\delta\) in
(E)) is not shown here to decrease. **This iteration / potential is the "new
invariant" that is still missing.**

---

## 8. Leaf-deletion induction: reduction to two essential cases

Induction on \(n\) by deleting a leaf \(u\) (support \(v\)) is natural: distances among
\(V\setminus\{u\}\) are unchanged in \(G-u\) (a shortest path between other vertices
never uses a leaf), \(\operatorname{rad}(G-u)\in\{r-1,r\}\) (for a centre \(c'\) of
\(G-u\), \(\operatorname{ecc}_G(c')\le\operatorname{rad}(G-u)+1\) since only the target
\(u\) is added, at distance \(d(c',v)+1\)), a cycle of \(G\) persists in \(G-u\)
(non-tree preserved), \(\operatorname{diam}(G-u)\in\{D-1,D\}\), and support
eccentricities do not increase. Hence if \(G-u\) is still in the core with the same
\(r\) — i.e. \(\delta(G-u)=1\) and \(\operatorname{rad}(G-u)=r\) — induction on \(n\)
gives \(\operatorname{tree}(G-u)\ge2r\), and \(\operatorname{tree}(G)\ge
\operatorname{tree}(G-u)\) is done. The induction is blocked exactly by:

* **(E1) \(\delta(G-u)\ge2\):** \(u\) is the *unique* leaf and
  \(\deg_G(v)\ge3\). (Otherwise \(v\) becomes a leaf, or another leaf persists.)
  This case is real and tight: \(C_{2r}\)+pendant has it, with
  \(\operatorname{rad}(G-u)=r\), \(\delta(G-u)=2\), and (C′) holds there because
  \(G-u=C_{2r}\) has a \(P_{2r-1}\) through \(v\). In general (E1) requires an induced
  tree on \(2r-1\) vertices containing \(v\) in a \(\delta\ge2\) graph — a
  through-specified-vertex statement of Lemma-L/(B) type, with only
  \(\operatorname{tree}\ge\operatorname{rad}+1\) available from the \(\delta\ge2\) theory
  (`agent2_proof_strategy.md` Theorem A). The hypotheses that must be used are
  \(\operatorname{diam}(G-u)\le2r-3\) (after §4) and the support bound translated to
  \(G-u\); no proof is given here.
* **(E2) \(\operatorname{rad}(G-u)=r-1\):** every centre of \(G\) has \(u\) as a
  unique farthest vertex. Induction for \(r-1\) would give only
  \(\operatorname{tree}(G-u)\ge2r-2\), and \(+u\) (if \(v\) is in the tree) gives
  \(2r-1\): short by \(1\) even in the best case. Closing (E2) again needs a
  through-\(v\) tree of size \(2r-1\) in \(G-u\), i.e. (C′) with the *original* \(r\).
  Whether (E2) is realizable at all with \(G\) non-tree and \(D\le2r-3\) is itself
  unclear (for trees it is the path example; naive non-tree modifications tend to
  raise \(\operatorname{rad}(G-u)\) back to \(r\) because the added cycle raises the
  eccentricity of \(G-u\)'s centres) — a precise sub-question left open here.

So leaf induction does not give a free proof; it *reduces* the remaining core to
(E1)/(E2), both of which are (C′)-type through-\(v\) statements in \(G-u\). This is
the same missing lemma as in §6, seen from the induction side.

---

## 9. Summary of the obstruction, and status

| Route | What is proved here | Exact obstruction |
|---|---|---|
| Abstract longest \(P_{2r-1}\) + Lemma M\(_r\)/Seg\(_r\) (§§2–3) | Everything except \(j=1\) cycle case and genuine patterns (GF)/(GS); \(\operatorname{tree}(H)=2r-1\) for them | Spares outside \(H\) with controlled windows/distances; \(H\) alone cannot close (GF)/(GS) |
| Diametral (isometric) \(P_D\) (§4, §7) | \(D=2r-2\) closed for all \(r\ge3\); window lemma | Deficit \(k\ge2\): residuals (R1) \(L<k\), (R2) consecutive middle window, (R3) \(j=1\) |
| Direct \(T_0\)+arm core (§5) | Worst-case core size \(r+\lfloor e/2\rfloor+2\); \(r=4\) numerics explained | Following-arm/small-\(e\) shortfall; chord enumeration \(O(e)\) vars with no uniform priority lemma; spare supply |
| Lemma L / (C) (§6) | Universal (A)/(B) false; all tested failures at \(D=2r-1\); triangle archetype analysed | Restricted (C′) in remaining core: blocking ⇒ \(D\ge2r-1\) or \(\operatorname{rad}\le r-1\) (unproved) |
| Leaf induction (§8) | Reduction complete except (E1)/(E2) | Through-\(v\) tree in \(G-u\): (E1) \(\delta\ge2\) case (tight \(C_{2r}\)+pendant), (E2) radius-drop case |

**Answer to the posed question.** A generalized Middle-of-\(P_{2r-1}\) + arm
construction does *not* by itself close all \(r\ge5\): it closes all cases except the
explicit genuine patterns (GF)/(GS) (and the \(j=1\) cycle case, which the leaf
closes iff the support lies on that cycle), and those patterns are realizable with
\(\operatorname{tree}(H)=2r-1\). The \(r=4\) proof succeeded because its ambient core
supplied spares and had zero shortfall — coincidences that fail for \(r\ge5\) in the
worst case (§5). The isometric variant additionally closes
\(\operatorname{diam}=2r-2\) (§4). What remains is a single through-vertex/spare-arm
phenomenon, formulated equivalently as restricted (C′), the Isometric Deficit Lemma,
or the (E1)/(E2) leaf-induction cases. Computational evidence (prior hunts:
`tinsel_r5_hunt.md` refuted all \(10{,}295\) core records with \(r\ge5\),
\(D\le2r-3\) by explicit tree witnesses, no inconclusive; `tinsel_lemma_L.md` (C)
failure only at \(D=2r-1\); Appendix A \(r=5\) checks) supports that the statement is
true and that the missing lemma is true in the remaining core, but **no proof of the
missing lemma is claimed here**, and in particular Conjecture 84 for \(r\ge5\) in the
open core remains open on the basis of this note.

---

## Appendix A. Computational checks performed for this note (evidence only)

All checks are exact subset enumeration (brute force over \(\binom{n}{K}\) subsets,
testing induced-tree/path conditions directly), in Node.js. They are *not* proofs
for general \(r\); the classification in §3 is proved analytically, computations are
sanity checks.

**A.1 Genuine-pattern local graphs \(H\).** For each \(r\le7\) and each parity
exception \(E_r(L,m)\), \(H\) was built explicitly (\(P_{2r-1}\) plus \(t\) joined to
\(N\), plus path \(t\!-\!q_1\!-\!\dots\!-\!q_L\); \(n=2r+L+1\le19\)) and
\(\operatorname{tree}(H)\) computed by enumerating all subsets. Results match §3:
\(\operatorname{tree}(H)=2r-1\) exactly for (GF)/(GS) patterns
(\(r=5\): \((1,2),(2,2),(2,3),(3,4)\); \(r=6\): add \((3,2),(4,5)\);
\(r=7\): add \((4,2),(5,6)\)), and \(\operatorname{tree}(H)\ge2r\) for the other
parity exceptions, e.g. \(r=5,(3,2)\) and \((3,3)\) have \(\operatorname{tree}(H)=10\).
The weight DP for \(\alpha\) in (E) was also evaluated for \(r\le12\); genuine
patterns in that range are exactly (GF)/(GS) as classified.

**A.2 Restricted (C) and Lemma L at \(r=5\) in the remaining core.** Generators
(LCG seed \(424242\)): (i) random tree on \(n-1\) vertices plus up to \(1.2n\) extra
edges plus a pendant leaf; (ii) layered blocks of size \(1\)–\(3\) (within-layer
edges w.p. \(0.7\), between consecutive layers w.p. \(0.5\), plus a connecting chain)
plus a leaf at a middle layer; (iii) cycle plus short chords plus a pendant leaf;
\(n=12\)–\(20\). Filter: connected, \(\operatorname{rad}=5\),
\(\operatorname{diam}\in[6,8]\), \(\delta=1\), non-tree, every support
\(\operatorname{ecc}\le7\). (C) was tested exactly for every leaf pair
(tree on \(9\) vertices through the support in \(G-u\), by subset enumeration):
\(1500\) core graphs, \(1500\) leaf pairs, **0 failures**. In the first \(400\) of
those graphs, every centre (ecc \(=5\); \(2998\) centres) was tested for an induced
\(P_9\) through it (subset enumeration): **0 failures**. (The earlier
`tinsel_lemma_L.md` pool, of wider scope, had its only (C) failure and all
(A)/(B) failures at \(\operatorname{diam}=2r-1\); see §6.)

*Limitations.* Generators are limited (mostly one pendant leaf; \(r=5\) only for
A.2); A.1 covers \(r\le7\) by brute force (classification proof is analytic).
Nothing here is a proof for general \(r\) or all graphs in the core.
