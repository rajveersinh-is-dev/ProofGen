# A109905 Wave 16 Agent 4

## 1. Structural bound

For \(n\ge 1\), write
\[
n=2^a\prod_{p\in P}p^{e_p},\qquad P\subseteq\{3,5,7,11,\dots\},\quad e_p\ge1.
\]
Using \(\nu_2=1\) and \(\nu_p=2\) for odd \(p\),
\[
N_n=n\prod_{p\mid n}\left(1-\frac{\nu_p}{p}\right)
=\bigl(2^{a-1}\ \text{if }a\ge1\text{ else }1\bigr)
 \prod_{p\in P}p^{e_p-1}(p-2).
\]
Every factor is a positive integer.

Assume \(N_n\le 9\). Then each factor is at most \(9\). Hence for odd \(p\mid n\),
\[
p-2\le p^{e_p-1}(p-2)\le 9\implies p\le 11.
\]
Also
\[
a\ge1\implies 2^{a-1}\le9\implies a\le4,
\]
and
\[
p=3\implies 3^{e_3-1}\le9\implies e_3\le3,
\]
\[
p=5\implies 3\cdot5^{e_5-1}\le9\implies e_5\le1,
\]
\[
p=7\implies 5\cdot7^{e_7-1}\le9\implies e_7\le1,
\]
\[
p=11\implies 9\cdot11^{e_{11}-1}\le9\implies e_{11}\le1.
\]
Thus \(v_2(n)\le4,\ v_3(n)\le3,\ v_5(n)\le1,\ v_7(n)\le1,\ v_{11}(n)\le1\). The bound \(v_5\le1\) is stronger than the requested \(v_5\le2\).

## 2. Search bound and classification

Since \(\prod_{p\in P}(p-2)\le N_n\le9\), the possible odd supports are
\[
\varnothing,\{3\},\{5\},\{7\},\{11\},\{3,5\},\{3,7\},\{3,11\}.
\]
For \(a\ge1\),
\[
n=N_n\cdot 2\prod_{p\in P}\frac{p}{p-2},
\]
and for \(a=0\) the factor \(2\) is omitted. Checking these eight supports with \(N_n\le9\) gives maxima
\[
16,\ 54,\ 20,\ 14,\ 22,\ 90,\ 42,\ 66
\]
respectively. Therefore
\[
N_n\le9\implies n\le90.
\]
Since the deterministic verification for \(n\le20000\) already covers \(n\le90\), the complete set with \(|S(n)|\le4\) is exactly the displayed list. That list contains \(4+8+6+3+10=31\) integers; the numeral “33” is a miscount. The sets are:
\[
\begin{aligned}
|S|=0&:\{1,2,3,6\},\\
|S|=1&:\{4,5,9,10,12,15,18,30\},\\
|S|=2&:\{7,8,14,21,24,42\},\\
|S|=3&:\{20,36,60\},\\
|S|=4&:\{11,16,22,27,33,45,48,54,66,90\}.
\end{aligned}
\]

## 3. Zero positions

For \(|S(n)|=0\), the formula gives \(N_n=1\) when \(4\nmid n\), and no solution when \(4\mid n\). The solutions are \(n\in\{1,2,3,6\}\). Thus, strictly, \(|S(n)|\) has no zero inside \([1,4]\). The assertion about “zeros” must mean \(A109905(n)=0\). Among the 31 candidates, the only \(A109905\)-zeros are \(30\) and \(54\). Indeed,
\[
N_{30}=3,\quad |S(30)|=\frac{3-1}{2}=1,
\]
\[
N_{54}=9,\quad |S(54)|=\frac{9-1}{2}=4,
\]
while for the check points
\[
N_{60}=6,\quad |S(60)|=\frac{6-1+1}{2}=3,
\]
\[
N_{66}=9,\quad |S(66)|=\frac{9-1}{2}=4,
\]
\[
N_{90}=9,\quad |S(90)|=\frac{9-1}{2}=4.
\]
Thus every non-zero \(A109905\) candidate in the list has a survivor; a separate prime witness is unnecessary once the exact survivor count is positive.

## 4. Lean 4 implication

The exact statement is
```lean
theorem a109905_zero_outside_four (N : ℕ)
    (h : A109905 N = 0)
    (h' : N ∉ ({1, 6, 30, 54} : Finset ℕ)) :
    5 ≤ (S N).card := by
  sorry
```
Equivalently, using the survivor formula and parity,
\[
A109905(N)=0,\ N\notin\{1,6,30,54\}
\implies 10\le N_N.
\]

**Summary.** \(N_n\le9\) forces \(p\mid n\Rightarrow p\le11\), with \(v_2\le4,\ v_3\le3,\ v_5\le1,\ v_7\le1,\ v_{11}\le1\), hence \(n\le90\). The 31 listed integers are exactly the cases \(|S(n)|\le4\). The only remaining \(A109905\)-zeros outside \(\{1,6\}\) are \(30\) and \(54\), so every further zero has \(|S(N)|\ge5\).