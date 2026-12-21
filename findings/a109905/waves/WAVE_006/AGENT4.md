# A109905 Wave 6 Agent 4
## Smooth/primorial survivor bounds

**Notation.** Fix \(n\ge 2\) and \(P_n(k)=k(n-k)+1\). Let
\(S(n)=\{k\in[1,\lfloor n/2\rfloor]: \forall p\mid n,\ p\nmid P_n(k)\}\) and let
\(N_n=\#\{k\in[0,n-1]: \forall p\mid n,\ p\nmid P_n(k)\}\).

**Correction up front.** Two statements in the brief are not literally correct: the sign in §2 and the zero-list in §3 (\(n=4\) does *not* give \(|S|=0\)). Both are fixed below.

## 1. The CRT count

For \(p\mid n\), \(P_n(k)\equiv 1-k^2=(1-k)(1+k)\pmod p\). Hence \(p\mid P_n(k)\iff k\equiv\pm1\pmod p\).

- \(p\) odd: two forbidden residues, so \(p-2\) allowed residues per block of \(p\), giving \((p-2)p^{e-1}\) for \(p^e\Vert n\).
- \(p=2\): \(\pm1\) coincide modulo 2, so one allowed residue per block of 2, giving \(2^{e-1}\).

Chinese remaindering yields
\[
N_n=\prod_{p^e\Vert n,\ p=2}2^{e-1}\prod_{p^e\Vert n,\ p\text{ odd}}(p-2)p^{e-1}.
\]
Checks: \(N_6=1\cdot1=1\); \(N_{30}=1\cdot1\cdot3=3\); \(N_{54}=1\cdot9=9\); \(N_{210}=1\cdot1\cdot3\cdot5=15\); \(N_{2310}=1\cdot1\cdot3\cdot5\cdot9=135\). All match.

## 2. The exact bound on \(|S(n)|\)

\(k=0\) always survives (\(P_n(0)=1\)), and \(k\mapsto n-k\) is an involution with \(P_n(n-k)=P_n(k)\). For even \(n\) the point \(n/2\) is fixed and \(P_n(n/2)=n^2/4+1\) survives iff \(4\mid n\) (if \(4\mid n\) it is odd and \(\equiv1\) mod every odd \(p\mid n\); if \(n\equiv2\bmod4\) it is even). Pairs \(\{k,n-k\}\) contribute one element to \([1,\lfloor n/2\rfloor]\). Therefore
\[
N_n=1+2|S(n)|-\mathbf 1_{4\mid n},
\qquad\text{i.e.}\qquad
\boxed{|S(n)|=\tfrac12\bigl(N_n-1+\mathbf 1_{4\mid n}\bigr).}
\]
The brief's formula with “\(-\)” coincides with this exactly when \(n/2\) is eliminated, which holds for all five test values (\(6,30,54,210,2310\equiv2\bmod4\)): \(0,1,4,7,67\). It fails at \(n=12\): \(N_{12}=2\), \(\mathbf 1_{4\mid12}=1\), so \(|S(12)|=1\) (namely \(S(12)=\{6\}\)), while the minus formula gives \(0\).

## 3. Zeros and the lower bound

- \(n\) odd: \(N_n=n\prod_{p\mid n}(1-2/p)\), which equals \(1\) iff \(n=3\).
- \(n\equiv2\bmod4\): \(|S(n)|=(N_n-1)/2\), zero iff \(n=6\).
- \(4\mid n\): \(|S(n)|=N_n/2\ge1\) since \(N_n\ge2\).
- \(n=2\): \(S(2)=\varnothing\).

So the exact zero set is \(\{1,2,3,6\}\) (with \(S(1)\) empty by convention); \(n=4\) gives \(S=\{2\}\) and \(n=5\) gives \(S=\{2\}\).

For the asymptotic: for odd \(n\), \(N_n=n\prod_{p\mid n}(1-2/p)\); for even \(n\), \(N_n=(n/2)\prod_{p\mid n,\ p\text{ odd}}(1-2/p)\). Since \(1-2/p\ge(1-1/p)^2\) and Mertens' theorem gives \(\prod_{p\mid n}(1-1/p)\gg1/\log\log n\),
\[
|S(n)|\ \gg\ \frac{n}{(\log\log n)^2},
\]
which is \(\ge1\) for every \(n>6\).

## 4. Programme B question

The mean value of \(\prod_{p\mid n}(1-2/p)\) is a positive constant (local factors \(1+\frac{p-2}{p(p-1)}\)), so \(|S(n)|\) is typically a positive fraction of \(n\). The ratio is minimal only for primorial-type \(n\), where it reaches the Mertens scale \((\log\log n)^{-2}\). No structured family can do better: the ratio is pinned between \(c/(\log\log n)^2\) and \(1/2\).

Hence any covering of \(S(n)\) by \(Q_{\mathrm{ram}}\cup Q_{\mathrm{out}}\) must absorb almost-linearly many points at CRT density \(2^{-r}\); the only slack is the double-log factor, so there is no anomalous sub-linear regime to exploit. This is a heuristic reading of the parameters, not a verified proof.

---
**Summary.** The CRT survivor count is exactly \(\prod 2^{e-1}\prod(p-2)p^{e-1}\), verified \(1,3,9,15,135\).
\(|S(n)|=\tfrac12(N_n-1+\mathbf 1_{4\mid n})\), giving \(0,1,4,7,67\) on the test cases, and the zero set is \(\{1,2,3,6\}\), not \(\{1,2,4,6\}\).
Unconditionally \(|S(n)|\gg n/(\log\log n)^2\), attained by primorials, so no family yields an anomalous ratio for Programme B.