# A109905 Wave 10 Agent 4 — Entropy obstruction for Programme B

**Setup.** Fix a zero \(N>10^9\), the minimal covering set \(Q=Q_{\mathrm{in}}\cup Q_{\mathrm{ram}}\cup Q_{\mathrm{out}}\), \(S(N)\subset[1,N]\), \(M=|S(N)|\). For \(q\in Q_{\mathrm{out}}\), \(P_N(k)\equiv 0\pmod q\) has at most 2 roots.

## 1. Exact density of any CRT covering (rigorous core)

**Lemma (exact product).** For \(Y\ge 2\),
\[
\prod_{q\le Y,\, q\ \mathrm{odd}}\Bigl(1-\tfrac2q\Bigr)=C\,e^{-2\gamma}\,(\log Y)^{-2}\,(1+o(1)),\qquad C=\prod_{q\ \mathrm{odd}}\Bigl(1-\tfrac1{(q-1)^2}\Bigr).
\]
Indeed \((1-2/q)=(1-1/q)^2\bigl(1-(q-1)^{-2}\bigr)\); the second product converges, the first gives Mertens.

With \(Y=N/2+1\) this is \(\asymp(\log N)^{-2}\), so
\[
M\cdot\prod_{q\in Q_{\mathrm{out}}}\bigl(1-\tfrac2q\bigr)\ \gg\ \frac{N}{(\log N)^2(\log\log N)^2}\ \to\infty .
\]
Hence the expected number of uncovered \(k\in S(N)\) stays \(\gg1\): **density alone can never cover \(S(N)\)**, whatever \(Q_{\mathrm{out}}\subset\{q\le N/2+1\}\).

## 2. Character refinement and the single-\(k\) Poisson model

\(\sum_{q\le N/2}2/q=2\log\log N+O(1)\); with \(\chi_D(q)=+1\) on half the primes (PNT in AP, summed error \(o(\log\log N)\)),
\[
\mu=\sum_{q\in Q_{\mathrm{out}}}2/q\le \log\log N+O(1).
\]
Poisson with mean \(\mu\) gives \(\Pr(k\text{ uncovered})\approx e^{-\mu}=(\log N)^{-1}\), hence
\[
(\log N)^{-M}=\exp(-M\log\log N)=\exp\!\Bigl(-\frac{N}{\log\log N}\Bigr),\qquad M\asymp\frac{N}{(\log\log N)^2}.
\]
The chain in the brief is arithmetically off here: \((\log N)^{-1}\) raised to \(M\) is \(\exp(-N/\log\log N)\), not \(\exp(-N/(\log N(\log\log N)^2))\); the latter needs per-\(k\) cost \(\log N\), i.e. all primes killing two classes (the union-bound regime of §1).

## 3. Why Wave 7 gives \(\exp(-N/(4\log N))\)

- **No separate \((\log\log N)^2\) discrepancy.** It is already spent: \(M\)'s \((\log\log N)^{-2}\) cancels one \(\log\log N\) from \(\mu\), leaving \(N/\log\log N\). The gap to Wave 7 is the factor \(4\log N/\log\log N\) in the exponent, not a \((\log\log N)^2\).
- **Independence is the culprit.** The uncovered set is a union of residue classes shared by all \(k\). The product \(\prod(1-2/q)\) computes \(\mathbb E X\), not \(\Pr(X=0)\); with \(\mathbb E X\gg1\), a zero needs a large-deviation of the surviving-class count, of size \(N/\log N\), not \(M\) independent marginals.
- **Primes dividing \(N\).** \(\sum_{q\mid N}2/q\le 2\log\log\log N+O(1)\): these shift the exponent by \(O(\log\log\log N)\) and cannot supply a \((\log\log N)^2\) correction.

## Summary

- Exact Mertens product \(\asymp(\log N)^{-2}\) proves no CRT density covers \(S(N)\): Programme B needs a genuine large-deviation event, not a covering.
- The half-prime character refinement gives mean \(\log\log N\) and Poisson estimate \(\exp(-N/\log\log N)\); the brief's intermediate expression double-counts the \((\log\log N)^2\).
- Wave 7's \(\exp(-N/(4\log N))\) differs by \(4\log N/\log\log N\) in the exponent, attributable to \(k\)-correlations, not to \(p\mid N\).