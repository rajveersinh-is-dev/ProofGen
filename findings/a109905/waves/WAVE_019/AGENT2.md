# Project A109905 Wave 19 Agent 2  
## Exact Survivor & Covering-Budget Analysis at \(N=P_{10}\#=6{,}469{,}693{,}230\) (Primorial Horn I-bis)

**Setting.** \(Q_{\mathrm{in}}=\{2,3,5,7,11,13,17,19,23,29\}\), \(|Q_{\mathrm{in}}|=10\), and
\[
N=P_{10}\#=2\cdot3\cdots29=6{,}469{,}693{,}230,\qquad P_9\#=223{,}092{,}870<10^9<N.
\]
Also \(v_2(N)=1\), so \(4\nmid N\).

### 1. Exact \(|S(N)|\)

\[
N_N=\prod_{3\le p\le29}(p-2)=1\cdot3\cdot5\cdot9\cdot11\cdot15\cdot17\cdot21\cdot27
=214{,}708{,}725 .
\]
Since \(4\nmid N\), the parity collapse is the stated one:
\[
|S(N)|=\frac{N_N-1}{2}=107{,}354{,}362 .
\]
Exact fraction:
\[
\frac{|S(N)|}{N}=\frac{107{,}354{,}362}{6{,}469{,}693{,}230}
=\frac{53{,}677{,}181}{3{,}234{,}846{,}615}
=0.0165934\ldots
\]
Note \(|S(N)|\approx1.0735\times10^8\); the quantity \(\approx2.147\times10^8\) is \(N_N\), before halving.

### 2. Exact \(Q_{\mathrm{ram}}\) upper bound

\[
N^2+4=41{,}856{,}930{,}490{,}307{,}832{,}904\approx4.1857\times10^{19}.
\]
If an odd prime \(q\mid N^2+4\), then \(q\nmid N\) (else \(q\mid4\)), and
\((N\cdot2^{-1})^2\equiv-1\pmod q\), hence \(q\equiv1\pmod4\); also \(q\ge31\). Thus every \(q\in Q_{\mathrm{ram}}\) is \(q\ge31\), \(q\equiv1\pmod4\).

The ten smallest admissible primes multiply to
\[
37\cdot41\cdot53\cdot61\cdot73\cdot89\cdot97\cdot101\cdot109\cdot113
=3{,}845{,}051{,}860{,}596{,}715{,}933\le N^2+4 .
\]
Including the next one, \(137\), gives
\[
3{,}845{,}051{,}860{,}596{,}715{,}933\cdot137
=526{,}772{,}104{,}901{,}750{,}082{,}821\gg N^2+4 .
\]
Therefore \(\boxed{|Q_{\mathrm{ram}}|\le10}\).

### 3. Exact \(Q_{\mathrm{out}}\) burden

For an actual \(Q_{\mathrm{ram}}\), the exact count left after CRT sieving by \(Q_{\mathrm{ram}}\) is
\[
|S(N)|\prod_{q\in Q_{\mathrm{ram}}}\left(1-\frac1q\right).
\]
The extremal value is attained by the ten smallest admissible primes:
\[
\prod_{q\in Q_{\mathrm{ram}}}\left(1-\frac1q\right)\ge0.8597
\]
(logarithm \(=-0.15117\ldots\)). Hence \(Q_{\mathrm{out}}\) must cover between
\[
107{,}354{,}362\cdot0.8597\approx92{,}292{,}000\;(9.229\times10^7)
\]
and \(|S(N)|=107{,}354{,}362\). These are exact conditional statements; the actual number depends on the unknown \(Q_{\mathrm{ram}}\).

### 4. Mertens comparison

\[
\sum_{31\le q\le N/2}\frac1q
\approx\ln\ln(3{,}234{,}846{,}615)-\ln\ln31
=3.0869-1.2337=1.8532 .
\]
Half the primes are split, so \(\sum_{\chi_D(q)=+1}1/q\approx0.9266\), and
\[
\prod_{\substack{31\le q\le N/2\\ \chi_D(q)=+1}}\left(1-\frac2q\right)
\approx e^{-1.8532}=0.1567 .
\]
Combining with \(Q_{\mathrm{ram}}\):
\[
\#\text{expected uncovered}
\approx1.0735\times10^8\cdot0.8597\cdot0.1567
\approx1.45\times10^7 .
\]
Without the \(Q_{\mathrm{ram}}\) factor it is \(\approx1.68\times10^7\). This is heuristic (uniformity, independence, Mertens, half-split), not a rigorous bound.

### Summary

1. **Exact:** \(|S(N)|=107{,}354{,}362\), \(|S(N)|/N=0.0165934\ldots\), and \(|Q_{\mathrm{ram}}|\le10\).
2. **Exact conditional:** \(Q_{\mathrm{out}}\) must cover between \(9.229\times10^7\) and \(1.0735\times10^8\) residues.
3. **Heuristic:** even after all split primes \(q\le N/2\), about \(1.45\times10^7\) survivors remain expected, so the covering budget is far from exhausting \(S(N)\).