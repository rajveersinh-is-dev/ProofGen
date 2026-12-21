**Programme B — Project A109905, Wave 30, Agent 2: Mod-8 / \(3\bmod 4\) Parity Obstructions on \(P_6\) Survivors When \(a(2m)=0\)**

Fix even \(N=2m\), \(1\le j\le m-1\), and \(P=P_{2m}(2j)\). Let \(n_r\) be the multiplicity of prime factors of \(P\) congruent to \(r\bmod 8\). Wave 29 A1 gives \(P\equiv1\pmod4\) always; hence \(n_3+n_7\) is even, since \(3\bmod4\) factors contribute \(-1\bmod4\) and \(1\bmod4\) factors contribute \(+1\). Modulo 8 this refines exactly: if \(m\) is odd, or if \(4\mid N\) and \(j\) is even, then \(P\equiv1\pmod8\), equivalently \(n_3\equiv n_5\equiv n_7\pmod2\); if \(4\mid N\) and \(j\) is odd, then \(P\equiv5\pmod8\), equivalently \(n_3+n_7\) is even while \(n_3+n_5\) is odd.

### 1. Patterns forced on \(H_6\) survivors

Wave 25–26 `P6-Brun-Richert` gives, for \(N=2m\ge N_0\), at least \(cN/(\log N)^2\) distinct rough survivors \(k=2j\in S(N)\), \(z=N^{1/22}\), with \(\Omega(P)\le6\). Passing to \(a(2m)=0\) changes no factorisation; it only says the outside primes did not remove these survivors. In the stated range \(\Omega(P)\in\{2,3,4,5,6\}\), parity forces \(n_3+n_7\in\{0,2,4,6\}\), \(n_3+n_7\le\Omega\). Thus \(\Omega=2\) allows \(0,2\); \(\Omega=3\) allows \(0,2\); \(\Omega=4\) allows \(0,2,4\); \(\Omega=5\) allows \(0,2,4\); \(\Omega=6\) allows \(0,2,4,6\). Mod-4 alone excludes no \(\Omega\).

Semiprime case: if \(\Omega=2\), \(P=q_1q_2\equiv1\pmod4\) forces \((q_1,q_2)\equiv(1,1)\) or \((3,3)\pmod4\); hence \(q_1\equiv q_2\pmod4\) always. If moreover \(P\equiv1\pmod8\), then \(q_1\equiv q_2\pmod8\), since \((\mathbf Z/8)^\times\) has exponent \(2\). If \(4\mid N\) and \(j\) is odd, then \(P\equiv5\pmod8\); equal residues mod 8 would multiply to a square \(\equiv1\pmod8\), impossible. Hence \(q_1,q_2\) are incongruent mod 8, necessarily \((1,5)\) or \((3,7)\pmod8\).

### 2. Splitting \(Q_{\mathrm{out}}^*\) into \(Q_1,Q_3\)

Let \(Q_{\mathrm{out}}^*=Q_{\mathrm{out}}\cap[z,N/2]=Q_1\sqcup Q_3\) by residue mod 4. A union bound is additive over primes, so splitting only rewrites \(\sum_{Q_{\mathrm{out}}^*}N_q\) as \(\sum_{Q_1}N_q+\sum_{Q_3}N_q\); parity creates no disjointness or cancellation, and knowing \(q\bmod4\) does not improve the counting term for \(q\mid P_{2m}(2j)\). Nor is \(q\equiv3\pmod4\) locally forbidden: if \(q\mid P\equiv1\pmod4\), the cofactor must carry odd total \(3\bmod4\) multiplicity, which is possible.

Brutal case \(Q_{\mathrm{out}}^*\subseteq\{q\equiv1\pmod4\}\): every covering prime contributes \(0\) to \(n_3+n_7\), so parity is satisfied identically at covering-prime level; the cofactor may contribute \(0,2,4,\dots\). This is fully parity-compatible. \(Q_3\) may be empty, and no lower bound on \(|Q_3|\) or \(\sum_{Q_1}1/q\) follows from congruences.

Case \(Q_{\mathrm{out}}^*\subseteq\{q\equiv3\pmod4\}\): only under the extra assumption that *all* prime factors of \(P\), with multiplicity, lie in \(Q_{\mathrm{out}}^*\) does \(n_3+n_7=\Omega\) force \(\Omega\in\{2,4,6\}\), excluding \(3,5\) in that idealised subcase. But \(\Omega=2\) still works: \(q_1,q_2\equiv3\pmod4\) multiply to \(1\bmod4\) (types \(3,7\bmod8\) if \(P\equiv5\bmod8\)). Without that assumption, \(\Omega=3,5\) survive: two \(3\bmod4\) factors plus one \(1\bmod4\) factor give \(\Omega=3\), \(n_3+n_7=2\); four plus one give \(\Omega=5\), \(n_3+n_7=4\). One distinct \(q\in Q_3\) may repeat with multiplicity \(2\), or pair with another \(3\bmod4\) factor outside the covering set. Hence no covering obstruction and no forced \(\sum_{Q_3}1/q\) lower bound; coverage may be \(Q_1\)-only, \(Q_3\)-only on even-\(\Omega\) patterns, or mixed.

### 3. Two-sided conclusion

Mod-4/mod-8 congruences impose exact, two-sided local rules on residue multisets of individual \(P_{2m}(2j)\): unpaired \(3\bmod4\) multiplicity is forbidden, paired multiplicity is allowed, with the mod-8 refinements above. They do not force \(Q_{\mathrm{out}}^*\cap Q_3\) nonempty, do not give \(|Q_3|\ge1\), and do not bound either \(\sum_{Q_1}1/q\) or \(\sum_{Q_3}1/q\) away from union-bound thresholds; both one-sided extremes are parity-compatible. Therefore parity alone gives zero unconditional lower bound on \(|Q_3|\) and zero global obstruction to \(a(2m)=0\); any obstruction must be quantitative sieve covering, not congruence.

Summary: congruences force even \(n_3+n_7\) and rigid semiprime patterns, but exclude no \(\Omega\in\{2,3,4,5,6\}\).
Splitting \(Q_{\mathrm{out}}^*\) into \(Q_1,Q_3\) adds no union-bound strength; \(Q_3\) may be empty, and all-\(3\bmod4\) covering still permits \(\Omega=2,4,6\).
Thus parity gives no unconditional \(|Q_3|\) lower bound and no obstruction to \(a(2m)=0\); only quantitative sieve covering could.