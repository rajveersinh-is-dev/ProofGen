## A109905 Wave 21 Agent 4 report

### 1. Fundamental unit check

Let \(D=N^2+4\), \(O_N=\mathbb Z[\omega_N]\), \(\omega_N=\frac{N+\sqrt D}{2}\). Then \(\omega_N^2-N\omega_N-1=0\), so \(\omega_N\omega_N'=-1\), \(N_{K/\mathbb Q}(\omega_N)=-1\), and \(\omega_N>1\) for \(N\ge 1\).

Every unit \(>1\) of \(O_N\) is \(\varepsilon=\frac{u+v\sqrt D}{2}\) with \(u,v\in\mathbb Z\), \(u>0\), \(v\ge 1\), and \(u^2-Dv^2=\pm4\). Hence \(u^2\ge Dv^2-4\), so
\[
\varepsilon\ \ge\ \frac{\sqrt{Dv^2-4}+v\sqrt D}{2}.
\]
For \(v=1\) this equals \(\frac{N+\sqrt D}{2}=\omega_N\), because \(D-4=N^2\). For \(v\ge2\) it is at least \(\sqrt{D-1}+\sqrt D>\omega_N\). The rival norm \(+1\) equation at \(v=1\) is \(u^2=D+4=N^2+8\), unsolvable for \(N\ge2\) (it lies strictly between \(N^2\) and \((N+1)^2\) once \(N\ge4\); \(N=2,3\) give \(12,17\)), while \(N=1\) gives \(\frac{3+\sqrt5}{2}=\varphi^2>\varphi=\omega_1\). Therefore \(\omega_N\) is the least unit \(>1\), hence **fundamental in \(O_N\) for all \(N\ge1\)**.

However, \(O_N\) need not be maximal, and \(\omega_N\) can be a proper power of \(\varepsilon_K\). For \(N=4\), \(D=20=4\cdot5\), \(O_4=\mathbb Z[\sqrt5]\), and \(\omega_4=2+\sqrt5=\varphi^3\). Examples: \(N=1\), \(D=5\), \(\omega_1=\varphi\); \(N=2\), \(D=8\), \(\omega_2=1+\sqrt2\); \(N=6\), \(D=40\), \(\omega_6=3+\sqrt{10}=\varepsilon_K\).

### 2. Narrow class group and 2-rank

Since \(\omega_N\) has norm \(-1\), every ideal class contains an ideal of positive norm, so the narrow and ordinary class groups coincide: \(Cl^+(O_N)=Cl(O_N)\).

Genus theory gives the bound
\[
\operatorname{rk}_2 Cl(O_N)\ \le\ \omega(D_N)-1,
\]
with equality when \(D_N\) is a fundamental discriminant, i.e. when \(O_N=O_K\). It is **not** equality in general. For \(N=4\), \(\omega(20)-1=1\), yet \(O_4=\mathbb Z[\sqrt5]\) has class number \(1\), so \(\operatorname{rk}_2=0\). Thus the exact value \(\omega(D_N)-1\) holds for the maximal order, not for every \(O_N\). Parity matters: for odd \(N\), \(D_N\) is odd; for even \(N\), \(2\mid D_N\) and \(D_N/4=(N/2)^2+1\).

### 3. Consequence for \(a(N)=0\)

We have \(P_N(k)=-\operatorname{Norm}(k-\omega_N)=k(N-k)+1\). So \(a(N)=0\) means \(k(N-k)+1\) is composite for every \(1\le k\le\lfloor N/2\rfloor\).

If \(p=P_N(k)\) is prime, then \((k-\omega_N)(k-\omega_N')=-p\), so \((k-\omega_N)\) is a prime ideal of norm \(p\); it is principal exactly when its class in \(Cl(O_N)\) is trivial. Hence \(a(N)>0\) requires some \(k\) in range for which \(p\) is prime **and** \([(k-\omega_N)]=1\).

Genus theory constrains only the second condition: it identifies 2-torsion and genera, certifying that certain \(k\) yield non-principal ideals, while \(h(D_N)\) counts the classes. It cannot force a principal prime ideal among the short range \(1\le k\le N/2\), nor derive a contradiction from \(a(N)=0\): a principal class may have only composite-norm elements at those \(k\). Covering congruences (choosing \(N\) so each \(k(N-k)+1\) is divisible by a small prime) construct \(a(N)=0\), but that is combinatorial, not genus-theoretic. Conversely \(h(D_N)=1\) does not imply \(a(N)>0\). So genus theory alone can neither force a prime nor refute \(a(N)=0\).

### Summary

- \(\omega_N\) is the fundamental unit of \(O_N\) for every \(N\ge1\), but may be a power of \(\varepsilon_K\) when \(O_N\subsetneq O_K\) (\(N=4\): \(\varphi^3\)).
- Norm \(-1\) gives \(Cl^+=Cl\); \(\operatorname{rk}_2=\omega(D_N)-1\) only for maximal \(O_N\), with \(\operatorname{rk}_2\le\omega(D_N)-1\) generally (\(N=4\): \(0\)).
- \(a(N)=0\) concerns composite values \(k(N-k)+1\); genus theory limits principal-prime possibilities but cannot decide it.