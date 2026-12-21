Project A109905 — Wave 31 Agent 1: Small-prime $Q_{out}$ classification $(q\in\{7,11,13,17,19\})$ and parity-lattice resonance for $N=6t$

For odd prime $q$, $P_N(k)\equiv0\pmod q\iff k^2-Nk-1\equiv0\pmod q$, with discriminant $D=N^2+4$. Hence roots are $(N\pm\sqrt D)/2$ if $(D/q)=+1$, the double root $N/2$ if $D\equiv0$, and none if $(D/q)=-1$. I separate $Q_{in}=\{0\}$ below, although there $D\equiv4$, $(D/q)=+1$, and the roots are $\pm1$; thus $|Q_{in}|+|Q_{ram}|+|Q_{out}|+|inert|=q$ as disjoint classes.

1. Partition (roots $\{k_1,k_2\}$ listed in order of $Q_{out}$ classes):
- $q=7$: in$\{0\}$; ram$\varnothing$; out$\{2,5\}$; roots$\{4,5\},\{2,3\}$; inert$\{1,3,4,6\}$; $1+0+2+4=7$.
- $q=11$: in$\{0\}$; ram$\varnothing$; out$\{1,4,7,10\}$; roots$\{8,4\},\{9,6\},\{5,2\},\{7,3\}$; inert$\{2,3,5,6,8,9\}$; $1+0+4+6=11$.
- $q=13$: in$\{0\}$; ram$\{3,10\}$; out$\{5,6,7,8\}$; roots$\{11,7\},\{10,9\},\{4,3\},\{6,2\}$; inert$\{1,2,4,9,11,12\}$; $1+2+4+6=13$.
- $q=17$: in$\{0\}$; ram$\{8,9\}$; out$\{2,3,7,10,14,15\}$; roots$\{12,7\},\{14,6\},\{15,9\},\{8,2\},\{11,3\},\{10,5\}$; inert$\{1,4,5,6,11,12,13,16\}$; $1+2+6+8=17$.
- $q=19$: in$\{0\}$; ram$\varnothing$; out$\{1,4,8,9,10,11,15,18\}$; roots$\{5,15\},\{12,11\},\{17,10\},\{6,3\},\{16,13\},\{9,2\},\{8,7\},\{4,14\}$; inert$\{2,3,5,6,7,12,13,14,16,17\}$; $1+0+8+10=19$.

Ramified double roots: $q=13$, $N=3\to8$, $10\to5$; $q=17$, $N=8\to4$, $9\to13$. Ramification requires $(N/2)^2\equiv-1$, hence $-1$ is a quadratic residue and $q\equiv1\pmod4$; this explains ram$\varnothing$ for $7,11,19$.

2. Zero-root phenomenon and Vieta constraints

$P_N(0)=1$, so $k\equiv0$ is never a root modulo any $q$. More precisely, if distinct roots $k_1,k_2$ exist, then $k^2-Nk-1\equiv(k-k_1)(k-k_2)=k^2-(k_1+k_2)k+k_1k_2\pmod q$. Comparing coefficients in $\mathbb F_q$ gives $k_1+k_2\equiv N$ and $k_1k_2\equiv-1$. The product $-1\ne0$ re-proves that neither root is $0$; indeed a zero root would force product $0$. Equivalently, the constant term $-1$ is exactly $k_1k_2$; replacing it by $0$, or evaluating mistakenly at $k=0$, would create the illusory zero root that $P_N(0)=1$ rules out. In the ramified limit $k_1=k_2=r$, the same formulas give $2r\equiv N$ and $r^2\equiv-1$, so $r\ne0$ as well.

For $q=7$ and $N\equiv2$, $(k-1)^2\equiv2$, so $k-1\equiv\pm3$ and $\{k_1,k_2\}=\{4,5\}$; for $N\equiv-2$ it is $\{2,3\}$. Thus $N=30\equiv2\pmod7$, $k=12\equiv5$ indeed gives $P_{30}(12)=12\cdot18+1=217=7\cdot31$.

3. Restriction to $k=6j$ ($N=6t$)

For $q\ge7$, $\gcd(6,q)=1$, so $6$ is a unit modulo $q$ and $6j\equiv k_i\iff j\equiv6^{-1}k_i$. Multiplication by $6^{-1}$ permutes $\mathbb F_q$, hence the number of admissible $j$-classes modulo $q$ exactly equals the number of $k$-roots: $0$ inert, $1$ ramified, $2$ in $Q_{in}\cup Q_{out}$. Its $j$-density is therefore $0$, $1/q$, or $2/q$; no choice of $N\bmod q$ exceeds $2/q$, and the $6$-sublattice creates no resonance, only relabelling.

For fixed $N$, CRT modulo $77$ gives the exact $j$-period counts: $q=7$ covers $22/77$ when $N\equiv0,\pm2\pmod7$, else $0$; $q=11$ covers $14/77$ when $N\equiv0,\pm1,\pm4\pmod{11}$, else $0$ (neither prime ramifies). If both are root-bearing, inclusion–exclusion over $j\bmod77$ gives $22+14-4=32/77$; if exactly one is, the count is $22/77$ or $14/77$; if neither, $0$. Because the $j$-condition is periodic with period $77$ for fixed $N$, every complete block of $77$ consecutive $j$-values has exactly the count above, and any incomplete block changes the finite-$J$ ($j\le J$) proportion by $O(1/J)$.

Now let $N=30m$. Modulo $7$, $N\equiv2m$ is root-bearing iff $m\equiv0,\pm1$; modulo $11$, $N\equiv8m$ is root-bearing iff $m\in\{0,4,5,6,7\}$. Over one full period $(m,j)\in(\mathbb Z/77)^2$ there are $33$ $m$-classes with $q=7$ root-bearing ($33\cdot22=726$ pairs), $35$ with $q=11$ root-bearing ($35\cdot14=490$ pairs), and $15$ with both ($15\cdot4=60$ overlap), hence exactly $1{,}156/5{,}929$ pairs are covered by at least one prime and $4{,}773$ by neither. For the literal case $N=30$ ($m\equiv1$), $q=7$ is root-bearing and $q=11$ is inert, giving exactly $22/77$ of $j$-classes and asymptotic density $2/7$ as $J\to\infty$, with $O(1)$ discrepancy over a partial period. More generally, along any fixed residue class $m\bmod77$ the limiting $j$-density is the corresponding entry in $\{32,22,14,0\}/77$; averaging over $m$ gives the $1{,}156/5{,}929$ figure above, not a larger fixed-$N$ density.

Summary:
All five partitions sum to $q$, with ramification only at $13,17$ and root pairs exactly as listed.
Vieta gives $k_1+k_2\equiv N$, $k_1k_2\equiv-1$, so $0$ is never a root; for $q=7$, $N\equiv\pm2$ gives $\{4,5\}$ or $\{2,3\}$.
Passing to $k=6j$ merely permutes residue classes: each prime covers at most $2/q$ of the sublattice, with exact CRT counts $22/77$, $14/77$, or $32/77$ jointly—no resonance amplification.