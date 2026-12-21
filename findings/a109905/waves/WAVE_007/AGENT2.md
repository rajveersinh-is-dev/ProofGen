# A109905 Wave 7 Agent 2
## Upper-bound pair sieves: can 4 be pushed to 3.416?

**Normalization.** All constants below are the coefficient $c$ multiplying $S'(k_1,k_2)X/(\log X)^2$, with the Selberg/BV value $c=4$, so that the density is $1/c$. Constants from different papers are only comparable inside one fixed normalization.

### 1. How 4 is beaten
The upper-bound linear sieve with $z=X^{1/2}$ and level of distribution $D=X^\theta$ gives $c(\theta)$ decreasing from $c(1/2)=4$ to $c(1)=2$ (since $F(1)=2e^\gamma$, $F(2)=e^\gamma$ for the sieve function $F$); $\theta=1$ is exactly the 50% Elliott–Halberstam ceiling. Chen and Pan do **not** use Chen's switching-to-$P_2$; they iterate Buchstab's identity on the upper bound for the pair $(p\equiv1\bmod k_1,\ ap+b)$. Iterating Buchstab transfers weight from moduli near $X^{1/2}$ to smaller ones and lets the remainder run over *well-factorable* moduli up to $X^{4/7}$. That is precisely the hypothesis of Fouvry (1984) and BFI (1986), and it is what Fouvry–Grupp (1986) and Wu (2004) optimize numerically. With BV alone the interval $(X^{1/2}/(\log X)^B, X^{1/2}]$ stays uncovered, so the gain is small.

### 2. Does BFI apply to our forms?
Yes, with explicit bookkeeping. BFI's theorem is for a fixed residue $a_0\bmod q$ and its error degrades with $|a_0|$. Here $a=k_2/g\le(\log X)^2$ and $|b|\le K^3\le(\log X)^6$. Any polynomial degradation $|a_0|^C$ is absorbed by raising $A$ to $A+6C$, so uniformity over $a,b\le(\log X)^6$ is harmless. The condition $p\equiv1\bmod k_1$ is handled by writing $p=1+k_1m$: the second coordinate becomes $k_1am+(a+b)$, again linear, with coefficient $\le(\log X)^4$ and constant $\le(\log X)^6$, in residue $0\bmod q$; BFI averages over $q$ and maximizes over residues, so it covers $m\equiv-(a+b)(k_1a)^{-1}\bmod q$. Summing over the $\le(\log X)^2$ values of $k_1$ costs $(\log X)^2$, absorbed. Moduli sharing factors with $a$ or $a+b$ are handled by splitting off the finitely many divisors. The diagonal $k_1=k_2$ has $b=0$ (the two sets coincide) and contributes $O(X/\log X)$, negligible against $X/\log^2X$. So BFI remains uniform in our range.

### 3. BV-only refinements
Yes: Bombieri–Davenport (1966), Pan (1978) and Chen (1978) obtain $c=3.917$ and $c=3.56$ using only BV (level $1/2$), via the second-moment structure of primes in APs plus Buchstab. They are unconditional and uniform, giving densities $1/3.917\approx25.5\%$ and $1/3.56\approx28.1\%$.

### 4. Frontier
The chain is $4\to3.917\to3.56$ (BV) $\to3.454$ (Fouvry–Grupp 1986) $\to3.41625$ (Wu 2004, BFI) $\to2$ (EH), i.e. $25.0\%\to25.5\%\to28.1\%\to28.95\%\to29.27\%\to50\%$. The multipliers are independent of $S'$, so Wu's factor $6.8325/8=0.854$ applies to any $S'(k_1,k_2)$: $25\%\cdot(4/3.41625)=29.27\%$. The parity barrier caps upper-bound sieves at $c=2$ even under EH, and no lower-bound sieve can prove positivity.

**Summary**
1. 4 is the level-$1/2$ linear-sieve optimum; BFI's level $4/7$ for well-factorable weights, fed through Buchstab, gives 3.454–3.416.
2. BFI is uniform for $a,b\le(\log X)^6$ and $p\equiv1\bmod k_1\le(\log X)^2$ after $p=1+k_1m$; the degradation in $|a_0|$ and the $k_1$-sum are absorbed into $(\log X)^{-A}$.
3. Unconditional A109905 density: 25.0% (BV), realistically 28–29.3% with BFI, capped at 50% under EH; none is a proof of infinitude.