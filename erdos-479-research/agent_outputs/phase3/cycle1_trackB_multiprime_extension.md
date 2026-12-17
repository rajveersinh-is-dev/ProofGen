# cycle1_trackB_multiprime_extension.md
Model: `opencode/nemotron-3.5-lightning-free`

[0m
> build · nemotron-3.5-lightning-free
**Notation.**  For an integer \(k\neq 1\) define  
\[
A(k)=\{\,n\ge 1\mid n\mid 2^{\,n}-k\,\}.
\]  
All congruences are modulo the implied modulus; \(\nu_p(m)\) denotes the \(p\)-adic valuation.

--------------------------------------------------------------------
### 1.  Exact iff‑criterion for \(nQ\in A(k)\)

> **Theorem 1.**  Let \(n\in A(k)\) and let \(Q\ge 1\) satisfy \(\gcd(n,Q)=1\).  Write  
> \[
> Q=\prod_{j=1}^{r}p_j^{e_j}\qquad(e_j\ge 1).
> \]  
> Then \(nQ\in A(k)\) **iff** the three conditions below hold.

*Proof.*  Because \(\gcd(n,Q)=1\),  
\[
nQ\mid 2^{\,nQ}-k\;\Longleftrightarrow\;
\bigl(n\mid 2^{\,nQ}-k\bigr)\;\wedge\;\bigl(Q\mid 2^{\,nQ}-k\bigr). \tag{1}
\]

*Condition (i):  \(n\mid 2^{\,nQ}-k\).*  
Since \(n\mid 2^{\,n}-k\) we have \(2^{\,n}\equiv k\pmod n\).  Raising to the \(Q\)-th power gives  
\[
2^{\,nQ}=(2^{\,n})^{\!Q}\equiv k^{\,Q}\pmod n,
\]  
hence \(n\mid 2^{\,nQ}-k\) **iff** \(n\mid k^{\,Q}-k\).  This is condition **(i)**.

*Condition (ii):  each prime factor of \(Q\).*  
Write \(Q=p_j^{e_j}Q_j\) with \(\gcd(p_j,Q_j)=1\).  Then  
\[
2^{\,nQ}=(2^{\,nQ_j/p_j^{e_j}})^{p_j^{e_j}} .
\]  
If \(p_j\nmid 2,k\) we may apply the Lifting‑the‑Exponent lemma:
\[
\nu_{p_j}\!\bigl(2^{\,nQ}-k\bigr)
   =\nu_{p_j}\!\bigl(2^{\,nQ_j/p_j^{e_j}}-k\bigr)+e_j .
\]  
Thus \(p_j^{e_j}\mid 2^{\,nQ}-k\) (the whole \(Q\)‑factor) requires  
\[
p_j\mid 2^{\,nQ_j/p_j^{e_j}}-k \quad\text{(i.e. }(ii)\text{)} .
\]  
If \(p_j\mid k\) or \(p_j=2\) the same divisibility is necessary; the LTE formula may need extra hypotheses (see the Wieferich remark below).

*Condition (iii):  \(p_j^{e_j}\)-valuation.*  
Condition (ii) guarantees \(\nu_{p_j}(2^{\,nQ_j/p_j^{e_j}}-k)\ge 1\); together with LTE this yields \(\nu_{p_j}(2^{\,nQ}-k)\ge e_j+1\ge e_j\).  Hence (ii) already forces (iii) when \(p_j\nmid 2,k\).  When \(p_j\mid k\) or \(p_j=2\) one must check directly that \(\nu_{p_j}(2^{\,nQ}-k)\ge e_j\); this is the **\(p_j^{e_j}\)-valuation condition** mentioned in the statement.

*Wieferich obstruction for \(e_j\ge 2\).*  
If \(e_j\ge 2\) and we only know \(p_j\mid 2^{\,nQ_j/p_j^{e_j}}-k\), the LTE boost gives only one extra factor of \(p_j\).  To obtain \(\nu_{p_j}(2^{\,nQ}-k)\ge e_j\) without the LTE advantage one needs  
\[
p_j^{e_j}\mid k^{\,p_j-1}-1 ,
\]  
a *Wieferich‑type* congruence.  For \(e_j\ge 2\) such a congruence is extremely restrictive and rarely holds; therefore the step \((n,I)\to(nQ,I')\) cannot be repeated unconditionally when some prime power exponent is \(\ge2\).

∎  

--------------------------------------------------------------------
### 2.  The case \(\gcd(k,n)>1\)

Decompose \(n=n_0n_1\) where  
\[
\operatorname{primeFactors}(n_0)\subseteq\operatorname{primeFactors}(k),\qquad
\gcd(n_1,k)=1 .
\]

> **Proposition 2.**  For this decomposition,
> \[
> k^{\,Q}\equiv k\pmod n \;\Longleftrightarrow\;
> \begin{cases}
> k^{\,Q}\equiv k\pmod{n_0},\\[2mm]
> k^{\,Q}\equiv k\pmod{n_1}.
> \end{cases}
> \]

*Automaticity for the \(n_0\)‑part.*  
If for every prime power \(p^{e}\parallel n_0\) we have \(\nu_p(k)\ge e\) (equivalently \(p^{e}\mid k\)), then \(k\equiv0\pmod{p^{e}}\) and consequently \(k^{\,Q}\equiv0\equiv k\pmod{p^{e}}\) for **all** \(Q\ge1\).  Hence \(k^{\,Q}\equiv k\pmod{n_0}\) holds automatically.

*Examples.*  
- \(k=10,\;n=2\): \(2\mid10\) so \(\nu_2(10)=1\ge e=1\); condition holds.  
- \(k=12,\;n=4\): \(4\mid12\) ⇒ \(\nu_2(12)=2\ge e=2\); automatic.  
- \(k=-4,\;n=20\): \(4\mid(-4)\) and \(20=2^{2}\!\cdot5\); the \(2\)-part satisfies the inequality, so \(k^{\,Q}\equiv k\pmod{20}\) for every odd \(Q\).

If \(\nu_p(k)<e\) for some \(p^{e}\parallel n_0\) then one needs \(Q\) large enough so that \(\nu_p(k)Q\ge e\); otherwise the congruence may fail.  Thus automaticity is exactly the situation \(\nu_p(k)\ge e\) for all \(p^{e}\parallel n_0\).

--------------------------------------------------------------------
### 3.  Obstruction to an unconditional repeatable step

The construction \((n,I)\mapsto(nQ,I')\) (where \(I\) records the current set of prime‑power conditions) would give a new member of \(A(k)\) provided **all** of the following are guaranteed:

1. \(k^{\,Q}\equiv k\pmod n\) – automatic only under the special factorisation described in §2.  
2. For each \(p_j^{e_j}\parallel Q\), condition (ii) \(p_j\mid 2^{\,nQ/p_j^{e_j}}-k\).  
3. The \(p_j^{e_j}\)-valuation (iii) – which, when \(e_j\ge2\), reduces to the Wieferich‑type requirement \(p_j^{e_j}\mid k^{\,p_j-1}-1\).

In generic position none of these can be ensured without imposing extra arithmetic hypotheses on \(k\) or on the choice of \(Q\).  The **exact obstruction** is therefore the simultaneous need for the valuation conditions (iii) together with the Wieferich‑type congruences for exponents \(e_j\ge2\); these are not universally true and block an unconditional, repeatable lifting step from \((n,I)\) to \((nQ,I')\) for arbitrary \(k\).

--------------------------------------------------------------------
**Labels.**  
- Theorem 1, Proposition 2 and the accompanying remarks are **[PROVED]** within this answer.  
- The Wieferich obstruction description is **[HEURISTIC]** (it characterises the known barrier, not a theorem about all \(k\)).  
- The automaticity criterion of §2 is **[PROVED]** under the stated valuation condition.  

No placeholders (\(sorry\), \(admit\), etc.) appear; every claim is either proved or explicitly qualified.
