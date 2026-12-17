Scope: assume $A(c)=\{t\in\mathbb N:(t:\mathbb Z)\mid2^t-c\}$; [PROVED]=true/repaired below, [REFUTED]=false as stated, [OPEN]=undefined/unproved from prompt.
1. `exact_power_transfer_mem_A_iff` **[REFUTED as stated]**: missing $t\ge1$; $t=0,c=1,m=2$ gives $0\in A(1)\cap A(1^2)$ but RHS requires Even $1$.
With $t\ge1$ **[PROVED]**: necessity mod odd $p\mid m$ and parity for $2\mid m$; sufficiency by odd-$p$ LTE, separate 2-adic case, and $2^t=c$ zero case; specify $p:\mathbb N$ prime and $p\nmid c$ for unit.
2a. `card_A_gt_one_ge_omega_two_sub` **[PROVED] as existence; [REFUTED] as literal `.ncard ≥` if $A(k)$ infinite** (infinite `ncard=0` in Mathlib).
For $2-k\ne0$, distinct primes $p\mid2-k$ lie in $A(k)$ by Fermat, giving $\omega(|2-k|)$ elements; use $\exists a,b\in A(k),a\ne b,a,b>1$ or add finiteness. Exclude $k=2$; $k=1,3$ have $\omega=0$.
2b. `exists_two_gt_one_mem_A_of_not_prime_power` **[PROVED] pointwise** if $k\ne2$, $|2-k|\ne1$, $\neg$IsPrimePow$|2-k|$ (i.e. $\omega\ge2$).
Density-$1$ completion **[OPEN]**: needs domain/density definition and $O(\pi(x))$ type bound for exceptions $|2-k|=p^a$; parse as $\neg(\text{primepow}\lor =1)$, not $(\neg\text{primepow})\lor(=1)$.
2c. `eighty_five_mem_A_two_add_five_pow` **[PROVED]** for $m\in\mathbb N$, $m\equiv4\pmod{16}$: mod $5$, difference $\equiv2^{85}-2\equiv0$.
Mod $17$: $2^{85}\equiv15$, $5^m\equiv5^4\equiv13$, so $15-2-13\equiv0$; CRT gives $85\mid2^{85}-(2+5^m)$. Other prime-power gaps remain **[OPEN]** ($5$ already gives one element here; $85$ only this subfamily).
3a. `orderOf_k_prime_pow_eq_of_mem_A` **[OPEN]; universal equality [REFUTED]** without unit/nondegeneracy hypotheses.
If $p\nmid k$, $p\mid t$, $t\in A(k)$, ratio $\equiv1\pmod p$ has order $1$, not $p^a$; for $p^a$ require $(\mathrm{ZMod}\,p^a)^\times$, else $p\mid k$ inverse junk and $p=2$ gives non-unit e.g. $\mathrm{orderOf}(2:\mathrm{ZMod}\,4)=0$.
3b. `Lambda_vs_excess_lifting_dichotomy` **[OPEN]**: $\Lambda$/excess undefined; LTE equality needs odd $p$, $p\mid X-Y$, $p\nmid XY$ (or $X=Y$ separately), plus $p=2$ branches.
$p=2$ warning: $X=2,Y=6,m=2$ has $v_2(X^m-Y^m)=5\ne v_2(X-Y)+v_2(m)=3$; “excess” must be defined/bounded to include this jump.
4a. `shift_step_mem_A_iff` **[OPEN]**: RHS/shift undefined in prompt; true criterion is CRT over all $q\parallel t+u$, $2^{t+u}\equiv k\pmod q$.
An order condition only modulo $u$ cannot be iff unless it encodes all $q\parallel t+u$; add $t>0$, $u>0$/$t+u>0$, units mod $q$, separate $p=2$.
4b. `shift_order_dvd_u_pow_bound` **[REFUTED as universal]**: order may have prime support outside $u$ (order $3\nmid2^s$).
Need $\exists s$ and $\mathrm{supp}(\mathrm{order})\subseteq\mathrm{supp}(u)$ (e.g. $\alpha\equiv1$ mod relevant $p$ and $p\mid u$); handle $u=0,1$ separately.
5a. `H_alt_implies_infinite` **[OPEN]**: ambiguous whether conclusion is infinitely many $k$ with $\ge2$ elements, or some $A(k)$ infinite.
Former follows from $\omega(2-k)\ge2$ alone (e.g. $k=2-15j$), making ExpFam redundant; latter needs iteration preserving hypotheses with infinitely many distinct outputs.
5b. `erdos_479_reduced_to_H_alt_or_ExpFamAP` **[OPEN]; ∀-version [REFUTED]** if $H_{alt}=\forall k(\omega\ge2\lor k\in\mathrm{ExpFamAP})$: $k=4$ has $\omega=1$ and $4\notin2+5^m$ family.
If $K_{rem}$ excludes $k=4$ by definition, reduction is circular/redundant; density-$1$ version needs only $\omega\ge2$, density-$0$ ExpFam closes no other gaps. Fix Erdős 479 quantifier.
6a. `flt_divisor_finset_mem_A_iff` **[PROVED] for prime $n$**, **[REFUTED] for all $n$** if finset = (prime) divisors of $2-k$.
Counterexample: $9\mid2^9-125=387$, so $9\in A(125)$, but $9\nmid|2-125|=123$ and $9$ is not a prime divisor.
6b. `twisted_cyclotomic_mem_iff` **[OPEN] as an $A(k)$ criterion; [PROVED] only prime-modulus tautology** $p\nmid k$: $\operatorname{ord}\alpha\mid m\iff\alpha^m=1\iff\Phi_{\operatorname{ord}\alpha}(\alpha)=0$ in $\mathbb F_p$.
Caveats: need $\alpha$ unit and $e=\operatorname{ord}\alpha$ (prime modulus gives $p\nmid e$); for arbitrary $e$ with $p\mid e$, $\Phi_p(1)\equiv0\pmod p$ but $\operatorname{ord}1=1\ne p$. Non-units ($p\mid k$) and prime-power moduli need separate all-$q\parallel n$ checks.
Bottom line: do not formalize until repairs are made: $t\ge1$ in (1), card/density quantifiers in (2)/(5), units and $p=2$ in (3)/(4)/(6), and prime-vs-composite scope in (6).
