Attacking all three Cycle 1 candidates — hunting counterexamples at M=1, powers of 2, k=-1,0,1, and hidden hypotheses.
Definitions check out on paper. Now brute-forcing the order identity, adjoin-iff, and bound against edge cases, plus verifying the 125 witnesses directly.
No counterexamples in 205k adjoin cases or 3,000 order cases. Now probing the boundaries where the hypotheses are actually sharp — p∣M, p=2, e≥2, and the norm lemma.
# Adversarial Referee Verdict — Erdős Problem 479, Cycle 2 (Programme F)

**Overall verdict:** No counterexamples were found to the three candidates *under their intended hypotheses*. Candidate (1) passes, with the order identity needing a fuller valuation argument than the one-line LTE sketch in `w1_progD_structural.md`. Candidate (2) passes on `K_remaining`, but its published proof has a vacuous `b=0` slip and omits the existence argument for `a_p`; the hypothesis is also far stronger than necessary. Candidate (3) passes only when `∀ p ∣ n` is read as quantification over **prime** divisors: read literally over all divisors it is false. The `k=125` witnesses are correct. An ancillary norm lemma in the Programme E file is false as baldly stated and needs a coprimality hypothesis. No `lake build` was run, per mandate; nothing below is claimed Lean-verified by this referee.

| Candidate | Verdict |
|---|---|
| (1a) `ord_{oddPart M}(2^M)=X(M)`, `M≥1` | **PASS** (unconditional) |
| (1b) exact `e=1` adjoin iff, `p∤2M` | **PASS**; `p∤M` and `e=1` are sharp, `p≠2` is not |
| (1c) `n≤|k|(|k|^{X(n)}+1)`, `n∈A(k)`, `k∉{-1,0,1}` | **PASS**; exclusions of `-1,0` sharp, `1` excluded only for the proof |
| (2) Lemma U on `K_remaining` | **PASS**, proof needs minor repair; sharp threshold is `k=4^s`, `A≥s` |
| (3) odd squarefree cross-criterion | **PASS for prime divisors; FAIL for literal all-divisors reading** |
| (3) `3,39,29991 ∈ A(125)` | **PASS**, verified directly |

## (1) Precise research question

Attack, from the three Cycle 1 files, exactly these claims:

1. From `w1_progD_structural.md`: (i) the unconditional identity $\operatorname{ord}_{\mathrm{oddPart}\,M}(2^M)=X(M)$ for $M\ge1$; (ii) for prime $p\nmid 2M$, $Mp\in A(k)$ iff $2^{v_2(M)}\mid k$, $p\mid 2^M-k$, and $(2^M)^p\equiv k\pmod{\mathrm{oddPart}\,M}$; (iii) $n\le |k|(|k|^{X(n)}+1)$ for $n\in A(k)$, $k\notin\{-1,0,1\}$.
2. From `w1_progA_algebraic_nt.md`: Lemma U — for $k\in K_{\mathrm{remaining}}$, $A\ge0$, $\{p\in\mathcal P_k:\min(a_p,d_p-a_p)\le A\}$ is finite.
3. From `w1b_progE_indep_group.md`: for odd squarefree $n$, $n\in A(k)$ iff $2^{n/p}\equiv k\pmod p$ for all (prime) $p\mid n$; and $3,39,29991\in A(125)$.

Hunt specifically at $M=1$, $M=2^a$, $k=-1,0,1$, $p=3$, $k=2^i$/$4^s$, dropped hypotheses, and quantifier ambiguities.

## (2) Definitions and assumptions used

$A(k)=\{n>0: n\mid 2^n-k\text{ in }\mathbb Z\}$ (`Statement.lean:34-35`). $\mathrm{oddPart}\,n=n/2^{v_2(n)}$; $\Lambda(n)=\mathrm{lcm}_{p\in\mathrm{oddPrimeSupport}\,n}\operatorname{ord}_p(2)$ over odd prime divisors (`BoundedSupport.lean:41-42`, `OrderLiftingAndShift.lean:101-102`), empty lcm $=1$; $X(n)=\Lambda(n)/\gcd(\Lambda(n),n)$ (`OrderLiftingAndShift.lean:109-110`).

For Lemma U: $\mathcal P_k=$ `admissibleFourPrimes k` $=\{p>2\text{ prime}, p\nmid k, \operatorname{ord}_p(k)=\operatorname{ord}_p(4)=:d_p\}$ (`Phase9PrimePairConstruction.lean:40-41`); $a_p<d_p$ with $4^{a_p}\equiv k\pmod p$. $K_{\mathrm{remaining}}=\mathbb Z\setminus(\{0,-1,1\}\cup\{\pm2^i:i\ge1\})$ as in `w1_progA_algebraic_nt.md:11`.

Candidate (3) is refereed under the **intended prime-divisor quantifier**; §4 shows the literal all-divisors reading is false.

## (3) Complete mathematical argument / referee analysis

### 3.1 The order identity (1a): true, proof sketch incomplete

Let $O=\mathrm{oddPart}\,M$, $d_p=\operatorname{ord}_p(2)$. By CRT, $\operatorname{ord}_O(2^M)=\mathrm{lcm}_{p^e\Vert O}\operatorname{ord}_{p^e}(2^M)$, and $\operatorname{ord}_{p^e}(2^M)=\operatorname{ord}_{p^e}(2)/\gcd(\operatorname{ord}_{p^e}(2),M)$ (here $e=v_p(M)$). The repo's LTE formula (`Phase6LiftingDichotomy.lean:507-509`) gives $\operatorname{ord}_{p^e}(2)=d_p\cdot p^{\max(0,e-\beta_p)}$, $\beta_p=v_p(2^{d_p}-1)\ge1$, all $p$ odd. Since $d_p\mid p-1$, $v_p(d_p)=0$. For a valuation prime $\ell$:

- $\ell\ne p$: $v_\ell(\operatorname{ord}_{p^e}(2))=v_\ell(d_p)$, the $p$-power excess being invisible.
- $\ell=p$: $v_p(\operatorname{ord}_{p^e}(2^M))=\max(0,\max(0,e-\beta_p)-e)=0=\max(0,v_p(d_p)-e)$, using $\beta_p\ge1$ and $v_p(M)=e$.

Hence $\max_p\max(0,v_\ell(\operatorname{ord}_{p^{e_p}}(2))-v_\ell(M))=\max(0,v_\ell(\Lambda)-\!v_\ell(M))$ for every $\ell$, i.e. $\operatorname{ord}_O(2^M)=\Lambda/\gcd(\Lambda,M)=X(M)$. Empty support ($M=2^a$, incl. $M=1$): both sides $1$, the mod-$1$ order being trivial.

Programme D's one-sentence justification ("the $p$-part cancelling because $v_p(M)=e$ exceeds…", `w1_progD_structural.md:218-219`) only addresses $\ell=p$ and silently needs the $\ell\ne p$ invariance and distributivity of $\max(0,\cdot-v_\ell(M))$ over the lcm. As a *proof sketch* it is insufficient; as a *statement* it is correct. Independently, inspection of `preseed_cofactor_residue_pinning` (`Phase9DirectSeed.lean:610-614`) confirms Programme D's extraction claim: the blocks proving `hord_eq` (`ho_dvd_pow`, ll.646-747; `hlcm_ord`, ll.753-790) do not use `hmem`, `hpM`, or `he` — only $M\ge1$. So the identity is extractable from the existing proof, but the clean valuation proof above is the safer formalisation route.

### 3.2 The `e=1` adjoin iff (1b): true by direct CRT; identity not even needed

Necessity: $2^{v_2(M)}$, $\mathrm{oddPart}\,M$, $p$ pairwise coprime divisors of $Mp$ each divide $2^{Mp}-k$. Mod $2^a$ ($a=v_2(M)$): $a\le Mp$ for $M\ge1$, so $2^a\mid2^{Mp}$, forcing $2^a\mid k$ (also trivially if $a=0$). Mod $\mathrm{oddPart}\,M$: $(2^M)^p\equiv k$ is exactly the condition. Mod $p$: $(2^M)^p\equiv2^M$ by Fermat, giving $p\mid2^M-k$. Sufficiency is CRT over the same three coprime factors. This proves the prompt's direct $(2^M)^p$ form with no order theory. The file's existential-$r$ form (`w1_progD_structural.md:319-320`) is equivalent given (1a) ($\exists r:(2^M)^r\equiv k,\ p\equiv r\pmod{X(M)}$ iff $(2^M)^p\equiv k$); take $r=p$ for $\Leftarrow$.

Edge checks: $M=1$ collapses to $p\in A(k)\iff p\mid2-k$ (Fermat) — correct. $M=2^a$: $\mathrm{oddPart}=1$, third condition vacuous, criterion is $2^a\mid k$ and $p\mid2^{2^a}-k$ — correct by CRT. $k=0,±1$, $k=2^M$ (e.g. $M=3,k=8,p=5$: $15\in A(8)$ since $2^{15}-8=32760$) all behave. No restriction on $k$ is needed.

### 3.3 The quantitative bound (1c): true; proof's hypotheses pinpointed

For $n\in A(k)$: $\mathrm{oddPart}\,n\mid k^{X(n)}-1$ (`Phase6LiftingDichotomy.lean:294-300`, from the exact identity at l.168), and $2^{v_2(n)}\mid k$ (`two_pow_dvd_k_of_mem_A`). With $|k|\ge2$ and $X(n)\ge1$ ($\Lambda\ge1$, $\gcd\mid\Lambda$), $k^{X(n)}-1\ne0$, so $\mathrm{oddPart}\,n\le|k^{X(n)}-1|\le|k|^{X(n)}+1$ and $2^{v_2(n)}\le|k|$. Multiply. ∎ Correct, and correctly restricted to $n\in A(k)$ (for arbitrary $n$, $X(2^a)=1$ with $n$ unbounded refutes it). Sharpness: $k=2$, Mersenne prime $p=2^d-1\in A(2)$, $X(p)=d$, $p=2^{X(p)}-1$, so the exponent/log-coefficient cannot be improved in general. Programme D is honest that this is a necessary-only sharpening of the finiteness bound, giving no infinitude advance.

### 3.4 Lemma U (2): true on `K_remaining`; two repairs needed

If $a_p\le A$: $p\mid4^{a_p}-k$, a nonzero integer ( $4^a=k$ forces $k=4^a=2^{2a}$, excluded; $a=0$ gives $1-k\ne0$). If $b:=d_p-a_p$, $1\le b\le A$: $4^b\equiv k^{-1}\pmod p$ ($p\nmid k$ by admissibility), so $p\mid4^bk-1\ne0$ ($|4^bk|\ge4$). Finite union of finite prime-divisor sets. ∎

Repairs: (i) the file's "if $b=0$ then $a_p=0$" (`w1_progA_algebraic_nt.md:56`) is vacuous — $a_p<d_p$ forces $b\ge1$; harmless but should be deleted. (ii) Existence of $a_p$ for $p\in\mathcal P_k$ is not definitional: equality of orders puts $k$ in the unique subgroup of order $d_p$ of the cyclic $\mathbb F_p^\times$, which is $\langle4\rangle$ — this must be cited explicitly (uniqueness alone, `four_discreteLog_unique`, does not give existence).

The proof actually needs only: $k\ne0$ and $k\notin\{4^a:a\le A\}$. Hence Lemma U also holds for $k=-2^i$, $k=-1$, $k=2$, and for $k=4^s$ when $A<s$; it holds trivially for $k=1$ ($\mathcal P_1=\{3\}$) and $k=0$ ($\mathcal P_0=\varnothing$) though the proof breaks. It **fails sharply** for $k=4^s$, $A\ge s$: then $\min(a_p,d_p-a_p)\le s$ for every $p\in\mathcal P_k$ (if $d_p>s$, $a_p=s$; else $a_p<d_p\le s$), and $\mathcal P_{4^s}$ is infinite. Verified computationally: $k=4,A=1$: all 429 admissible $p<3000$ qualify; $k=16,A=2$: 251/251; $k=64,A=3$: 272/272; $k=256,A=4$: 251/251 — while for $A<s$ only $1,2,5,4$ small exceptions resp. So $K_{\mathrm{remaining}}$ is sufficient, not necessary; the essential exclusion is positive powers of $4$ up to $A$.

### 3.5 Cross-criterion and witnesses (3): true for prime divisors

For odd squarefree $n$ and prime $p\mid n$: $\operatorname{ord}_p(2)\mid p-1\mid \frac np(p-1)=n-\frac np$, so $2^n\equiv2^{n/p}\pmod p$; CRT over distinct primes finishes. ∎ No hypothesis on $k$ is needed (checks at $k=0,±1,2^i$ pass: e.g. $n=3,k=0$: both sides false). $n=1$: vacuous RHS, $1\in A(k)$ — holds.

Witnesses at $k=125$, verified both directly and by the criterion: $3$: $2^3-125=-117$. $39$: mod $3$, $2^{13}\equiv2\equiv125$; mod $13$, $2^3=8\equiv125$. $29991=3\cdot13\cdot769$: exponents $9997,2307,39$ give $2$, $8$ ($2307\equiv3\pmod{12}$), $125\pmod{769}$ resp.; indeed $2^{39}-125=549755813763=3^2\cdot13\cdot769\cdot2239\cdot2729$ (multiplication checked). Also $\operatorname{ord}_{769}(2)=384$: $2^{192}\equiv-1$, $2^{128}\equiv360\ne1$, $2^{384}\equiv1$; divisors of $384$ not dividing $192$ are $128,384$, both consistent — Programme E's parenthetical is terse but sufficient.

**Ancillary flaw (Programme E norm lemma, `w1b_progE_indep_group.md:127-129`):** as baldly stated ("$p\mid X^2+5X+25$, $p\ne3\Rightarrow p\equiv1\pmod3$") it is **false**: $X=5$, $p=5\mid75$, $5\equiv2\pmod3$. The proof's "$p\nmid5X$" needs $\gcd(X,5)=1$ (satisfied in the application $X=2^m$). Repair: add $\gcd(X,5)=1$ (then $p\mid X\Rightarrow p\mid25\Rightarrow p=5$, contradiction). This does not affect the witnesses — $2239\mid(2^{13})^2+5\cdot2^{13}+25$, $2239\equiv1\pmod3$ but $\equiv7\pmod{12}$, correctly showing sharpness.

## (4) Counterexamples and edge cases examined

Within stated hypotheses: **none found**. Extensive referee brute force (pure Python, modular arithmetic): order identity $M\le3000$ plus Wieferich cases $1093^e,3511^e$ ($\operatorname{ord}_{1093^2}(2)=364=\operatorname{ord}_{1093}(2)$, $\beta\ge2$, identity survives), $3^{10},7^6,5^7,2^{20}\cdot3^{10}7^3$ — 0 mismatches. Adjoin iff: $M\le60$, $p<200$, $k\in[-30,30]$ plus specials ($-125,-64,-27,-8,-4,-2,-1,0,1,2,4,8,16,27,32,64,125$), $\approx2\times10^5$ checks, 971 hits — 0 mismatches. Cross-criterion: squarefree $n\le500$, $k\in[-20,20]$ (12,546 checks) and $n\le1000$, $k\in[-30,30]$ (37,088 checks) — 0 mismatches. Bound: all $n\in A(k)$, $n\le3000$, $|k|\le12$, $k\notin\{-1,0,1\}$ — 0 violations (975 members).

Sharpness / outside-hypothesis counterexamples (each hypothesis is doing real work):

- **$M\ge1$ essential:** $M=0$, $k=1$, $p=3$ satisfies all three adjoin conditions under Lean conventions ($\mathrm{oddPart}\,0=0$, congruence mod $0$ is equality $1=1$) but $0\notin A(1)$. For the identity, $\operatorname{ord}$ of $2$ in `ZMod 0` is $0\ne1=X(0)$.
- **$p\nmid M$ essential:** $M=p=3$, $k=5$: all conditions hold ($3\mid8-5$, $8^3\equiv5\pmod3$) but $9\notin A(5)$ ($2^9-5=507=3\cdot169$). This is also the $e>1$ failure: $M=1,p=3,e=2,k=5$ naive conditions hold, $9\notin A(5)$.
- **`p\ne2` not essential (odd $M$):** the adjoin iff extended to $p=2$, $M$ odd passed 40,100 checks ($M<200$, $k\in[-200,200]$) and has a parity proof. The essential hypothesis is $p\nmid M$ (coprimality); $p\nmid2M$ is a convenient sufficient form. With $M$ even, $p=2$ fails: $M=2,p=2,k=-30$ all conditions hold, $4\notin A(-30)$.
- **Each adjoin condition necessary:** drop $2^{v_2(M)}\mid k$: $M=2,p=3,k=-47$ (other two hold, $6\notin A(-47)$). Drop $p\mid2^M-k$: $M=1,p=3,k=0$. Drop mod-$\mathrm{oddPart}$ condition: $M=3,p=5,k=3$ ($8-3=5$, but $8^5\not\equiv3\pmod3$; $15\notin A(3)$).
- **Bound exclusions:** $k=-1$: $3\in A(-1)$, $X(3)=2$, RHS $=2<3$ — fails. $k=0$: $1\in A(0)$, RHS $=0$ — fails. $k=1$: inequality holds ($1\le2$) only because $A(1)=\{1\}$; the proof collapses since $k^X-1=0$.
- **Lemma U threshold:** $k=4^s$, $A\ge s$ infinite counterexamples (§3.4); $k=4$ is the classical homogeneous case where $a_p\equiv1$.
- **Squarefree essential in (3):** $n=9,k=5$: naive criterion $2^3\equiv5\pmod3$ true, but $9\notin A(5)$.
- **Literal all-divisors reading of (3) fails:** $n=39$, $k=125\in A(125)$, but divisor $d=39$ would require $2^1\equiv125\pmod{39}$, i.e. $2\equiv8$ — false. (Prime divisors $3,13$ do satisfy it.) Any formal statement must quantify over primes.
- **Odd hypothesis in (3) not sharp:** the criterion extends to even squarefree $n$ (mod $2$ both sides are $0$ for $n\ge2$); oddness is needed only for Programme E's tower.
- **$p=3$:** benign everywhere: $d_3=1$, $a_3=0$ (Lemma U: the single prime dividing $1-k$); congruences mod $1$ vacuous in pinning; $\operatorname{ord}_3(2)=2$ in cross-criterion proof.

## (5) Sources consulted

Cycle 1 files: `w1_progD_structural.md` (§3.1 bound ll.99-124, §3.4 ll.212-220, §4 ll.243-256, §6 ll.307-321); `w1_progA_algebraic_nt.md` (Lemma U ll.54-62, §6.1 ll.144-149); `w1b_progE_indep_group.md` (Lemma 1 ll.58-80, witnesses ll.112-152, norm lemma ll.127-129).

Repository (inspected, not rebuilt): `Statement.lean:34-35,76`; `BoundedSupport.lean:41-42`; `OrderLiftingAndShift.lean:101-110`; `Phase6LiftingDichotomy.lean:168,294-305,507-509` (exact collapse, oddPart divisibility, LTE formula); `Phase9DirectSeed.lean:610-614,646-792` (pinning and the hypothesis-free `hord_eq` blocks); `Phase9PrimePairConstruction.lean:40-41,111` ($\mathcal P_k$, its infinitude for $k\notin\{-1,0,1\}$).

Classical inputs (elementary, no web): Fermat little theorem, CRT for coprime moduli, cyclic-group unique subgroup of each order, LTE for odd primes dividing $2^d-1$. Referee computation: `%TEMP%/opencode/referee479.py`, `referee479b.py`, `referee479c.py` (ranges in §4). No lake build was run.

## (6) Lean declarations or computational artifacts proposed

All statements below are **proposals, unproved and unbuilt**; hypotheses are corrected per §3–4.

```lean
theorem orderOf_two_pow_mod_oddPart_eq_outsideOrderIndex {M : ℕ} (hM : 1 ≤ M) :
    orderOf ((2 : ZMod (oddPart M)) ^ M) = outsideOrderIndex M
-- direct CRT form (no existential r needed):
theorem preseed_adjoin_prime_iff {k : ℤ} {M p : ℕ}
    (hM : 1 ≤ M) (hp : p.Prime) (hpn : ¬ p ∣ 2 * M) :
    M * p ∈ A k ↔ (((2 ^ M.factorization 2 : ℕ) : ℤ) ∣ k)
      ∧ ((p : ℤ) ∣ (2 : ℤ) ^ M - k)
      ∧ ((2 : ZMod (oddPart M)) ^ M) ^ p = (k : ZMod (oddPart M))
theorem mem_A_le {k : ℤ} {n : ℕ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hn : n ∈ A k) : n ≤ k.natAbs * (k.natAbs ^ outsideOrderIndex n + 1)
-- Lemma U: first prove admissible → ∃! a < d, 4^a = k (cyclic subgroup),
-- then the finite-union bound; Programme A's
-- `exists_admissible_gt_and_log_far` follows from P_k infinite minus finite exceptional set.
-- Cross-criterion with PRIME quantifier:
theorem cross_criterion {k : ℤ} {n : ℕ} (hodd : Odd n) (hsqf : Squarefree n) :
    n ∈ A k ↔ ∀ p : ℕ, p.Prime → p ∣ n → (2 : ZMod p) ^ (n / p) = (k : ZMod p)
-- Norm lemma repair: add hypothesis (hcop : Nat.Coprime X 5).
```

Computational artifacts: the three referee scripts above (order identity to 3000 + Wieferich powers; adjoin iff $\approx2\times10^5$ cases; bound search; Lemma U threshold tables for $4,16,64,256$; cross-criterion to 1000; direct factorisation $2^{39}-125=3^2\cdot13\cdot769\cdot2239\cdot2729$). Finite witness checks like $29991\in A(125)$ are `decide`/`norm_num`-feasible in principle (`29991` membership reduces to the three prime congruences above, avoiding `2^29991`).

## (7) Remaining gaps

1. **Existence/supply is untouched.** (1b) is exact but for fixed $M$ confines $p$ to prime divisors of the fixed integer $2^M-k$; infinitude still needs a prime divisor of $2^M-k$ in the pinned class $r_M\bmod X(M)$ for infinitely many *growing* $M$ — precisely $H_{\mathrm{adjoin}}$/$H_{\mathrm{pair}}$ (Programme D §3.2, §7 concurs). Lemma U shows fixed-modulus/cyclotomic supply cannot suffice; (3)'s PSP at $(k,n)=(125,29991)$, $L=384$, is the first unresolved instance of that route.
2. **Prime powers $e>1$** adjoining remains open (counterexample §4); needs Hensel/LTE lifting beyond $x^p\equiv x\pmod p$.
3. **Formalisation debt:** extraction of (1a) needs the `NeZero (oddPart M)`/unit transport handled (trivial at $\mathrm{oddPart}=1$); Lemma U needs the explicit existence-of-$a_p$ lemma (cyclic subgroup uniqueness) and deletion of the vacuous $b=0$ case; cross-criterion must use the prime quantifier and a coprimality hypothesis in the norm lemma. All are routine but none is done.
4. (1c) is necessary-only; no lower bound $X(n)\ge f(n)\to\infty$ on $A(k)$ follows.

## (8) Candid confidence assessment

- **(1a) identity:** 98% mathematically true (valuation proof §3.1 + 3000-case + Wieferich checks); 90% that the existing `Phase9DirectSeed` blocks extract without `hmem` exactly as Programme D claims (inspection is strong, but I ran no build).
- **(1b) adjoin iff:** 99% for the direct prompt form (elementary CRT, $2\times10^5$ checks); the existential-$r$ form follows via (1a). Hypotheses $p\nmid M$, $e=1$, $M\ge1$ are each sharp (§4).
- **(1c) bound:** 99% under $k\notin\{-1,0,1\}$, conditional on the repo's Phase 6 identities (inspected).
- **(2) Lemma U:** 99% true on `K_remaining`; the proof as written is ~85% (vacuous $b=0$ case, unstated existence step) but both gaps are trivially repairable. Threshold analysis ($k=4^s$, $A\ge s$) is exact and computationally confirmed.
- **(3) cross-criterion:** 99.9% for prime divisors (elementary); **0% for the literal all-divisors reading** ($n=39,k=125$ counterexample). Witnesses $3,39,29991\in A(125)$: certain, by direct arithmetic.
- **Advancement value:** low (<10%) toward infinitude for any remaining $k$. All three candidates are correct *reformulations/obstructions*; the prime-supply gap — a divisor of $2^M-k$ (resp. $4^p-k$) in a prescribed, growing residue class — remains exactly where Cycle 1 left it.
