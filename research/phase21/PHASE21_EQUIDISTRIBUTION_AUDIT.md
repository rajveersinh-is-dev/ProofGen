# Phase 21 (S3) — Equidistribution API & Experiment Auditor

**Scope.** Erdős Problem 479, base-4 track (even `k`), the error clause of
`HDPrimeHalf`. No Lean files were edited. Deliverable: this audit + one
computational script under `research/phase21/computational/`.

**Labels.** `[AUDIT]` = grep of `.lake/packages/mathlib` (file:line quoted);
`[PROVED-LEAN]` = already kernel-checked in this project;
`[PROVED-INFORMAL]` = elementary derivation written out here, not formalized;
`[COMPUTED]` = output of the script in §3;
`[COMPUTED lower-bound proxy]` = the task-prescribed truncated proxy
(rigorous for the truncated problem, heuristic for the full one — see §3.2);
`[HEURISTIC]` = random-model / standard-conjecture reasoning, not a theorem.

## 0. Executive summary

1. **Mathlib has none of the hard analytic inputs** the error clause would
   need: no Chebotarev (not even ineffective), no effective Chebotarev, no
   GRH for Dirichlet $L$-functions (only a *definition* of RH for $\zeta$),
   no quantitative zero-free region, no Pólya–Vinogradov, no large-sieve
   inequality, no Bombieri–Vinogradov, no explicit formula. What *is*
   present is the fixed-modulus, no-rate theory: Dirichlet $L$ continuation
   + functional equation, nonvanishing on $\Re s\ge1$, Wiener–Ikehara,
   PNT in arithmetic progressions with $o(x)$ error at *fixed* modulus,
   Chebyshev bounds, character orthogonality, Gauss-sum norm $\sqrt N$,
   and a Selberg-sieve framework (upper bounds only).
   `NumberField.DirichletDensity` is only the *definition* of Dirichlet
   density of prime ideals plus $0\le\delta\le1$ and the empty-set case —
   no density is computed for any Frobenius/AP set.
2. **Experiment [COMPUTED].** Truncated proxy to $X=10^5$, $Q=10^6$,
   $k\in\{18,36,10\}$ (9.5 s, 0 inconsistencies, exact agreement with the
   Phase 17 records for $\omega_{\rm trial},\nu_{\rm trial},\varphi(d_p)$):
   $\sum_p|\nu_Q-\text{main}_Q|/\sum_p\text{main}_Q
   = 1.61,\ 1.07,\ 0.42$; the Parseval (L²) lower-bound ratio for the
   truncated error is $8.31,\ 7.76,\ 5.84$. Both are $\gg \tfrac12$ for two
   of three $k$ and the L² ratio for all three, and the L² ratio *grows*
   with $X$. Truncation caveat in §3.2: this rigorously bounds only the
   truncated error, but the mechanism (tiny $\text{main}_p$ at most $p$)
   is truncation-independent.
3. **L² obstruction [PROVED-INFORMAL].** For every admissible $p$,
   $\text{err}_p \ge \sqrt{\text{main}_p-\text{main}_p^2}$ whenever
   $\omega_p\le\varphi(d_p)$ (Parseval + $\sum_bN_b^2\ge\omega_p$).
   Hence $\text{errSum}\le\tfrac12\text{mainSum}$ would force
   $\sum_p\sqrt{\text{main}_p}\lesssim\sum_p\text{main}_p$, i.e. main mass
   concentrated where $\text{main}_p\gtrsim1$. Computed data: median
   $\varphi(d_p)\approx1.2\!-\!1.3\times10^4$ at $X=10^5$,
   $\max_p\text{main}^{lb}_p\le1$, $\sum\sqrt{\text{main}^{lb}_p}/
   \sum\text{main}^{lb}_p \approx 11\!-\!14$ and growing. Under the
   standard random model ($\omega_p\sim\log p$) the literal error clause
   of `HDPrimeHalf` is **heuristically false**, not merely unproved.
4. **Minimal hypothesis (§4).** `ErrAvgHyp` = the literal clause
   $\exists X_0\,\forall X\ge X_0:\ \sum_{p\le X}\frac1{\varphi(d_p)}
   \sum_{\chi\ne1}|T_p(\chi)| \le \frac12\sum_{p\le X}\omega_p/\varphi(d_p)$.
   **GRH does not imply it** (no): GRH controls sums over *all* primes
   $\le y$ in APs, at fixed/varying modulus with error $\gg\omega_p$;
   $T_p(\chi)$ is a sum over the $\omega_p$ prime *divisors* of $4^p-k$,
   with modulus $d_p$ and character depending on $p$, coupled by
   $q\mid4^p-k\iff p\equiv a_q(k)\pmod{\operatorname{ord}_q4}$.
   Dirichlet GRH says nothing about the $\omega_p/\varphi(d_p)$
   distribution that the L² obstruction turns on. A signed (non-absolute)
   averaged version is the plausible repair (§4.3); it is
   Chebotarev/sieve-strength for prime divisors of exponential-sequence
   values, also absent from Mathlib and not known to follow from GRH.

**Recommendation.** Do not target `errSumFour ≤ ½·mainFour` as a plausible
analytic theorem. Either (a) keep `HDPrimeHalf` purely as an explicitly
labelled (likely false) sufficient hypothesis for the conditional bridge,
or (b) re-target future work at the signed averaged equidistribution
`ErrAvgHyp_sgn` (§4.3), which still closes the supply conclusion via the
summed identity $\nu\text{Sum}=\text{mainSum}+\text{signedErr}$ without the
per-$p$ triangle-inequality loss. No Lean change is proposed here.

---

## 1. Where the error clause lives

Definitions are in `ProofGen/Erdos479/Phase15HDBridge.lean` [PROVED-LEAN]:

- $d_p=\operatorname{ord}_p(4)$ (`ordFour`, :48), admissible
  $p\in P_k$: odd prime, $p\nmid k$, $\operatorname{ord}_p(k)=
  \operatorname{ord}_p(4)$ (`admFourBool`, :39-41);
- $a_p$ = discrete log, $4^{a_p}\equiv k\pmod p$, $\gcd(a_p,d_p)=1$
  (`discLogFour`, :52-54; `discLogFour_coprime`, :143-147);
- $\mathcal B(p)$ = prime divisors $q>p$ of $4^p-k$ with $q\nmid d_p$
  (`bigPrimeDivsFour`, :57-58; the $q\nmid d_p$ filter is redundant for
  $q>p$, `not_dvd_ordFour_of_gt`, :444-452);
  $\omega_p=|\mathcal B(p)|$ (:61),
  $\nu_p=\#\{q\in\mathcal B(p):q\equiv a_p\pmod{d_p}\}$ (:64-68);
- character sum $T_p(\chi)=\sum_{q\in\mathcal B(p)}\chi(q\bmod d_p)$
  (`charSumFour`, :71-73);
- $\text{main}_p=\omega_p/\varphi(d_p)$ (`mainTermFour`, :76-77),
  $\text{err}_p=\frac1{\varphi(d_p)}\sum_{\chi\ne1}|T_p(\chi)|$
  (`errFour`, :80-83);
- `HDPrimeHalf k` (:104-106) = $\text{mainFour}\to\infty \;\wedge\;
  \exists X_0\,\forall X\ge X_0,\ \text{errSumFour}\,k\,X\le
  \tfrac12\,\text{mainFour}\,k\,X$.

The per-prime identity $\text{main}_p-\text{err}_p\le\nu_p$
(`mainTermFour_sub_errFour_le`, :194-195) is proved by finite character
orthogonality (`DirichletCharacter.sum_char_inv_mul_char_eq`,
`Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:82-83`).
Everything analytic is in the second clause of `HDPrimeHalf`; Phase 15's
design (§3.1) and later phases explicitly leave it assumed
(e.g. `research/phase17/PHASE17_FINAL_REPORT.md:48-53`: "equidistribution
(clause ii) was not tested"; `research/phase20/PHASE20_FINAL_REPORT.md:68`:
"the error clauses of `HDPrimeHalf`/`HDPrimeHalfTwo`" not proved).

---

## 2. Mathlib API audit `[AUDIT]`

Method: `grep` over `.lake/packages/mathlib` for each named item
(case variants, with/without diacritics), then reading the hit files.
"Absent" below means: no declaration in `Mathlib/` — wishlist entries in
`docs/1000.yaml` *without* a `decl:` field are missing-theorem markers,
quoted as such.

| # | Item | Status | Evidence (file:line) | Exactly what is proved | Useful for err$\le\frac12$main? |
|---|---|---|---|---|---|
| 1 | Chebotarev density theorem | **Absent** | Sole hit `docs/1000.yaml:1682-1683` ("Chebotarev's density theorem", no `decl:`) | Nothing. No Frobenius conjugacy-class prime density anywhere in `Mathlib/` | Would be the right *type* for signed equidistribution in a fixed field; our fields grow with $p$ (§4.2). Absence blocks even the fixed-field route |
| 2 | Effective Chebotarev (Lagarias–Odlyzko, under GRH) | **Absent** | Same grep: 0 hits for `effective.*Chebotarev`, no Chebotarev at all | Nothing | No (same reason, plus error terms swamp main terms in growing fields) |
| 3 | Dirichlet density, $\delta(S)=\lim_{s\to1^+}\frac{\sum_{\mathfrak p\in S}\mathrm N\mathfrak p^{-s}}{\sum_{\mathfrak p}\mathrm N\mathfrak p^{-s}}$ | **Present, definitional only** | `Mathlib/NumberTheory/NumberField/DirichletDensity.lean:14-36` (header/"Main results"), def `:80-82`, value `:88-89`, empty case `:104-112`, bounds `:122` (`dirichletDensity_nonneg`), `:141` (`dirichletDensity_le_one`), finite-set bound `:67-71` | For a number field $K$ and $S\subseteq\{\text{nonzero prime ideals of }\mathcal O_K\}$: the predicate `HasDirichletDensity S δ`, the junk-value function `dirichletDensity S`, $\delta(\varnothing)=0$, $0\le\delta\le1$ when it exists. **No density is computed for any nonempty/Frobenius/AP set; no Tauberian/counting version; no rate** | No. An $s\to1^+$ density for prime ideals in a *fixed* $K$ does not count prime divisors of $4^p-k$, and there is no Chebotarev input to feed it |
| 4 | GRH (Dirichlet) | **Absent (no Prop even defined)** | `grep GeneralizedRiemann|GRH` in `Mathlib/`: 0 hits. Only RH for $\zeta$: `Mathlib/NumberTheory/LSeries/RiemannZeta.lean:182-186` (`def RiemannHypothesis : Prop := ∀ s, ζ s = 0 → … → s.re = 1/2`) | Nothing about zeros of $L(\chi,s)$, $\chi\ne1$ | Even as an external assumption: **No** (§4.2) |
| 5 | Quantitative zero-free region for Dirichlet $L$ ($\Re s>1-c/\log(q|t|)$ etc.) | **Absent** | `grep zero-free|zero_free|ZeroFree`: 0 hits in `Mathlib/` | Nothing quantitative left of $\Re s=1$ | Would give PNT-AP error terms at fixed modulus; still no uniformity in $d_p$, no divisor input |
| 6 | Nonvanishing on $\Re s\ge1$ | **Present** | `Mathlib/NumberTheory/LSeries/Nonvanishing.lean:391-407` (`LFunction_ne_zero_of_re_eq_one`, `LFunction_ne_zero_of_one_le_re`), `:412-413` ($L(\chi,1)\ne0$, $\chi\ne1$), header `:14-23` | $L(\chi,s)\ne0$ for $\Re s\ge1$ except $(\chi,s)=(1,1)$ pole; the 3-4-1 positivity trick. Boundary only, no region, no rate | Indirect only: it is the input to PNT-AP (row 13) at fixed modulus |
| 7 | Dirichlet $L$ continuation + functional equation | **Present** | `Mathlib/NumberTheory/LSeries/DirichletContinuation.lean:29-39` (main theorems list), $L$-function def `:60`, functional equation `IsPrimitive.completedLFunction_one_sub` at `:291` | Meromorphic continuation, Euler factors, $\Lambda(\chi,s)=\varepsilon(\chi)N^{s-1/2}\Lambda(\bar\chi,1-s)$ for primitive $\chi$ | Infrastructure for rows 4–6, 13; no quantitative consequence in Mathlib |
| 8 | Pólya–Vinogradov $\bigl|\sum_{n\le x}\chi(n)\bigr|\ll\sqrt q\log q$ | **Absent as a theorem** | `grep Polya|Vinogradov` in `Mathlib/NumberTheory/`: 0 hits (only `docs/1000.yaml:1218` Pólya *enumeration*, `:1840` "Vinogradov's theorem", no decls). Ingredients present: $\|\chi a\|\le1$ (`DirichletCharacter/Bounds.lean:44`); Gauss-sum norm $\|\text{gaussSum}\|=\sqrt N$ for primitive $\chi$ (`Nonvanishing.lean:460-463`); orthogonality (row 16) | Trivial bound $\|\chi\|\le1$ at units; Gauss-sum modulus. No interval character-sum bound | **No even if proved externally**: $\sqrt{d_p}\log d_p$ vs the trivial $\|T_p(\chi)\|\le\omega_p$ — PV is *worse* than trivial here since $\omega_p$ is typically $\sim\log p\ll\sqrt{d_p}$, and $T_p$ sums over divisors, not an interval |
| 9 | Large sieve inequality | **Absent** | `grep largeSieve|LargeSieve|large sieve` in `Mathlib/`: 0 hits. (Selberg sieve instead, row 10) | Nothing of Bombieri type $\sum_{q\le Q}\sum_{\chi\bmod q}^*\|\sum_{n\le N}a_n\chi(n)\|^2\ll(N+Q^2)\sum|a_n|^2$ | Potentially relevant to *averaged signed* sums over moduli (§4.3), but absent and would need a divisor-switching argument (§4.2) |
| 10 | Selberg sieve | **Present (framework)** | `Mathlib/NumberTheory/SelbergSieve.lean:14-28`: upper-bound sieve defs, $\Lambda^2$ weights are upper-bound sieves, main-sum diagonalisation (`siftedSum_le_mainSum_errSum_of_UpperBoundSieve`, `upperMoebius_of_lambda_sq`, `lambdaSquared_mainSum_eq_diag_quad_form`) | Abstract upper-bound sieve: sifted sum $\le$ mainSum $+$ errSum under *assumed* remainder estimates | No: gives upper bounds for sifted sets, no character cancellation, no lower-bound equidistribution of divisor classes |
| 11 | Bombieri–Vinogradov | **Absent** | Sole hit `docs/1000.yaml:3240-3241` ("Bombieri–Friedlander–Iwaniec theorem", no decl — a different theorem) | Nothing: no averaged PNT-AP over moduli $q\le x^{1/2}/\log^B$ | No: BV equidistributes *primes* $q\le y$ among classes mod $d$; $\nu_p$ counts *divisors* of one integer $4^p-k$ (§4.2) |
| 12 | Explicit formula ($\psi(x;\chi)$ via zeros of $L(\chi,\cdot)$) | **Absent** | `grep explicitFormula|ExplicitFormula`: 0 hits. Zeros infrastructure is only discreteness for $\zeta$: `Mathlib/NumberTheory/LSeries/ZetaZeros.lean:20-29,64-73` | $\zeta$-zeros discrete/closed; no $\psi$–zero identity for $\zeta$ or any $L(\chi,s)$ | Would be the route GRH$\Rightarrow$AP error terms; still insufficient per §4.2 |
| 13 | PNT in APs (fixed modulus) | **Present, no rate, no uniformity in modulus** | `Mathlib/NumberTheory/LSeries/WeakPNT.lean:74-78` ($\sum_{n\le x,\,n\equiv a[q]}\Lambda n\sim x/\varphi(q)$), `:108-110` ($\theta$-form), `:157-159` ($\pi(x;q,a)\sim x/(\varphi(q)\log x)$); infinitude form `Mathlib/NumberTheory/LSeries/PrimesInAP.lean:431-446`. Via Wiener–Ikehara `Mathlib/NumberTheory/LSeries/WienerIkehara.lean:699-700` | For **fixed** $q$, $a$ coprime to $q$: $\psi(x;q,a)/x\to1/\varphi(q)$ etc., error $o(x)$ with no rate and no uniformity as $q\to\infty$ | Only for $d_p$ bounded — but $\{p:\varphi(d_p)\le\Phi\}$ is **finite** for each $\Phi$ ($d_p$ bounded $\Rightarrow p\mid4^{d_p}-1$), so fixed-modulus PNT-AP never applies asymptotically along $P_k$ |
| 14 | PNT + Chebyshev bounds | **Present** | `WeakPNT.lean:143-144` ($\pi x\sim x/\log x$); `Mathlib/NumberTheory/Chebyshev.lean:190` ($\theta x\le(\log4)x$), `:484-485` ($\psi x\le(\log4+4)x$), `:517-518` lower bound | $\pi,\theta,\psi$ asymptotics ($o$) and explicit-constant two-sided bounds | Background only |
| 15 | Weyl equidistribution; Hecke equidistribution | **Essentially absent** | Weyl: only ergodic rotation infrastructure — `Mathlib/Dynamics/Ergodic/AddCircleAdd.lean:29-33` (irrational rotation is ergodic iff infinite order) + empirical-measure/Birkhoff machinery (`Dynamics/Ergodic/EmpiricalMeasure.lean:71-83`). No Weyl criterion for $(n\alpha)$ in `Mathlib/NumberTheory/`. Hecke: `Mathlib/NumberTheory/NumberField/HeckeLFunction.lean:18-23,125-130` *defines* Hecke $L$-functions by Euler product; no nonvanishing, no prime-ideal equidistribution theorem | Ergodicity of circle rotations (dynamics); Hecke $L$ as a definition | No: sequences $(n\alpha)$ / ray-class prime ideals in a fixed field are not prime divisors of $4^p-k$ with $d_p$ varying |
| 16 | Finite character orthogonality (the only piece actually used) | **Present** | `Mathlib/NumberTheory/DirichletCharacter/Orthogonality.lean:82-83` (`sum_char_inv_mul_char_eq`); cardinality `= φ(n)` at `:42-45` | $\sum_\chi\chi(a^{-1})\chi(b)=\varphi(n)\mathbf 1_{a=b}$ ($a$ a unit) | Already fully consumed by `mainTermFour_sub_errFour_le`; it is an identity, gives no size control on $\sum_{\chi\ne1}\|T_p(\chi)\|$ beyond triangle inequality |

**Summary of §2.** Every named hard theorem is absent; every present item is
either fixed-modulus/no-rate (rows 3, 6, 13, 14), definitional (rows 3, 15),
an identity/bound already consumed (row 16, Gauss sums), or a framework
with assumed inputs (row 10). Nothing in Mathlib bounds
$\sum_{\chi\ne1}|T_p(\chi)|$ nontrivially, uniformly in $d_p$, for the
divisor set $\mathcal B(p)$.

---

## 3. Experiment: proxy for err/main `[COMPUTED]`

### 3.1 Design (paper + run)

Direct computation of $\text{err}_p$ needs (i) *all* prime divisors
$q>p$ of $4^p-k$ — full factorisation of a $\sim2p$-bit integer — and
(ii) all $\varphi(d_p)$ characters mod $d_p$ (median $\varphi(d_p)\approx
1.2\times10^4$ at $p\le10^5$, §3.3). Both are infeasible at scale (§3.4).

Feasible proxy, following the Phase 17/18 DLP marking
(`research/phase17/computational/phase17_hd_divergence2.py:326-399`):
for each odd prime $q\le Q$ compute $D_q=\operatorname{ord}_q(4)$ and
$a_q(k)$ with $4^{a_q(k)}\equiv k\pmod q$ (when $k\in\langle4\rangle\bmod q$);
then $q\mid4^p-k\iff p\equiv a_q(k)\pmod{D_q}$, swept over admissible
$p\le X$ as arithmetic progressions. This yields the truncated sets
$\mathcal B_Q(p)$, $\omega_Q(p)$, $\nu_Q(p)$, $\text{main}_Q(p)=
\omega_Q(p)/\varphi(d_p)$ of §3.2, plus the Phase 17 rigorous lower bound
$\omega^{lb}_p=\omega_Q(p)+\mathbf1_{\rm rem>1}\le\omega_p$
(rem $>1$ decided exactly from $q$-adic valuations + bit-length, as in
Phase 17; 0 capped valuations occurred).

Script: `research/phase21/computational/phase21_equidistribution_proxy.py`
(standard library only), output
`research/phase21/computational/phase21_equidistribution_proxy.json`.
Run: `python research/phase21/computational/phase21_equidistribution_proxy.py`
with defaults $X=10^5$, $Q=10^6$, $Q_{\rm cut}=10^5$, $k\in\{18,36,10\}$.
**Runtime 9.5 s, exit 0, 0 inconsistencies.** Verification inside the run:
every DLP hit re-checked by `pow(4,p,q)==k%q`; direct powmod cross-check
for admissible $p\le500$ (74 pairs, 0 mismatches); cross-check against the
Phase 17 JSON records at $X=10^5$: $\omega_{\rm trial}$, $\nu_{\rm trial}$,
$\varphi(d_p)$ match **exactly** for all 1883 + 3819 + 2086 admissible $p$;
$\omega^{lb}$ differs only at 5 Pollard-complete cases (Phase 17 uses true
$\omega_p$ there, the proxy uses $\omega_Q+\mathbf1_{\rm rem>1}$), exactly
as documented in the script.

### 3.2 What the proxy is (and is not) a lower bound for

Applying the *same* orthogonality identity to the truncated set
$\mathcal B_Q(p)$ gives, rigorously `[PROVED-INFORMAL]`,
$\nu_Q(p)-\text{main}_Q(p)=\frac1{\varphi(d_p)}\sum_{\chi\ne1}
\chi(a_p)^{-1}T_{Q,p}(\chi)$, hence

$$|\nu_Q(p)-\text{main}_Q(p)|\;\le\;\text{err}_Q(p)
:=\tfrac1{\varphi(d_p)}\textstyle\sum_{\chi\ne1}|T_{Q,p}(\chi)|,$$

and by Parseval
$\sum_\chi|T_{Q,p}(\chi)|^2=\varphi(d_p)\sum_bN_{Q,b}^2$
($N_{Q,b}$ = class counts of $\mathcal B_Q(p)\bmod d_p$; all $q\in\mathcal B_Q(p)$
are units mod $d_p$ since $q>p>d_p$),

$$\text{err}_Q(p)\;\ge\;
L2^{lb}_Q(p):=\frac{\sqrt{\max(\varphi(d_p)\sum_bN_{Q,b}^2-\omega_Q(p)^2,\,0)}}{\varphi(d_p)}
\;\ge\;\frac{\sqrt{\max(\varphi(d_p)\omega_Q(p)-\omega_Q(p)^2,\,0)}}{\varphi(d_p)},$$

using $\sum_bN_b^2\ge\sum_bN_b=\omega_Q$ ($N_b$ nonnegative integers).
So $\text{DevRatio}_Q:=\frac{\sum_p|\nu_Q-\text{main}_Q|}{\sum_p\text{main}_Q}$
and $\text{L2Ratio}_Q:=\frac{\sum_pL2^{lb}_Q}{\sum_p\text{main}_Q}$ are
rigorous lower bounds for $\text{errSum}_Q/\text{mainSum}_Q$ of the
*truncated* problem. They are reported as `[COMPUTED lower-bound proxy]`
for the full ratio $\text{errSum}/\text{mainSum}$: the full set additionally
contains the prime factors $>Q$ of the cofactor (rem $>1$ at essentially
every $p$: 1882/1883, 3816/3819, 2084/2086 cases), which increase
$\omega_p$, $\nu_p$ and $\text{err}_p$ simultaneously. DevRatio$_Q$ is
therefore **not** a rigorous lower bound for the full ratio; §3.3 reports
both $Q=10^6$ and the $Q_{\rm cut}=10^5$ truncation to show $Q$-sensitivity,
and §3.5 gives the truncation-independent L² mechanism.

### 3.3 Results `[COMPUTED]`

Final checkpoint $X=10^5$, $Q=10^6$:

| $k$ | adm. count | $S=\sum1/\varphi$ | $\sum\text{main}_Q$ | $\sum\text{main}^{lb}$ | $\sum\nu_Q$ | DevRatio$_Q$ | L2Ratio$_Q$ | $\sum\sqrt{\text{main}^{lb}}/\sum\text{main}^{lb}$ | median $\varphi(d_p)$ |
|---|---|---|---|---|---|---|---|---|---|
| 18 | 1883 | 1.4876 | 1.2286 | 2.2161 | 1 | **1.610** | **8.306** | 14.06 | 12202 |
| 36 | 3819 | 2.8963 | 4.3541 | 6.3337 | 2 | **1.073** | **7.760** | 11.12 | 12816 |
| 10 | 2086 | 2.4634 | 1.7353 | 2.6987 | 1 | **0.424** | **5.838** | 12.65 | 12960 |

($\sum\text{main}^{lb}$ here is $\sum(\omega_Q+\mathbf1_{\rm rem>1})/\varphi$;
Phase 17's $\text{main\_lower\_bound}$ with true $\omega_p$ at its 5–8
complete cases is 2.3453 / 6.7542 / 2.6987 respectively.)

Checkpoint evolution of the two ratios:

| $k$ | DevRatio at $X=10^3,10^4,5\!\times\!10^4,10^5$ | L2Ratio at same $X$ | $\sum\sqrt{\text{main}^{lb}}/\sum\text{main}^{lb}$ |
|---|---|---|---|
| 18 | 1.725, 1.643, 1.618, 1.610 | 3.15, 4.99, 7.18, 8.31 | 3.63, 6.78, 11.19, 14.06 |
| 36 | 1.088, 1.077, 1.074, 1.073 | 2.54, 4.67, 6.73, 7.76 | 2.88, 5.52, 8.92, 11.12 |
| 10 | 0.346, 0.402, 0.419, 0.424 | 1.85, 3.49, 5.07, 5.84 | 3.09, 6.24, 10.11, 12.65 |

$Q$-sensitivity (same hit lists truncated at $Q_{\rm cut}=10^5$):
DevCut/MainCut $=1.692,\ 1.088,\ 0.314$; L2Cut/MainCut $=5.94,\ 5.50,\ 3.79$
($\sum\text{main}_{\rm cut}=1.0844,\ 3.6220,\ 1.4581$). The picture is
The picture is qualitatively $Q$-independent; increasing $Q$ *increases* the L² ratio.

$\varphi(d_p)$-buckets at $X=10^5$ (all $k$): $\approx$80% of
$\sum\text{main}_Q$ comes from the $\varphi\le100$ bucket, which contains
only 19 / 32 / 18 primes respectively and **all** observed hits
($\nu_Q$ sum $=1,2,1$). In every bucket with $\varphi>100$,
$\nu_Q\equiv0$ in range, so DevRatio $=1.0$ termwise there, while
L2Ratio is $13\!-\!15$ ($\varphi\in[101,1000]$), $43\!-\!52$
($\varphi\in[1001,10000]$) and $120\!-\!126$ ($\varphi>10000$).
$\nu_Q$ distribution: $\nu_Q=0$ at all but 1 / 2 / 1 primes;
$\omega_Q$ distribution: $\omega_Q=0$ at 1392 / 2223 / 1572 primes,
$\omega_Q=1$ at 422 / 1157 / 433, $\ge2$ at the rest. $\max_p\text{main}^{lb}_p
=0.5,\ 1.0,\ 1.0$; $\#\{p:\text{main}^{lb}_p\ge1\}=0,1,1$.

Class distribution $N_a$ (task item (b)): reduced hits total
$\sum\omega_Q=564,\ 2135,\ 600$; collisions $\sum_bN_b^2-\sum\omega_Q
=0,\ 2,\ 0$ (essentially all truncated prime divisors lie in distinct
classes mod $d_p$, as expected when $\omega_Q\ll\varphi(d_p)$).
Relative classes $u=q\,a_p^{-1}\bmod d_p$: order($u$)$=1$ (i.e. hits)
occurs $1,2,1$ times; order $>10$ for 97%, 97%, 96% of reduced hits.
Signed aggregate: $\sum\nu_Q$ vs $\sum\text{main}_Q$ is
$(1\ \text{vs}\ 1.23)$, $(2\ \text{vs}\ 4.35)$, $(1\ \text{vs}\ 1.74)$ —
Poisson-compatible with signed equidistribution at these tiny counts
(standard deviations $\sim\sqrt{\text{main}}\approx1\!-\!2$), i.e. no
evidence *against* the signed version §4.3, and no evidence for the
absolute version.

### 3.4 Infeasibility boundary for direct errFour

- **Factorisation.** $4^p-k$ has $\sim2p$ bits. After trial division to
  $Q=10^6$ the cofactor is typically still $\sim2p$ bits with prime factors
  $\gg10^6$; Pollard–Brent/ECM cannot split generic $\ge$2000-bit cofactors
  (Phase 17's exact path, Pollard budget 8000–40000 steps, $\le4096$-bit
  cofactors, completed only **5–8 cases per $k$** up to $X=10^6$, all at
  small $p$; for $p>2048$ the cofactor already exceeds 4096 bits).
  Practical boundary: complete factorisation only for $p\lesssim$ a few
  hundred (or lucky smooth/prime cofactors). At $p=10^5$ the cofactor is a
  $\sim$200 000-bit integer — no foreseeable factorisation.
- **Characters.** Exact $\text{err}_Q(p)$ needs all $\varphi(d_p)$
  characters mod the (generally non-cyclic) group $(\mathbb Z/d_p)^\times$,
  median $\varphi\approx1.2\times10^4$, times $\omega_Q(p)$ — and for the
  *full* $\text{err}_p$ additionally all prime divisors $>Q$. The L² lower
  bound above bypasses character enumeration entirely and already exceeds
  $\frac12$ by an order of magnitude (truncated problem).
- **$Q$.** Uniformly in $p\le X$ one would need $Q$ up to the largest prime
  factor of $4^p-k$, i.e. $Q$ comparable to $4^p$; DLP marking cost grows
  with $Q$ (at $Q=10^6$, $X=10^5$: 9.5 s total — cheap; at $Q=10^8$ the
  sieve/DLP stage alone is $\sim$100× and still misses every cofactor
  prime $>10^8$, which is where most of $\omega_p$ heuristically lives).

### 3.5 Reading: plausibility of err $\le\frac12$main

For the *truncated* problem the answer at $X=10^5$ is **no** for $k=18,36$
(DevRatio $>1$) and borderline-no for $k=10$ via L² (5.84) despite
DevRatio $=0.42$ (the single hit sits at $\varphi=1$, where err $=0$
identically). For the *full* problem this is a proxy, but the obstruction
mechanism is elementary and truncation-independent `[PROVED-INFORMAL]`:

> **L² lower bound.** Let $N_b$ be the class counts of the full
> $\mathcal B(p)\bmod d_p$. Parseval over all $\chi\bmod d_p$:
> $\sum_\chi|T_p(\chi)|^2=\varphi(d_p)\sum_bN_b^2$.
> Subtracting $\chi=1$ ($|T_p(1)|^2=\omega_p^2$) and using
> $\sum_bN_b^2\ge\omega_p$:
> $\text{err}_p=\frac1{\varphi}\sum_{\chi\ne1}|T_p(\chi)|
> \ge\frac1\varphi\sqrt{\varphi\sum_bN_b^2-\omega_p^2}
> \ge\sqrt{\text{main}_p-\text{main}_p^2}$ whenever $\omega_p\le\varphi(d_p)$
> (RHS read as $\sqrt{\max(\text{main}_p-\text{main}_p^2,0)}$ in general).

Consequently `ErrAvgHyp` (§4.1) implies
$\sum_{p\le X}\sqrt{\text{main}_p(1-\text{main}_p)}_+\le\frac12\sum_{p\le X}
\text{main}_p$ for all large $X$. Since $\sqrt{m(1-m)}\ge\sqrt{m/2}$ for
$m\le\frac12$, this forces the main mass to be carried by primes with
$\text{main}_p$ bounded away from $0$ (roughly $\text{main}_p\gtrsim1$ on
the carrying set). Computed reality at $X=10^5$: $\text{main}^{lb}_p\le1$
everywhere, $\ge1$ at only 0–1 primes per $k$, median $\varphi(d_p)>10^4$,
and $\sum\sqrt{\text{main}^{lb}_p}/\sum\text{main}^{lb}_p=11\!-\!14$
*growing* with $X$ (3.6$\to$14.1 etc. over checkpoints).
Allowing $\omega_p$ to exceed $\omega^{lb}_p$ by a typical factor
$C\sim\omega_p/\omega^{lb}_p$ heuristically $\sim$2–6
($\omega_p\sim\log\log4^p\sim\log p$ vs $\omega^{lb}_p\sim1$–2) rescales
the ratio by $\sim C^{-1/2}$ — still $\gg\frac12$; rescue would need
$C\gtrsim400$ on main-weighted average `[HEURISTIC]`, vs the size bound
$\omega_p\le\log(4^p)/\log p\approx2p\ln2/\ln p$ which permits large
$\omega_p$ only for atypical, highly composite $4^p-k$.
Moreover $\{p:\varphi(d_p)\le\Phi\}$ is finite for each fixed $\Phi$
($\varphi(d_p)\le\Phi\Rightarrow d_p\le D(\Phi)\Rightarrow
p\mid\prod_{d\le D(\Phi)}(4^d-1)$), so the small-$\varphi$ bucket that
currently carries 80% of $\sum\text{main}_Q$ is eventually constant;
any divergence of $\sum\text{main}_p$ must come from
$\varphi(d_p)\to\infty$ primes `[PROVED-INFORMAL]` finite-set argument $+$
`[HEURISTIC]` $\omega_p\sim\log p$ there, i.e. $\text{main}_p\ll1$ and
$\sum\sqrt{\text{main}_p}/\sum\text{main}_p\to\infty$.
**Verdict:** the literal clause $\text{errSum}\le\frac12\text{mainSum}$
is heuristically false; this is not a proof of falsity (it would require
unproved upper bounds on $\omega_p$ averages and lower bounds on
$\sum\varphi(d_p)^{-1/2}$), but no analytic input in §2 comes close to
overturning the L² mechanism, which is unconditional given $\omega_p,\varphi(d_p)$.

---

## 4. Minimal analytic theorem and GRH

### 4.1 `ErrAvgHyp`: the literal minimal statement

Fix even $k\ne0$. Notation as §1; $\mathcal B(p)=\text{bigPrimeDivsFour}\,k\,p$,
$T_p(\chi)=\sum_{q\in\mathcal B(p)}\chi(q)$, characters
$\chi\in\text{DirichletCharacter}\,\mathbb C\,(d_p)$.

> **ErrAvgHyp$(k)$** (base 4; base-2 analogue with $2^p-k$, $d_p=\operatorname{ord}_p2$):
> $$\exists X_0\in\mathbb N,\ \forall X\ge X_0:\quad
> \sum_{\substack{p\in P_k\\ p\le X}}\frac1{\varphi(d_p)}
> \sum_{\substack{\chi\bmod d_p\\ \chi\ne1}}\bigl|T_p(\chi)\bigr|
> \;\le\;\frac12\sum_{\substack{p\in P_k\\ p\le X}}\frac{\omega_p}{\varphi(d_p)}.$$

Quantifiers: $X_0$ may depend on $k$; the bound is required for *all*
$X\ge X_0$ (both sides nondecreasing, so this is a uniform ratio bound).
This is verbatim clause (ii) of `HDPrimeHalf`
(`Phase15HDBridge.lean:106`): $\text{errSumFour}\,k\,X\le\frac12
\text{mainFour}\,k\,X$. It is minimal *for closing the formal error
clause* because it *is* the error clause, rewritten in character sums;
the $o(\cdot)$ strengthening $\text{errSum}=o(\text{mainSum})$
(Phase 15 §3.2) clearly implies it, and any constant $<1$ in place of
$\frac12$ would close the bridge equally well (Phase 15 §3.3). No weaker
statement that only bounds the *signed* sum closes the clause *as
formalized*, because `errFour` is defined with absolute values.

### 4.2 Does GRH imply ErrAvgHyp? **No.**

Take GRH for all Dirichlet $L$-functions (all conductors, all primitive
$\chi$): $L(\chi,s)\ne0$ for $\Re s>\frac12$. (Mathlib does not even define
this; row 4.) It does not imply ErrAvgHyp, for four independent reasons:

1. **Wrong summation set.** GRH (via explicit formula / PNT-AP under GRH)
   controls $\sum_{q\le y}\chi(q)\Lambda(q)$ and prime counts
   $\pi(y;d,a)=\text{li}(y)/\varphi(d)+O(\sqrt y\log(dy))$ — sums over
   *all* primes $q\le y$. $T_p(\chi)$ sums over the $\omega_p$ *divisors*
   of the single integer $4^p-k$: a set of density
   $\omega_p/\pi(4^p)$ among primes $\le4^p$. The GRH error
   $O(\sqrt y\log(dy))$ at $y=4^p$ is $\asymp2^p$, versus the trivial bound
   $|T_p(\chi)|\le\omega_p$ and main term $\omega_p/\varphi(d_p)$ — GRH
   gives *no* nontrivial bound for $T_p$ beyond trivial, and Pólya–
   Vinogradov ($\sqrt{d_p}\log d_p$) is likewise worse than trivial.
2. **Varying modulus and character, coupled to $p$.** $d_p$ ranges up to
   $\sim p/2$ with $p$, $\chi$ ranges over all characters mod $d_p$, and
   membership $q\in\mathcal B(p)$ is $p\equiv a_q(k)\pmod{\operatorname{ord}_q4}$
   — $a_q(k)$ and $\operatorname{ord}_q4$ depend on $q$. There is no fixed
   $L(\chi,s)$ whose zeros encode the double sum
   $\sum_{p\le X}\sum_{\chi\bmod d_p}|T_p(\chi)|$. Averaging over $p$ does
   not decouple: swapping sums leaves $\chi_{d_p}(q)$ with $d_p$ depending
   on the summation variable $p$.
3. **L² obstruction is GRH-independent.** §3.5: ErrAvgHyp forces
   $\sum\sqrt{\text{main}_p}\lesssim\sum\text{main}_p$ (up to the
   $\text{main}_p>\frac12$ atypical set). This is a statement about
   $\omega_p$ (prime-divisor counts of $4^p-k$) versus $\varphi(d_p)$
   (order of 4 mod $p$) — GRH for Dirichlet $L$ contains no information
   about either distribution ($\operatorname{ord}_p4=d$ fixed $\Rightarrow$
   $p\mid4^d-1$, finite; $\omega_p$ is multiplicative arithmetic of
   exponential-sequence values). Under the standard random model
   (GRH-compatible), the forced inequality fails with ratio $\to\infty$;
   a GRH$\Rightarrow$ErrAvgHyp theorem would therefore have to *also*
   prove GRH-incompatible input about $\omega_p/\varphi(d_p)$ concentration
   at $\text{main}_p\gtrsim1$, for which no mechanism exists.
4. **Effective Chebotarev does not rescue it.** Even GRH + effective
   Chebotarev for a *fixed* Galois field $K$,
   $\pi_C(y)=\frac{|C|}{|G|}\text{li}(y)+O(\sqrt y\log(\mathfrak d_K
   y^{[K:\mathbb Q]}))$, does not apply: $q\mid4^p-k$ is not a Frobenius
   condition in a fixed field (the exponent $p$ and modulus $d_p$ both
   vary; the relevant Kummer/cyclotomic fields
   $\mathbb Q(\zeta_{d_p},k^{1/d_p},4^{1/d_p})$-type have degree and
   discriminant growing with $p$, and Chebotarev counts primes
   $q\le y$ with a splitting condition — again all such primes, not the
   $\omega_p$ divisors of one integer).

Hence ErrAvgHyp follows from GRH **only vacuously-if-false**: since
ErrAvgHyp is heuristically false (§3.5) while GRH is heuristically true
and compatible with the random model violating ErrAvgHyp, no implication
GRH$\Rightarrow$ErrAvgHyp can hold under standard heuristics. (Rigorously:
no proof is known, and the L² necessary condition reduces ErrAvgHyp to a
$\omega_p/\varphi(d_p)$ concentration statement that Dirichlet GRH does
not address.)

### 4.3 Plausible repair: signed averaged version `[HEURISTIC]`

The supply conclusion only needs, at *some* arbitrarily large $X$
(Phase 15 §3.3, forms HD′$_{\rm liminf}$/HD′$_{\rm perB}$), the summed
identity without per-$p$ absolute values:

> **ErrAvgHyp${}_{\rm sgn}(k)$:** $\exists X_0\,\forall X\ge X_0:$
> $\displaystyle\sum_{p\in P_k,\,p\le X}\frac1{\varphi(d_p)}
> \sum_{\chi\ne1}\chi(a_p)^{-1}T_p(\chi)\;\ge\;-\tfrac12\sum_{p\le X}
> \text{main}_p$, i.e. $\nu\text{Sum}(X)\ge\tfrac12\,\text{mainSum}(X)$.

This is exactly aggregate equidistribution of hits; it is *not*
L²-obstructed (signed cancellation across $\chi$ and across $p$ is
precisely what equidistribution predicts; §3.3 signed counts are
Poisson-compatible), but it is still a hard open theorem of
Chebotarev/sieve strength for prime divisors of $4^p-k$: it does not
follow from Dirichlet GRH by §4.2(1)–(2), (4), and Mathlib has none of
Chebotarev / large sieve / BV / explicit formula (rows 1, 2, 9, 11, 12)
to attack it. It would, however, close the *conclusion* (unbounded hits
$\Rightarrow$ master supply) if adopted in place of `HDPrimeHalf` clause
(ii) — a Lean-level change for a later phase, not made here.

---

## 5. Conclusions

- **API:** absent — Chebotarev, effective Chebotarev, GRH (Dirichlet),
  quantitative zero-free regions, Pólya–Vinogradov, large sieve,
  Bombieri–Vinogradov, explicit formula, Hecke/Weyl equidistribution for
  prime ideals/sequences. Present but insufficient — Dirichlet density
  (definitions + $0\le\delta\le1$ only), nonvanishing on $\Re s\ge1$,
  fixed-modulus PNT-AP ($o(x)$, no uniformity in $d_p$), Chebyshev bounds,
  Selberg-sieve framework, character orthogonality/Gauss sums.
- **Experiment [COMPUTED lower-bound proxy]:** DevRatio$_Q(X{=}10^5)=
  1.61,1.07,0.42$ and L2Ratio$_Q=8.31,7.76,5.84$ for $k=18,36,10$
  ($Q=10^6$); L2 ratio grows with $X$ and with $Q$. Direct errFour is
  infeasible beyond $p$ of a few hundred (factorisation) and the full
  character sum is infeasible at $\varphi(d_p)\sim10^4$ per $p$ even for
  truncated sets.
- **Plausibility:** err $\le\frac12$main (literal `HDPrimeHalf` clause ii)
  is heuristically **false** via the unconditional L² bound
  $\text{err}_p\ge\sqrt{\text{main}_p-\text{main}_p^2}$ plus the computed
  $\text{main}_p\ll1$ bulk; the truncated proxy exceeding $\frac12$ is
  corroboration, not the proof.
- **Minimal hypothesis:** ErrAvgHyp (§4.1) closes the formal clause by
  definition; **GRH does not imply it** (§4.2). The signed
  ErrAvgHyp${}_{\rm sgn}$ (§4.3) is the minimal *plausible* analytic
  target that still yields the supply conclusion.

*Files: `research/phase21/PHASE21_EQUIDISTRIBUTION_AUDIT.md` (this file);
`research/phase21/computational/phase21_equidistribution_proxy.py`;
`research/phase21/computational/phase21_equidistribution_proxy.json`.
No Lean edits. `lake build` not run (no Lean changes to verify).*
