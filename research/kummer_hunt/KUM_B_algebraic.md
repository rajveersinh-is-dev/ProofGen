# KUM_B — Algebraic / p-adic structure of the Kummer sums $S_j$

**Lens:** algebraic/p-adic structure of the sums in `KummerCharRemainder172`
($S_j=\sum_{p} z_p^{\,j}$ over $p\le X$, $p\equiv1\;(2\ell)$,
$z_p=z_p(a)=\mathtt{powResidueVal169}\ p\ \ell\ a\in\mu_{2\ell}$,
$a=4$ or $a=k$; $\ell$ an odd prime level, $3\le\ell\le\sqrt X\log X$).

**Files read:** `ProofGen/Erdos479/AGENTS.md`,
`Phase169AvgCheb.lean` (`exists_powResidueVal169:163`,
`powResidueVal169:279`, `powResidueVal169_spec:282`,
`splitIndicator169:294`, `kummerCharSum169:330`,
`elemSplit_M4/Mk_complex169:490/533`, `abs_deviation_le169:560`,
`abs_splitM4/Mk_sub_main169:635/661`, `KMNCharRemainder169:722`),
`Phase170NotAvgCheb.lean` ($\ell=3$, mod-6 AP, `CubicCharSumSmall170:457`),
`Phase172RemainderSplit.lean` (`kummerDev172:133`,
`KummerCharRemainder172:160`), `Phase174ConductorGroup.lean`
(`sum_eq_sum_primitive_of_lift174:454`),
`research/phase169/*.md`, `research/phase170/*.md`. Overlap check:
`research/wall1_leads/LEADS_OBSTRUCTIONS.md` L2/L3 and
`research/breakthrough/IDEA_D_meta.md` I7 already *note* the
$a=4$ symmetries/signed count in prose; they are **not formalized in Lean**,
and they do not cover the items below marked CANON/CLASS/STRATA.

**Honesty labels used throughout.**
[SPEC] = provable from the current `powResidueVal169_spec` alone.
[CANON] = needs the strengthened canonical character of R1.
[LIT] = standard mathematics, **absent from Mathlib** (searched:
no cubic/general power reciprocity, no Eisenstein integers, no Kronecker
symbol as Dirichlet character, no ray class groups; `HeckeCharacter.LFunction`
exists in Mathlib only as *definitions*,
`Mathlib/NumberTheory/NumberField/HeckeLFunction.lean:125-130`, no theorems).
[EVID] = numerical evidence only (script in §Evidence), never proof.

**Notation.** $\ell$ odd prime $\ge3$; $p$ prime, $2\ell\mid p-1$, $p\nmid a$;
$m=(p-1)/(2\ell)$; $\chi_{p,\ell}$ the intended order-$2\ell$ character of
$\mathbf F_p^\times$ with $z_p(a)=\chi_{p,\ell}(a)$;
$\varepsilon_p(a)=z_p(a)^\ell\in\{\pm1\}$,
$w_p(a)=z_p(a)^2\in\mu_\ell$;
$N=\#\mathtt{apFinset169}\ X\ \ell\ E$;
$N_{\rm split}(a)=\#\{p:z_p(a)=1\}=\#\{p:a^m=1\text{ in }\mathbf F_p\}$.

---

## 0. Headline structural flaw: $\|S_j\|$ is choice-dependent, signed sums are not

`powResidueVal169 p ℓ a` is `Classical.choose (exists_powResidueVal169 p ℓ a)`.
Its spec [SPEC] is only: $z^{2\ell}=1$; $z=1\iff a^m=1$ in `ZMod p`;
$a=4\Rightarrow z^\ell=1$.

**Countermodel to any stronger reading.** Replace each value by
$z'_{p,a}=z_{p,a}^{u_{p,a}}$ with $\gcd(u_{p,a},2\ell)=1$ chosen *depending
on $(p,a)$*. All three spec clauses are preserved:
$(z^u)^{2\ell}=1$; $z^u=1\iff z=1$ (since $\operatorname{ord}z\mid2\ell$ and
$\gcd(u,2\ell)=1$); $(z^u)^\ell=(z^\ell)^u=1$ for $a=4$.
Hence **no** multiplicative law in $a$, no value of $z^\ell$ for general $a$,
and no individual norm $\|S_j\|$ is determined by the spec. The generator
of $(\mathbf F_p)^\times$ used in the proof of
`exists_powResidueVal169` (`isCyclic_iff_exists_zpowers_eq_top`, line 173)
is chosen once per *invocation*, i.e. per $(p,a)$; nothing in the tree
proves the same generator is used for different $a$, let alone a choice
coherent in $p$.

What *is* canonical [SPEC]:
$S_0=N$; $N_{\rm split}(a)$ (only the predicate $z=1$ is used);
$\sum_{j=0}^{2\ell-1}z_p^{\,j}=2\ell\cdot\mathbf 1_{z_p=1}$ summed over $p$;
$\|z_p\|=1$ from $z^{2\ell}=1$, hence $\overline{z^j}=z^{-j}$ and
$\overline{S_j}=S_{2\ell-j}$ ($j\ne0$); for $a=4$, $z^\ell=1$ pointwise,
hence $S_{j+\ell}=S_j$.

[EVID] ($\ell=3$, $a=4$, $X=500$, least-primitive-root generator):
$N=45$, $N_{z=1}=15$, but the $\omega/\omega^2$ split is $27/3$ instead of
the Chebotarev-coherent $15/15$; $\|S_1\|\approx20.8$ for that choice.
$N_{z=1}$ is canonical; $\|S_1\|$ is not. (In Galois terms: for
$p\equiv1\;(6)$ the Frobenius in $\operatorname{Gal}(\mathbf Q(\zeta_3,\sqrt[3]2)/\mathbf Q)\cong S_3$
lies in $A_3$, and the two nontrivial rotations are *conjugate* in $S_3$ —
Chebotarev itself cannot distinguish $\omega$ from $\omega^2$; only a
coherent choice of prime ideal above $p$ can, cf. R10.)

**Consequence.** `KummerCharRemainder172` as stated (a sum of norms
$\|S_j\|$ over the hidden `Classical.choose` values) is a definite
proposition about an unspecified choice function. It cannot be proved or
refuted from `powResidueVal169_spec`, and any reciprocity argument
necessarily fails at the first step ("$z_p(k)/z_p(4)=\dots$") until the
values are canonicalized. This motivates R1, and the canonical
reformulations R2–R3 which avoid individual $z_p$ values altogether.

---

## Ranked ideas

### R1. Canonical character family: one generator per $p$, multiplicativity in $a$

- **Description.** Replace the per-$(p,\ell,a)$ existential choice by a
  single generator $g_p$ of $(\mathbf F_p)^\times$ for each prime $p$
  (junk otherwise), fixed once. With $\zeta_{2\ell}=e^{2\pi i/(2\ell)}$,
  $g_p^{\,t}=a$ ($t$ unique mod $p-1$), set
  $\chi_{p,\ell}(a)=\zeta_{2\ell}^{\,t}$.
  Then, for $p\nmid ab$, $2\ell\mid p-1$ [CANON, all elementary]:
  $\chi(ab)=\chi(a)\chi(b)$ (additivity of $t$ mod $p-1$ works since
  $\zeta_{2\ell}^{\,p-1}=1$); $\chi(a^r)=\chi(a)^r$;
  $\chi(4)=\chi(2)^2$; the *same* $t$ serves all $\ell\mid(p-1)/2$
  (cross-$\ell$ coherence of the discrete log);
  $\varepsilon_p(a):=z_p(a)^\ell=\bigl(\frac{a}{p}\bigr)$ the quadratic
  symbol ($z^\ell=(-1)^t$, and $t$ even $\iff a$ is a square in
  $\mathbf F_p^\times$; Mathlib bridge: `quadraticChar` on `ZMod p`,
  `Mathlib/NumberTheory/LegendreSymbol/QuadraticChar/Basic.lean:119`,
  `quadraticCharFun_eq_pow_of_char_ne_two:87`,
  `legendreSym.eq_pow`); $w_p(a):=z_p(a)^2$ is the $\ell$-power symbol,
  multiplicative in $a$; $\operatorname{ord}z_p(a)$ is the canonical
  quantity $\min\{d\mid2\ell:a^{(p-1)/d}=1\}$.
  All Phase 169 downstream theorems (`splitIndicator169`,
  `elemSplit_M4/Mk_complex169`, deviation bounds) use only the old spec,
  so they reprove verbatim once the new definition is shown to satisfy it.
- **Why NEW.** Nothing in Phases 169–174 states or proves multiplicativity,
  the value of $z^\ell$ for general $a$, or constancy of the generator in
  $a$; §0 shows the current spec *cannot*. This is the prerequisite for
  R4/R6/R7/R8 and for any reciprocity statement.
- **Impact.** Foundational: converts $S_j$ from choice artifacts into
  genuine character sums $\sum_p\chi_{p,\ell}(a)^j$ with
  $\chi_{p,\ell}$ a homomorphism in $a$. Does not by itself bound anything.
- **Effort.** M.
- **Exact next Lean step.** In a new file importing `Phase169AvgCheb`:
  ```lean
  noncomputable def gen169 (p : ℕ) : (ZMod p)ˣ := Classical.choose ...
    -- from ZMod.isCyclic_units_prime (hp : p.Prime), junk if ¬p.Prime
  noncomputable def dlog169 (p : ℕ) (u : (ZMod p)ˣ) : ℕ := Classical.choose ...
    -- unique t ∈ Finset.range (p-1), (gen169 p)^t = u, for p prime
  noncomputable def powResidueValC169 (p ℓ : ℕ) (a : ℤ) : ℂ := ...
  theorem powResidueValC169_spec ... -- same three clauses as :282
  theorem powResidueValC169_mul ...  -- χ(a*b) = χ(a)*χ(b), IsUnit a, IsUnit b
  theorem powResidueValC169_pow_l ... -- z^ℓ = ((quadraticChar (ZMod p)) a : ℂ)
  ```
  then a drop-in lemma `powResidueValC169_eq169` is *false* in general —
  instead reprove `splitIndicator169` for the `C` version and re-run the
  Phase 169 chain, or (cleaner) keep the name `powResidueVal169` and
  replace its definition, checking the ~30 downstream uses by `lake build`.

### R2. Signed exact reformulation: replace the norm sum by split-count deviations

- **Description.** The norm step in `abs_deviation_le169` (line 560) is a
  pure triangle-inequality loss. The identities
  `elemSplit_M4_complex169`/`elemSplit_Mk_complex169` are *exact*:
  $$
  \text{split}_4=\tfrac1\ell N_{\rm AP}+\tfrac1{2\ell}
    \sum_{j\in I_4}S_j^4,\qquad
  \text{split}_k=\tfrac1{2\ell}N_{\rm AP}+\tfrac1{2\ell}
    \sum_{j\ne0}S_j^k .
  $$
  Taking absolute values *before* splitting over $j$ gives deviations
  with the single signed terms $\bigl|\frac1{2\ell}\sum_{I_4}S_j^4\bigr|$
  and $\bigl|\frac1{2\ell}\sum_{j\ne0}S_j^k\bigr|$, and orthogonality
  $\sum_{j<2\ell}z^j=2\ell\mathbf1_{z=1}$ identifies these *exactly* [SPEC]:
  $$
  \tfrac1{2\ell}\sum_{j\in I_4}S_j^4=\frac{\ell N_1-N}{\ell}
    =N_1-\frac N\ell,\qquad
  \tfrac1{2\ell}\sum_{j\ne0}S_j^k=N_k-\frac N{2\ell},
  $$
  where $N_1=\#\{p\in\text{AP}:2\text{ is an }\ell\text{-th power mod }p\}$
  (for $a=4$: $z\in\mu_\ell$, $z^2=w$, and $w=1\iff z=1$ since $\ell$ odd;
  note $N_1$ is the split count in the *subfield*
  $\mathbf Q(\zeta_\ell,2^{1/\ell})$, with no $k$-dependence except the
  exception set) and $N_k=\#\{p:a=k\text{ splits}\}$.
  Both signed sums are real integers — canonical, choice-free.
  New hypothesis `KummerSignedRemainder`: $\sum_\ell
  \bigl(|N_1(\ell)-N(\ell)/\ell|+|N_k(\ell)-N(\ell)/(2\ell)|\bigr)
  \le C X/(\log X)^2$ (with the $N$'s on the respective AP finsets).
  New master: `APDeviationHyp172 + KummerSignedRemainder →
  CorrectedAveragedChebotarev169 → UBAveragedHypFour`, by replaying
  `corrected169_of_KMNCharRemainder169` with signed deviation lemmas in
  place of `abs_split_pair_le169`. Corollary at $\ell=3$:
  $\sum_{j\in\{1,2,4,5\}}S_j=4\operatorname{Re}S_1$ [SPEC], so
  `CubicCharSumSmall170` may be replaced by the single real bound
  $\|\operatorname{Re}S_1\|\le X/(100\log X)$ in `splitM4_three_ge170`.
- **Why NEW.** Lean: Phases 169/172 carry the norm form everywhere;
  `abs_deviation_le169` is the only deviation lemma and it splits over $j$.
  (Prose: wall1 L2/L3 and IDEA_D I7 note the $\ell=3$/$a=4$ signed count;
  the $a=k$ signed identity, the signed *master variant*, and the
  choice-freeness observation are new even in prose.)
- **Impact.** High and immediate: the signed hypothesis is *strictly
  weaker* than `KummerCharRemainder172`
  ($\bigl|\sum S_j\bigr|\le\sum\|S_j\|$), canonical (§0), and is exactly
  (modulo the already-split AP-defect and the negligible exceptions of
  `sum_exc_le169`) the corrected Chebotarev statement itself — i.e. it
  stops asking for $2\ell-2$ separate phase sums to be small and asks
  only for the two split-count deviations that the downstream master
  actually consumes. It does **not** prove the remainder; it restates the
  terminal package with the weakest hypothesis the exact identities allow.
- **Effort.** S.
- **Exact next Lean step.**
  ```lean
  theorem kummerCharSum169_conj (hℓ...) : conj (kummerCharSum169 X ℓ a E j)
      = kummerCharSum169 X ℓ a E (2*ℓ - j)          -- ‖z‖=1 from z^(2ℓ)=1
  theorem kummerCharSum169_four_add_ℓ ...            -- S_{j+ℓ}=S_j for a=4
  theorem sum_I4_eq169 : ∑ j ∈ I4, kummerCharSum169 X ℓ 4 E4' j
      = 2*(ℓ * N1 - N)                               -- via elemCard orthogonality
  theorem abs_splitMk_sub_main_signed169 ...         -- replaces :661, no j-split
  def KummerSignedRemainder172 (k : ℤ) : Prop := ...
  theorem corrected169_of_signed172 ...              -- replay of :873
  ```

### R3. Frobenius class counts: the canonical 4-atom refinement (ZMod conditions only)

- **Description.** For $p$ in the AP finset and $p\nmid a$, define
  $A_1=[a^{(p-1)/\ell}=1]$, $A_2=[a^{(p-1)/2}=1]$, $A_0=[a^{(p-1)/(2\ell)}=1]$
  in `ZMod p` — no $z_p$ choices at all. The four atoms
  $$
  \text{split}=(A_0),\quad \text{quad}=(A_1\wedge\neg A_2),\quad
  \text{even}=(A_2\wedge\neg A_1),\quad \text{odd}=(\neg A_1\wedge\neg A_2)
  $$
  are the Frobenius conjugacy classes of
  $E_{a,\ell}=\mathbf Q(\zeta_{2\ell},a^{1/2\ell})$
  $=\mathbf Q(\zeta_\ell,a^{1/2\ell})$ (note $\mathbf Q(\zeta_{2\ell})
  =\mathbf Q(\zeta_\ell)$ for odd $\ell$) with trivial cyclotomic part:
  $\operatorname{Gal}(E/\mathbf Q)\cong C_{2\ell}\rtimes(\mathbf Z/2\ell)^\times$,
  classes $\{0\},\{\ell\}$, even-nonzero, odd-coprime-to-$\ell$.
  Generic densities conditional on $p\equiv1\;(2\ell)$ [LIT, degeneracies
  governed by the tree's degree formula
  `finrank_KMN_eq_arithComplete`]: $1/(2\ell),\,1/(2\ell),\,( \ell-1)/(2\ell),\,
  (\ell-1)/(2\ell)$; for $a=4$ only split/even survive with densities
  $1/\ell,(\ell-1)/\ell$.
  Orbit (Galois-trace) sums are canonical integers and are linear
  combinations of the atom counts [CANON; the $w=1$/$\varepsilon=1$
  parts are choice-free already]:
  $\sum_{j'\ne0}T_{j'}=\ell N_{w=1}-N$,
  $\sum_{\text{odd }j}S_j=\ell\,(N_{\rm split}-N_{\rm quad})$,
  $U_0=\sum_p\varepsilon_p=2N_{\varepsilon=1}-N$ (see R6).
  Moreover each atom count is a difference of *split-completely counts in
  subfields*
  $E\supset\mathbf Q(\zeta_\ell,a^{1/\ell})\supset\mathbf Q(\zeta_\ell)$
  and $\mathbf Q(\zeta_{2\ell},\sqrt a)$:
  $N_{w=1}=N_{\rm split}+N_{\rm quad}$ is the $\mathbf Q(\zeta_\ell,a^{1/\ell})$
  split count inside the AP set, $N_{\varepsilon=1}=N_{\rm split}+N_{\rm even}$
  the $\mathbf Q(\zeta_{2\ell},\sqrt a)$ one. So a `KummerClassRemainder`
  hypothesis (the three non-split atom deviations, $\ell$-summed,
  $O(X/\log^2X)$) implies R2's signed hypothesis by triangle inequality,
  is strictly stronger than R2 but strictly weaker and canonical versus
  the norm form, and its individual pieces are exactly the quantities
  that a (quantitative) prime-ideal theorem for the subfields
  $E$, $\mathbf Q(\zeta_\ell,a^{1/\ell})$, $\mathbf Q(\zeta_{2\ell},\sqrt a)$
  would produce — the tree's `PrimeIdealTheoremHyp` machinery
  (`Phase77WienerIkehara.lean:995`, general $K$, conditional on
  continuation+nonvanishing, qualitative only) is shaped for precisely
  split-completely counts in a fixed field.
- **Why NEW.** No class/atom notion exists in Phases 169–174; the
  $z_p$-value distribution is treated as if canonical. The
  subfield-difference identification and the $\mathbf Q(\zeta_{2\ell})
  =\mathbf Q(\zeta_\ell)$ simplification are not recorded anywhere in the tree.
- **Impact.** Medium-high: gives the *correct canonical target* between
  R2 and the norm form, phrased entirely with `ZMod p` power conditions
  (hence formalizable without R1), and aligns the remainder with fields
  already in the tree (Phases 53–97 KMN subfields, Phase 90 counting,
  Phase 77 conditional PIT). Still needs a quantitative, $\ell$-uniform
  PIT/Chebotarev to discharge — honestly not a proof.
- **Effort.** M (definitions + partition + signed identities); L for any
  analytic discharge.
- **Exact next Lean step.**
  ```lean
  def kummerAtom169 (p ℓ : ℕ) (a : ℤ) : Fin 4 := ...  -- from the three ZMod tests
  theorem apFinset_partition169 : apFinset169 X ℓ E =
      splitFinset ∪ quadFinset ∪ evenFinset ∪ oddFinset  -- disjoint
  def KummerClassRemainder172 (k : ℤ) : Prop := ...    -- atom deviations summed
  theorem KummerSignedRemainder172_of_class172 ...     -- linear combos, §R2
  ```

### R4. Isolate the quadratic stratum $j=\ell$ ($U_0$): the only term dualizable today

- **Description.** [CANON] For $a=k$ nonsquare, $S_\ell^k=\sum_p\varepsilon_p(k)
  =\sum_{p\le X,\,p\equiv1\,(2\ell)}\bigl(\frac{k}{p}\bigr)$.
  By quadratic reciprocity $\bigl(\frac{k}{p}\bigr)=\chi_k(p)$ for
  $p\nmid2k$, where $\chi_k$ is the Kronecker character of
  $\mathbf Q(\sqrt k)$, a Dirichlet character mod $m_k=|\operatorname{disc}
  \mathbf Q(\sqrt k)|\le4|k|$ depending only on $k$.
  Hence $U_0(\ell)$ is a *fixed-modulus* twisted AP sum — the only one of
  the $2\ell-1$ terms in $S^k$ of which this is true. Route:
  AP orthogonality mod $2\ell$ (`psiAP_eq_sum_char`, Phase 135, $\psi$-form)
  $\Rightarrow$ sums $\psi(X,\chi_k\psi)$ over $\psi\bmod 2\ell$
  $\Rightarrow$ Phase 174 conductor grouping (conductors of $\psi$ divide
  $2\ell$: $1,2,\ell$; there are no primitive characters mod $2\ell$ for
  odd $\ell$) $\Rightarrow$ primitive $\chi_k\psi$ of conductor
  $q\mid\operatorname{lcm}(2\ell,m_k)$ $\Rightarrow$ `BVChi166` for
  $\ell\le$ `levelCut172` (adjusting the cut by the fixed factor $m_k$).
  Large $\ell$: trivial bound (Phase 172 `apFinset169_card_le172`)
  $|U_0(\ell)|\le N(\ell)\le X/(2\ell)+1$, and
  $\sum_{\ell>\rm cut}(2\ell)^{-1}|U_0(\ell)|
  \lesssim\sum X/\ell^2+\sum 1/\ell\ll X/(\log X)^2$ eventually —
  convergent precisely because this stratum has *one* term, unlike the
  full norm sum. Caveat: if $k$ is a rational square, $\chi_k$ is
  principal, $U_0=N(\ell)$, and the contribution is
  $\asymp (X/\log X)\sum_\ell\frac1{2\ell(\ell-1)}\asymp X/\log X\gg
  X/(\log X)^2$ — the norm remainder is then false at this scale
  (cf. Phase 169 header); assume $k\notin(\mathbf Q^\times)^2$
  (true for the live $k=6,10$).
- **Why NEW.** Phase 169 mentions in one clause that "$j=\ell$ is the
  quadratic character sum" and then bundles it into the norm hypothesis;
  Phases 170/172 never isolate it, and no twisted-$\pi\leftrightarrow\psi$
  conversion for $\sum_{p\equiv1(2\ell)}\chi_k(p)$ exists in the tree.
- **Impact.** Medium: removes exactly one of $2\ell-1$ terms, but it is
  the *only* stratum provable from machinery already in the tree
  (BV + grouping + conversion), and it validates the stratification
  viewpoint (R6) on a real instance. The remaining $T/U_{j\ne0}$ terms
  are untouched — stated honestly.
- **Effort.** M (twisted two-sided $\pi\leftrightarrow\psi$ conversion is
  the one genuinely new lemma; its skeleton is Phase 176's
  `integral_abel_dev_le176` with coefficients $\Lambda(n)\chi(n)$).
- **Exact next Lean step.**
  ```lean
  theorem kummerCharSum169_at_ℓ_eq_quad ...  -- [CANON] S_ℓ = Σ ε_p  (needs R1)
  noncomputable def kroneckerChar (k : ℤ) : DirichletCharacter ℂ m_k := ...
    -- Mathlib has no Kronecker symbol: build from legendreSym + qr, m_k ≤ 4|k|
  theorem twisted_pi_le_psi ...   -- |Σ_{p≡1(2ℓ)} χ(p)| ≤ √X + (2/log X)|ψ(X,χ·avg)|
  theorem U0_stratum_bound172 : ∃ C X₀, ∀ X≥X₀,
    (∑ ℓ ∈ levelRange169 X, (2ℓ)⁻¹ * ‖kummerCharSum169 X ℓ k Ek' ℓ‖) ≤ ...
  ```

### R5. Common exception set / common AP finset for $a=4$ and $a=k$

- **Description.** Put $E_{\rm com}=E4'\cup Ek'$. By `E4'_subset`
  ($E4'\subseteq\{2,\ell\}$, Phase 97:872) and `Ek'_subset`
  ($Ek'\subseteq\{2,\ell\}\cup\operatorname{pf}(k)$, :887),
  $|E_{\rm com}|\le2+\omega(k)$ uniformly in $\ell$.
  On the common finset `apFinset169 X ℓ E_com`, both $z_p(4)$ and $z_p(k)$
  are defined for the *same* $p$'s, enabling pointwise identities
  (R6/R7). Cost of switching: $|S_j^{\rm orig}-S_j^{\rm com}|
  \le|E_{\rm com}\setminus E|\le2+\omega(k)$ per $j$; weighted per level
  $\le2+\omega(k)$; summed over $\le2\sqrt X\log X$ levels
  (`card_levelRange169_le`, Phase 169:760) it is
  $O_k(\sqrt X\log X)\ll X/(\log X)^2$. Hence the common-set version of
  `KummerCharRemainder172` (and of R2/R3) is equivalent at the target
  scale, with constant depending only on $\omega(k)$.
- **Why NEW.** Phases 169/172 always keep the two finsets separate; no
  common-set lemma exists (grep: no `E4' ∪ Ek'` usage). Without it, every
  $S^4$–$S^k$ comparison has mismatched index sets.
- **Impact.** Low alone, but it is S-effort glue that R3/R6/R7 all need.
- **Effort.** S.
- **Exact next Lean step.**
  ```lean
  theorem kummerCharSum169_sub_common_le ... :
    ‖kummerCharSum169 X ℓ a E j - kummerCharSum169 X ℓ a (E4' ℓ k ∪ Ek' ℓ k) j‖
      ≤ ((E4' ℓ k ∪ Ek' ℓ k).card : ℝ)
  theorem KummerCharRemainder172_common_iff ...  -- via card_levelRange169_le
  ```

### R6. CRT strata: everything reduces to $T_j$ ($\ell$-symbol) and $U_j$ (quadratic twist)

- **Description.** [CANON] $\mu_{2\ell}\cong\mu_2\times\mu_\ell$ via
  $z\mapsto(z^\ell,z^2)=(\varepsilon,w)$, with explicit inverse
  $z=\varepsilon\cdot w^{(\ell+1)/2}$ (check: exponents
  $\ell+2\cdot\frac{\ell+1}2=2\ell+1\equiv1$). Define, on a common AP
  finset (R5),
  $T_j=\sum_p w_p^{\,j}$, $U_j=\sum_p\varepsilon_p w_p^{\,j}$ ($j\in\mathbf Z/\ell$).
  Then [algebraic identity, no analysis]:
  even $j=2j'$: $S_{2j'}=T_{j'}$;
  odd $j$: $S_j=U_{cj}$ with $c=(\ell+1)/2$ (a permutation of
  $\mathbf Z/\ell$, $\{j=\ell\}\leftrightarrow U_0$);
  $S_{j+\ell}$ swaps the strata. Hence
  $$
  \sum_{j\ne0}\|S_j^k\|=\sum_{j'=1}^{\ell-1}\|T_{j'}\|
    +\sum_{j'\in\mathbf Z/\ell}\|U_{j'}\|,
  $$
  and for $a=4$ ($\varepsilon\equiv1$) $U_j=T_j$, recovering the R2 orbit
  factor: $\sum_{I_4}\|S_j^4\|=4\sum_{j\le(\ell-1)/2}\|S_j^4\|$ [SPEC].
  Field content: $T_j$ lives over $\mathbf Q(\zeta_\ell,k^{1/\ell})$
  (degree $\ell(\ell-1)$ generic), $U_{j\ne0}$ over
  $\mathbf Q(\zeta_\ell,k^{1/2\ell})$ (degree $2\ell(\ell-1)$), $U_0$ is R4.
  Stratum-wise hypotheses (separate $T$- and $U$-remainders with their
  own fields) are strictly more modular than the bundled norm form.
- **Why NEW.** The $\gcd(j,2\ell)$-stratification and the
  $z=\varepsilon w^{(\ell+1)/2}$ factorization appear nowhere in
  Phases 169–174 (which treat all $j\ne0$ uniformly); wall1 L3 covers
  only the $a=4$ collapse.
- **Impact.** Medium: exact bookkeeping that (i) isolates R4, (ii) shows
  the $T$-stratum is an $\ell$-symbol problem over $\mathbf Q(\zeta_\ell)$
  only (no $2\ell$), (iii) makes the $a=4$ case a corollary. No bounds proved.
- **Effort.** M (needs R1+R5).
- **Exact next Lean step.**
  ```lean
  theorem powResidueValC169_CRT ... -- z = z^ℓ * (z^2)^((ℓ+1)/2)
  noncomputable def kummerT169 ... ; noncomputable def kummerU169 ...
  theorem kummerCharSum169_eq_TU ... -- both parities, common finset
  theorem norm_sum_eq_TU169 ...      -- the displayed identity
  ```

### R7. Ratio twist $S^k$ vs $S^4$: exact formula, special cases, and a counterexample

- **Description.** [CANON+R5] $z_p(k)=z_p(4)\cdot r_p$ with
  $r_p=\chi_p(k/4)=\chi_p(k)\chi_p(4)^{-1}$ (in $\mathbf F_p$).
  Hence $S_j^k=\sum_p z_p(4)^j r_p^{\,j}$: a *twist* of the $a=4$ sum by
  the symbol of $k/4$. Exact special cases:
  (a) $k/4\in(\mathbf Q^\times)^{2\ell}$: $r_p\equiv1$, $S^k=S^4$;
  (b) $k/4=m^\ell$: $r_p=\varepsilon_p(m)$, a quadratic twist of $S^4$;
  (c) $k/4=m^2$: $\varepsilon_p(k)=1$, all sums live in $\mu_\ell$.
  Componentwise (writing $k=\pm2^s t$, $t$ odd):
  $z_p(k)=z_p(2)^s z_p(t) z_p(-1)^{\rm sign}$ with
  $z_p(-1)=(-1)^{(p-1)/(2\ell)}$, a character of $p\bmod 4\ell$ —
  fixed-modulus in $p$; the hard parts are $z_p(2),z_p(t)$.
  **Counterexample to any blanket reduction:** $\ell=3$, $k=6$:
  $k/4=3/2$ is not a $d$-th power in $\mathbf Q^\times$ for any
  $d\mid6$, $d>1$ (prime $3$ has exponent $1$), and [EVID] the ratios
  $r_p$ take all six values in $\mu_6$ already for $p\le$ a few hundred.
  For the live families $k=6,10,2\cdot3^e,2^s\cdot3$ (Phase 183) the
  ratio is genuinely joint in $(2,k_{\rm odd})$; case (a)/(b) applies
  only to $k$ of the form $4^c\cdot(\text{power})$, **not** to the
  terminal corollaries.
- **Why NEW.** The ratio/twist viewpoint and its exact scope (a)–(c)
  are absent from the tree; Phase 169 treats $M4$ and $Mk$ sums as
  unrelated indices into the same definition.
- **Impact.** Low for general $k$ (reformulation only); medium for
  special $k$ (powers of $2$ times powers), where $S^k$ becomes a
  quadratic twist of $S^4$ and one hypothesis serves both. Recorded
  mainly to *prevent* a false general claim.
- **Effort.** S for the algebra (given R1); L for any analytic use.
- **Exact next Lean step.**
  ```lean
  theorem powResidueValC169_ratio ... -- z_p(k) = z_p(4) * χ_p(k/4)
  theorem kummerCharSum169_eq_twist ... -- S^k_j = Σ z_p(4)^j * r_p^j, common finset
  theorem twist_special_b ...          -- k = 4*m^ℓ case: r_p = ε_p(m)
  ```

### R8. Parseval over $j$: norm hypothesis $\leftrightarrow$ $L^2$ equidistribution of values

- **Description.** [SPEC for the identity, given any fixed choice of
  $z_p$'s] Orthogonality over $j$ gives, for $N_v=\#\{p:z_p=v\}$,
  $$
  \sum_{j=0}^{2\ell-1}|S_j|^2=2\ell\sum_{v\in\mu_{2\ell}}N_v^2,\qquad
  \sum_{j\ne0}|S_j|^2=2\ell\sum_v\Bigl(N_v-\frac{N}{2\ell}\Bigr)^2 .
  $$
  Hence by Cauchy–Schwarz
  $\sum_{j\ne0}\|S_j\|\le\sqrt{(2\ell-1)\cdot2\ell\sum_v(N_v-N/2\ell)^2}$,
  and an $L^2$-equidistribution hypothesis on the value counts
  (per level, summed in $\ell$) implies the norm form up to the
  displayed $\sqrt\ell$ losses. [EVID] verified exactly at
  $\ell=3,a=4,X=500$: both sides $5778$.
  Caveats, honestly: (i) $N_v$ for $v\ne1$ is canonical only after R1
  *and* a coherent-in-$p$ choice (R10) — with arbitrary choices the
  identity holds but equidistribution is meaningless;
  (ii) per-$\ell$ GRH-Chebotarev bounds on each $N_v-N/2\ell$ summed
  over $\ell\le\sqrt X\log X$ still diverge (conductor
  $\log|\mathrm{disc}|\sim\ell\log\ell$ per level, cf. IDEA_A #9);
  Parseval changes the *shape* of the needed hypothesis (variance
  instead of pointwise), it does not supply $\ell$-averaging.
  The canonical $L^2$ analogue on R3 atoms is
  $\sum_{\text{atoms}}(\text{dev})^2$, dual to orbit sums.
- **Why NEW.** No second-moment/Parseval identity over the $j$-index
  exists in Phases 169–174 (Phase 131a Parseval is over Dirichlet
  characters mod a fixed $q$, a different object).
- **Impact.** Low-medium: a clean equivalence of *forms* of the
  hypothesis; potentially useful if a future approach bounds variances
  (e.g. via large sieve over $\ell$) rather than individual $S_j$.
- **Effort.** S for the identity; L for any application.
- **Exact next Lean step.**
  ```lean
  theorem sum_norm_sq_kummerCharSum169 ... :
    ∑ j ∈ Finset.range (2*ℓ), ‖kummerCharSum169 X ℓ a E j‖^2
      = 2*ℓ * ∑ v ∈ μ_{2ℓ} finset, (N_v : ℝ)^2   -- via Finset.sum_comm + geom sums
  ```

### R9. Order-of-$a$ valuation reformulation and the large-$\ell$ tail (Hooley-type question)

- **Description.** Splitting is a condition on orders:
  $a^{(p-1)/(2\ell)}=1\iff\operatorname{ord}_p(a)\mid(p-1)/(2\ell)$
  $\iff v_q(\operatorname{ord}_p(a))\le v_q(p-1)-v_q(2\ell)$ for all $q$;
  in particular for $q=\ell$: $v_\ell(\operatorname{ord}_p(a))
  <v_\ell(p-1)$. For fixed $p$, the levels $\ell$ that can occur are the
  prime divisors of $(p-1)/2$ — at most $\omega(p-1)$ of them, and at
  most $2$ of them exceeding the cut $\sqrt X/(\log X)^3$ for large $X$
  (product of three such primes exceeds $X$). The signed tail
  $\sum_{\ell>\rm cut}|N_1(\ell)-N(\ell)/\ell|$ therefore needs, beyond
  $\sum_{\ell>\rm cut}N(\ell)/\ell\ll X/(\log X)^2$ (trivial, convergent),
  a bound $\sum_{\ell>\rm cut}N_1(\ell)\ll X/(\log X)^2$ for the sparse
  pair count $\#\{(p,\ell):\ell>\rm cut,\ 2\ell\mid p-1,\
  \operatorname{ord}_p(2)\mid(p-1)/\ell\}$ — a Hooley-style problem
  (cf. Hooley's GRH Artin work): inclusion–exclusion/Möbius over the
  $\ell$-part of $\operatorname{ord}_p(2)$ converts it to counts of
  $p\mid2^{d}-1$ with $d\mid(p-1)/\ell$, i.e. Bang/Zsigmondy-flavoured
  (the tree has Bang-type results, Phases 139/142/143, but not this
  averaged form). **Gap stated plainly:** no such tail bound is known
  in the tree, and the Möbius conversion has not been carried out even
  on paper here; this is a research direction, not a lemma.
- **Why NEW.** The tree never swaps the $(\ell,p)$ summation or uses
  $\operatorname{ord}_p(a)$ valuations for the Kummer sums (Phase 128
  uses $\operatorname{ord}$ only in the $2$-part/levelPred machinery).
- **Impact.** Potentially medium for the *signed* form (R2), where the
  large-$\ell$ tail is the visible obstruction after per-$\ell$
  Chebotarev; currently speculative.
- **Effort.** L.
- **Exact next Lean step.** First the unconditional reformulation only:
  ```lean
  theorem split_iff_ord_dvd169 ... -- a^((p-1)/(2ℓ))=1 ↔ ord_p(a) ∣ (p-1)/(2ℓ)
  theorem pairs_large_ell_le ...   -- #{(p,ℓ): ℓ>cut, 2ℓ∣p-1} ≤ 2π(X)  (trivial)
  ```
  then a paper computation (evidence labelled) of
  $\sum_{\ell>\rm cut}N_1(\ell)$ at $\ell=3$-style scale before any Lean.

### R10. Pilot: $\ell=3$ cubic reciprocity in Eisenstein integers $\to$ Hecke sum over $\mathbf Q(\omega)$

- **Description.** [LIT] For $\ell=3$, $K=\mathbf Q(\omega)$,
  $\omega=e^{2\pi i/3}$, $\mathbb Z[\omega]$ Euclidean (norm
  $N(a+b\omega)=a^2-ab+b^2$; coordinate rounding gives
  $N(\text{error})\le\tfrac34<1$, so the Gaussian-integer proof pattern
  copies). Let $\pi$ be a *primary* prime element ($\pi\equiv2\bmod3$),
  $N\pi=p\equiv1\;(3)$, and $(\alpha/\pi)_3\in\mu_3$ the cubic residue
  symbol via the fixed embedding $\mathbb Z[\omega]\hookrightarrow\mathbf C$.
  Cubic reciprocity for primary $\alpha,\beta$ coprime to $3$:
  $(\alpha/\beta)_3=(\beta/\alpha)_3$ (plus supplementary laws for
  units and $\lambda=1-\omega$). For $a=2$ (inert, primary prime
  element): $(2/\pi)_3=(\pi/2)_3=\pi\bmod2\in\mu_3(\mathbf F_4)$; hence
  $2$ is a cubic residue mod $p$ iff the primary $\pi\mid p$ satisfies
  $\pi\equiv1\bmod2$ — a *ray-class condition in* $\mathbb Z[\omega]$,
  not a rational congruence: $p=7,43$ are both $\equiv7\;(36)$ yet
  $2$ is a nonresidue mod $7$ and a residue mod $43$ [proved in tree:
  `two_pow_two_mod7_ne_one170`, `two_pow_fourteen_mod43_eq_one170`;
  checked here also mod $36$]. Corollary (correct form of the prompt's
  "character sum mod $\ell^2$" hope): **no function of $p\bmod M$**
  (any fixed rational $M$) decides $(2/p)_3$ — the dual object is a
  Hecke character sum $\sum_{N\pi\le X}\chi(\pi)$ over primary prime
  elements of $\mathbf Q(\omega)$ of conductor dividing $(2)$ (resp.
  $(k)$ for general $a$ coprime to $3$, via factoring $(a)$ in
  $\mathbb Z[\omega]$). Mathlib hook: `NumberField.HeckeCharacter`
  and `HeckeCharacter.LFunction` are *defined*
  (`HeckeLFunction.lean:39,125`) with local factors, but the file
  contains no Euler-product theorem, continuation, nonvanishing, or
  prime-ideal theorem; the project likewise has no Hecke $PNT$.
  For $a=4$: $(4/\pi)_3=(2/\pi)_3^2$, no new input.
- **Why NEW.** Phase 170 records cubic reciprocity as absent and stops
  at the mod-9 counterexample; the Eisenstein-Euclidean + primary +
  $(2/\pi)=(\pi/2)$ reduction to a *named Hecke prime-ideal hypothesis
  over $\mathbf Q(\omega)$* (replacing `CubicCharSumSmall170`) is not
  formulated anywhere in the tree.
- **Impact.** Medium as a pilot: proves the dualization identity for
  $\ell=3$ and isolates the exact missing analytic theorem (fixed
  field, fixed conductor — the friendliest case). Does not discharge
  anything unconditionally.
- **Effort.** L (Euclidean Eisenstein integers S–M by copying
  `Mathlib/NumberTheory/Zsqrtd/GaussianInt.lean`; symbol API +
  supplementary/reciprocity for the specific prime $2$ M–L; Hecke $PNT$
  over $\mathbf Q(\omega)$ XL, absent).
- **Exact next Lean step.**
  ```lean
  def EisensteinInt := ℤ × ℤ  -- a + bω, ω²+ω+1=0; or adjoin ℤ {ω} ≤ ℂ
  instance : EuclideanDomain EisensteinInt := ...  -- norm a²-ab+b², rounding ≤3/4
  def cubicSymbol (α π : EisensteinInt) : ℂ := ... -- via ZMod p identification
  theorem cubic_two_eq170 (π : EisensteinInt) (hπ : Primary π) ... :
      cubicSymbol 2 π = cubicSymbol π 2   -- = π mod 2 ∈ μ₃(𝔽₄)
  def HeckePNTOverQuadOmega170 : Prop := ...  -- named replacement hypothesis
  ```

### R11. General-$\ell$ reciprocity in $\mathbf Q(\zeta_\ell)$: valid math, do not attempt beyond $\ell=3$

- **Description.** [LIT] Kummer reciprocity in $\mathbf Q(\zeta_\ell)$
  dualizes $(a/\mathfrak p)_\ell$ to $\mathfrak p$ modulo
  $a\cdot\lambda^{2\ell-3}$ ($\lambda=1-\zeta_\ell$), i.e. to a Hecke
  character over $\mathbf Q(\zeta_\ell)$ of conductor norm roughly
  $|a|^{\ell-1}\ell^{\,2\ell-3}$ (via $\log N\lambda^{2\ell-3}$).
  Obstructions to formalization/​payoff: (i) $\mathbb Z[\zeta_\ell]$ is
  not a UFD for $\ell\ge23$ (class number of $\mathbf Q(\zeta_{23})$ is
  $3$) — element reciprocity must be replaced by the ideal/Hilbert-symbol
  form; Mathlib has $\mathcal O_K=\mathbb Z[\zeta_n]$
  (`IsCyclotomicExtension.ringOfIntegers`,
  `Mathlib/NumberTheory/NumberField/Cyclotomic/Basic.lean:836`) but no
  ray class groups and no class-field correspondence for number fields
  (searched: `RayClass`, 0 hits); (ii) the conductor grows doubly fast
  in $\ell$, while the remainder needs uniformity over
  $\ell\le\sqrt X\log X$ — even a proved reciprocity leaves an
  $\ell$-aspect analytic problem strictly harder than R9;
  (iii) coherent choices of $\mathfrak p\mid p$ depend on $a$
  (ray condition mod $a$), so $S^4$ and $S^k$ cannot be simultaneously
  dualized with one choice (cf. §0) — only the canonical orbit sums of
  R3 dualize unambiguously (sum over all $\mathfrak p\mid p$ = trace).
  Verdict: record the statement, formalize only the $\ell=3$ pilot (R10).
- **Why NEW.** As a *recorded negative* with the conductor computation
  $(\ell-1)\log|a|+(2\ell-3)\log\ell$ and the per-$a$ coherence clash;
  Phase 169 says only "no power reciprocity in Mathlib".
- **Impact.** Negative/clarifying. **Effort.** XL. **Next step:** none
  beyond R10; if revisited, first prove the conductor-growth bound
  $\log\mathfrak f_{\ell,a}\ge(2\ell-3)\log\ell$ on paper to confirm
  (ii) quantitatively.

### R12. Gauss-sum/Stickelberger factorization — considered and rejected

- **Description.** For a character $\chi$ of $\mathbf F_p^\times$ and the
  standard additive character $\psi_p$,
  $\sum_x\chi^j(x)\psi_p(ax)=\chi^{-j}(a)\tau(\chi^j)$ with
  $|\tau|=\sqrt p$ (Mathlib: `gaussSum` API,
  `Mathlib/NumberTheory/JacobiSum/Basic.lean`, norm for primitive
  $\chi$ in `LSeries/Nonvanishing.lean`). Summing over $p\le X$ trades
  $\chi_p(a)^j$ for $\tau(\chi_p^{-j})^{-1}\sum_{x<p}\chi_p^{-j}(x)
  e^{2\pi i ax/p}$: the Gauss sums $\tau(\chi_{p,\ell}^j)$ live in the
  varying fields $\mathbf Q(\zeta_p,\zeta_{2\ell})$ and are governed by
  Stickelberger/Gross–Koblitz (prime-ideal factorization at primes
  above $\ell$), not by any fixed-modulus condition in $p$; and
  $\chi_p^{-j}(x)$ for fixed integer $x$ is again the symbol $(x/p)$ —
  the same problem, with a $\sqrt p$ loss on top. No factorization
  $\tau(\chi_p)\cdot(\text{Dirichlet character of }p\bmod \ell^2)$
  exists. The identity itself is S-effort to formalize and worthless
  for the remainder.
- **Why NEW.** As an explicit checked negative (the prompt's Gauss-sum
  suggestion), with the reason. **Impact:** saves a phase. **Effort:** —
  **Next step:** none.

---

## Evidence (labelled, not proof)

`uv run python` script (discrete logs via least primitive roots;
$\ell=3$): (1) $p=7,43$ both $\equiv7\pmod{36}$,
$2^{(p-1)/3}\equiv4\not\equiv1\pmod7$ vs $\equiv1\pmod{43}$;
(2) $a=4$, $X=500$: value distribution $\{1:15,\omega:27,\omega^2:3\}$,
Parseval identity $5778=5778$ exact, orbit sum
$\sum_{I_4}S_j=2(3N_1-N)=0$ at this $X$, norm-sum orbit identity
$\sum_{I_4}\|S_j\|=4\|S_1\|$ ($83.138\ldots$ both sides);
(3) $a=6$: ratios $z_p(6)/z_p(4)$ attain all six values of $\mu_6$
(first $40$ primes $\equiv1\;(6)$); (4) $a=6$, $\ell=3$, $p\le200$:
canonical atom counts $\{$split $2$, quad $3$, even $6$, odd $10\}$
vs generic expectations $\approx(3.5,3.5,7,7)$ — sanity only.

## Best 3

1. **R2 (signed reformulation, S).** Immediate, unconditional, and it
   repairs the target: the downstream master never needed
   $\sum_j\|S_j\|$, only the two real signed deviations; the signed
   hypothesis is choice-free (§0) and strictly weaker. Do this first,
   bundled with the $\ell=3$ $\operatorname{Re}S_1$ corollary.
2. **R1 (canonical character, M).** The prerequisite for every further
   algebraic step (R4/R6/R7/R8, reciprocity): one generator per $p$,
   multiplicativity in $a$, $z^\ell=\bigl(\frac{a}{p}\bigr)$. Without it
   the sums $S_j$ are not well-defined mathematical objects beyond
   §0's canonical combinations.
3. **R4 (quadratic stratum $U_0$, M).** The only stratum that existing
   machinery (quadratic reciprocity + Phase 174 grouping + BV +
   Phase 176 conversion skeleton) can actually discharge, with a
   convergent trivial tail; it also proves the stratification (R6/R3)
   viewpoint on a concrete piece. R3 (class counts) is the natural
   companion to R2 and should be formalized alongside it; R10 is the
   only reciprocity pilot worth attempting.
