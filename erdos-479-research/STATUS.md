# Erdős Problem 479 — Research Status (Phase 1, Phase 2 & Phase 3)

**Overall Status:** `PARTIAL RESULTS`

**Last Updated:** 2026-12-06 (Phase 3 — Multi-Prime Structure, Barriers & Reductions)

> **Honesty Gate:** Erdős Problem 479 (`erdos_479` / `Erdos479Statement`) remains **`OPEN`** for general $k \in K_{\mathrm{remaining}} = \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$. All algebraic, polynomial (Capelli), exponential-shift, linear-order-bridge, fixed-exponent-pool, and Carmichael/order-aligned routes have been rigorously obstructed or reduced to the exact multi-prime / two-prime discrete-log distribution bottlenecks formalized in `ClosingReductions.lean`.

## Current Theorem & Verification Status
- **Target Theorem (`Erdos479Statement`):** `OPEN` for $k \in K_{\mathrm{remaining}}$.
- **Branch:** `erdos-479-phase3` (branched from verified Phase 2 `erdos-479-phase2` commit `f729dad`).
- **Lean Toolchain (`ProofGen`):** `leanprover/lean4:v4.36.0` (Mathlib `v4.36.0`).
- **Full Project Build:** `lake build` (`6534 jobs`) verified at `exit 0`, zero errors, zero `sorry` warnings.
- **Axiom Footprint (`#print axioms`):** Verified `[propext]`, `[propext, Quot.sound]`, or `[propext, Classical.choice, Quot.sound]` across all **59** audited declarations in `ProofGen.Erdos479` (`erdos-479-research/formal/AxiomAudit.lean`); zero `sorryAx`, zero custom axioms.

## New Phase 3 Verified & Formalized Theorems
- **Track A (`TwoPrimeStructure.lean`):**
  - `A_two_pow_two_pow_omegaO_eq_two`: $(A(2^{2^s}) \cap \{n : \omega_o(n) = 2\})$ is infinite for **every** $s \ge 0$ (extending Phase 2's $k=2$ Aurifeuillean family to $k = 4, 16, 256, \dots$).
  - `finite_fixed_cofactor_prime_ne_two_pow_exp`: fixed-cofactor finiteness refined to any $k \in \mathbb{Z}$ and $M \ge 1$ with $2^M \neq k$ (covering $k = 2^i$ whenever $M \neq i$).
  - `peel_aligned_prime_dvd_two_pow_sub`, `finite_mem_A_of_order_aligned_outside_support`, `finite_mem_A_of_equal_order_outside_support`: Carmichael / order-aligned outside-support finiteness barrier for $k \notin \{0, -1\} \cup \{2^i : i \ge 0\}$ (ruling out equal-order families and AGP-style Carmichael alignments $Q \equiv 1 \pmod{\operatorname{lcm}_{p\mid Q} \operatorname{ord}_p(2)}$).
  - `finite_two_pow_equal_order_odd_primes`: equal-order odd-prime solutions in $A(2^i)$ are finite whenever $i$ is not a power of $2$.
- **Track B (`MultiPrimeExtensions.lean`):**
  - `odd_prime_pow_dvd_two_pow_mul_sub_iff` & `adjoin_composite_odd_iff`: exact prime-power & composite odd adjoining iff ($p^e \mid 2^{M p^e} - k \iff p \mid 2^M - k \wedge p^e \mid k^{p-1} - 1$), correcting naive LTE claims.
  - `pow_modEq_self_mem_A_iff_orderOf`: exact characterization $k^Q \equiv k \pmod n \iff \operatorname{ord}_{\operatorname{oddPart}(n)}(k) \mid Q - 1$ for $n \in A(k)$, $Q \ge 1$.
  - `unbounded_orderOf_k_mod_oddPart_of_infinite`: for $k \notin \{-1, 0, 1\}$, $\operatorname{ord}_{\operatorname{oddPart}(n)}(k) \to \infty$ along every infinite subset of $A(k)$.
  - `H_adjoin_implies_infinite`: gap-free conditional reduction from multi-prime adjoining existence to `(solutionSet k).Infinite`.
- **Track C / Obstructions (`StructuralBarriers.lean`):**
  - `two_adic_descent_neg_two_pow_empty`: no $2^a p^b q^c \in A(-2^{2^a})$ ($b, c \ge 1$).
  - `gcd_orderOf_dvd_of_mem_A_two_pow` & `gcd_orderOf_dvd_of_mem_A_neg_two_pow`: $\gcd(\operatorname{ord}_p(2), \operatorname{ord}_q(2)) \mid (2^a - i)$ (resp. $2(2^a - i)$), ruling out unbounded-$\gcd$ / equal-order two-prime constructions for $A_{=2}(\pm 2^i)$ ($i$ not a power of $2$ for $+2^i$, all $i \ge 1$ for $-2^i$).
  - `finite_mem_A_of_linear_order_dvd`: no linear-exponent cyclotomic bridge $\operatorname{ord}_{\operatorname{oddPart}(n)}(2) \mid A n + B$ on $K_{\mathrm{remaining}}$.
  - `finite_mem_A_of_bounded_order_exponent`: fixed-$L$ prime-pool collapse (regardless of residue $R \bmod L$) for $k \notin \{0, -1\} \cup \{2^i : i \ge 0\}$.
- **Track D (`ClosingReductions.lean`):**
  - `adjoin_two_primes_iff`, `H_pair_implies_infinite`, and `erdos_479_reduced_to_remaining` (reducing `Erdos479Statement` strictly to $\mathcal{H}_{\mathrm{adjoin}}(k) \vee \mathcal{H}_{\mathrm{pair}}(k)$ on $K_{\mathrm{remaining}}$).

## Informal Obstructions Documented in Phase 3 (`research/phase3/informal_obstructions.md`)
- **Capelli Polynomial-Factor Obstruction:** Every irreducible factor $D(X)$ of $2^r X^d - k$ ($k \in K_{\mathrm{remaining}}$) has $\deg D \ge d/B(k)$ and $d/m' \le B'(k)$, forcing $|D(2^u)| > n$ for large $n$.
- **Exponential-Factor Obstruction:** For $n = M(2^u - \varepsilon)$ to satisfy $(2^u - \varepsilon) \mid 2^n - k$ algebraically or with small remainder forces $k = \pm 2^r$.
- **Bounded-Fraction Cyclotomic Obstruction:** Fixed rational order fractions $d_p = m u$ with $p \mid 2^{c u + a} - k$ yield only finitely many primes for $k \in K_{\mathrm{remaining}}$.
- **$\Omega(n^2 / \log |u|)$ Order Lower Bound for $n \mapsto 2^n - k$:** For $k = 2^a u$ ($|u| \ge 3$ odd), $\operatorname{ord}_{2^{n-a} - u}(2) = \Omega(n^2/\log|u|)$, contrasting with $2(n-1) = O(n)$ in Ngai–Lam–Wong ($k = -2$).

## Independent Referee Status
- **Referee A (Informal Proof & Mathematical Reconstruction):** `APPROVED` (reconstructed all Phase 3 theorems and verified Capelli / exponential-factor / $\Omega(n^2/\log|u|)$ obstructions).
- **Referee B (Adversarial Audit):** `PASS` (re-verified after committing [informal_obstructions.md](research/phase3/informal_obstructions.md) and updating `C-034`/`C-036`; zero formal or edge-case defects).
- **Referee C (Lean Kernel & Trust-Base):** `APPROVED` (`lake build` 6534 jobs, `AxiomAudit.lean` 59 declarations, standard axioms only, zero forbidden markers).
