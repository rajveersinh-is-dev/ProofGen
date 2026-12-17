# Phase 7 — Track A: Unbounded Outside-Order-Index Constructions

## 1. Central Target & Phase 6 Starting Point

For fixed $k \in K_{\mathrm{remaining}} = \mathbb{Z} \setminus (\{0, -1, 1\} \cup \{\pm 2^i : i \ge 1\})$, Phase 6 proved:
- `orderOf_k_mod_oddPart_eq_outsideOrderIndex`: $\forall n \in A(k),\; \mathrm{ord}_{n_{\mathrm{odd}}}(k) = X(n) = \Lambda(n)/\gcd(\Lambda(n), n)$.
- `infinite_A_iff_unbounded_outsideOrderIndex`: $(A(k)).\mathrm{Infinite} \iff \forall B \in \mathbb{N},\; \exists n \in A(k),\; B < X(n)$.

The Phase 7 Track A task was to find an unconditional mechanism generating $n \in A(k)$ with arbitrarily large $X(n)$ for fixed $k \in K_{\mathrm{remaining}}$.

---

## 2. Phase 7 Proved & Verified Results (Track A)

### A.1 Quadratic Character Exclusion (`legendre_two_mul_k_eq_one_of_odd_dvd_mem_A`)
- **Classification**: **Proved mathematically and formally verified** ([Phase7UnboundedLiftAndTrackE.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7UnboundedLiftAndTrackE.lean))
- **Statement**: For any odd $k \in \mathbb{Z}$ (`k % 2 = 1`), odd prime $p$, and $p \mid n \in A(k)$:
  $$((2k : \mathbb{Z}) : \mathrm{ZMod}\; p)^{(p - 1)/2} = 1.$$
- **Mechanism**: Since $k$ is odd, $n$ is odd (`n = 2m + 1`), so $2k \equiv (2^{m+1})^2 \pmod p$. By Fermat's Little Theorem, $(2k)^{(p-1)/2} \equiv (2^{m+1})^{p-1} \equiv 1 \pmod p$.
- **Significance**: Half of all primes—specifically every prime with Legendre symbol $\left(\frac{2k}{p}\right) = -1$—are permanently excluded from dividing any element of $A(k)$, sharpening Phase 6's `odd_prime_not_dvd_mem_A_of_v2_ord_ne`.

### A.2 Order Divisibility Lower Bound (`orderOf_k_dvd_outsideOrderIndex`)
- **Classification**: **Proved mathematically and formally verified** ([Phase7UnboundedLiftAndTrackE.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7UnboundedLiftAndTrackE.lean))
- **Statement**: For all $n \in A(k)$ and odd prime $p \mid n$, $\mathrm{ord}_p(k) \mid X(n)$ (via `ZMod.castHom` and `orderOf_k_mod_oddPart_eq_outsideOrderIndex`).
- **Implication**: Forcing $X(n) \to \infty$ is equivalent to producing $n \in A(k)$ divisible by odd primes $p$ whose `orderOf (k : ZMod p)` (or LCM thereof) grows without bound.

### A.3 Prime-Witness Non-Existence for Aligned Constructions (`prime_dvd_k_sub_two_of_prime_aligned`, `prime_dvd_k_sub_two_of_prime_pow_aligned`)
- **Classification**: **Proved mathematically and formally verified** (repaired/audited in [ReductionAudit.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/ReductionAudit.lean))
- **Statement**: For $k \ne 2$, any odd prime power $p^e$ aligned at exponent $s$ ($p^e \mid 2^s - k$ and $p^e \equiv s \pmod{\mathrm{ord}_{p^e}(2)}$) must satisfy $p \mid k - 2$. Thus aligned single-prime-power witnesses are finite.

---

## 3. Analysis of Construction Strategies & Compatibility Obstructions

| Strategy Investigated | Necessary / Sufficient Condition | Prime-Existence / Compatibility Bottleneck | Status |
|---|---|---|---|
| **Single-prime boosting** (`m * p^e ∈ A k`) | $e \le v_p(k^{\mathrm{ord}_p(k)} - 1)$ (`single_prime_exponent_le_factorization`) | Terminates at finite valuation cap for every odd $p$ | **Blocked (Provably Finite)** |
| **Fixed-cofactor single prime** (`m * p ∈ A k`) | $p \mid 2^m - k$ and $p \equiv 1 \pmod{X(m)}$ (`mem_A_mul_prime_iff`) | Fixed $m$ bounds $p \le |2^m - k|$; recursive extension requires primes $q \mid 2^m - k$ with $q \equiv 1 \pmod{X(m)}$ | **Unresolved Obligation** |
| **Local-before-prime CRT** ($n \equiv r_i \pmod{\mathrm{ord}_{p_i}(2)}$ & $p_i \mid n$) | Consistent CRT system mod $\mathrm{lcm}(p_i, \mathrm{ord}_{p_i}(2))$ | Exponents $e_i$ on $p_i$ are capped (`single_prime_exponent_le_factorization`); adjoining fresh $q$ adds new divisor constraint $q \mid 2^n - k$ | **Unresolved Obligation** |
| **Composite squarefree block** (`GoodBlockStep k m Q`) | $\mathrm{ord}_{m_{\mathrm{odd}}}(k) \mid Q - 1$ and $\forall p \mid Q, p \mid 2^{m(Q/p)} - k$ | Joint divisor + congruence constraint on $Q$ has no unconditional prime/divisor supply theorem | **Unresolved Obligation** |
| **Non-coprime seed lifting** ($2^a \cdot M$) | Requires $2^a \mid k$ ($a \le v_2(k)$ is bounded!) | Cannot grow $a \to \infty$ for $k \ne 0$; all growth must come from $M = n_{\mathrm{odd}}$ | **Blocked on $2$-part** |

---

## 4. Exact Remaining Track A Bottleneck

**Unresolved Obligation**: For fixed $k \in K_{\mathrm{remaining}}$, no known theorem proves the existence of arbitrarily large $n \in A(k)$ with $B < X(n)$ without assuming an Artin/Wieferich/Zsigmondy prime-divisor equidistribution property (either $p \mid 2^m - k$ with $p \equiv 1 \pmod{X(m)}$ or reciprocal pairs $p \mid 2^q - k,\, q \mid 2^p - k$).
