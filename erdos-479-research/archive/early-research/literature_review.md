# Literature and Novelty Review — Erdős Problem 479

## 1. Problem Origin and Exact Statement

- **Author:** Ronald L. Graham (posed in P. Erdős and R. L. Graham, 1980)
- **Title:** *Old and New Problems and Results in Combinatorial Number Theory*, Monographie No. 28 de L'Enseignement Mathématique, Geneva, 1980, p. 96.
- **Status:** Open conjecture (`OPEN`).
- **Primary Web Reference:** T. F. Bloom, *Erdős Problem #479*, `https://www.erdosproblems.com/479` (last edited 2025-12-03, accessed 2026-12-06).
- **Exact Formal Statement:** `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/479.lean` (commit `e1528c85e79cbeb98f16943eeef9079c068c79e7`):
  ```lean
  theorem erdos_479 : ∀ᵉ (k : ℤ) (k ≠ 1),
      { n : ℕ | (2 : ℤ) ^ n ≡ k [ZMOD (n : ℤ)] }.Infinite
  ```
- **Statement Notes:**
  - $k = 1$ is excluded because $A(1) = \{1\}$: for any $n > 1$, letting $p$ be the smallest prime factor of $n$, $2^n \equiv 1 \pmod p$ implies $\operatorname{ord}_p(2) \mid n$, while $\operatorname{ord}_p(2) < p$ forces $\operatorname{ord}_p(2) = 1$, i.e. $p \mid 1$, contradiction (recorded on OEIS Wiki `$2^n \bmod n$` by Max Alekseyev, 2011).
  - In `479.lean`, `n : ℕ` ranges over all natural numbers; for $n = 0$, `Int.ModEq 0 a b` means $a = b$, and since $2^0 = 1 \neq k$ when $k \neq 1$, $0$ is never in the set.

---

## 2. Known Infinite Cases and Audited Proofs

### 2.1 $k = 0$ (Trivial)
- **Statement:** $A(0) = \{2^m : m \ge 0\}$ (OEIS `A000079`).
- **Hypotheses:** $k = 0$.
- **Proof:** For $n = 2^m$ ($m \ge 1$), $2^m \le 2^{2^m}$ since $m \le 2^m$, hence $2^m \mid 2^{2^m}$. ($n = 1$ also gives $1 \mid 2^1$.)
- **Verification Status:** Elementary; straightforward to formalize.

### 2.2 $k = 2$ (Fermat's Little Theorem / Mersenne Recursion)
- **Statement:** $A(2)$ contains all odd primes (and $1, 2$), hence is infinite (OEIS `A015919`).
- **Proof:** For any odd prime $p$, $2^{p-1} \equiv 1 \pmod p$, so $2^p \equiv 2 \pmod p$. Also Alekseyev's recursion $n \in A(2) \implies 2^n - 1 \in A(2)$ gives composite solutions.
- **Verification Status:** Elementary; Euclid's infinitude of primes gives infinitude.

### 2.3 $k = -1$ (Novák Numbers, OEIS `A006521`)
- **Authors / Sources:**
  - Named after Břetislav Novák; cited as known in Erdős–Graham (1980, p. 96, attributed to unpublished Graham–Lehmer–Lehmer).
  - A. Kalmynin, *On Novák numbers*, *Sb. Math.* **209** (2018), no. 4, 520–541; arXiv:`1611.00417`.
- **Statement:** $A(-1) = \{n \ge 1 : n \mid 2^n + 1\}$ is infinite; in fact $3^m \in A(-1)$ for all $m \ge 0$, and Kalmynin proves $\#\{n \le x : n \mid 2^n + 1\} \gg \exp(c(\log\log\log x)^2)$.
- **Proof Sketch ($3^m \in A(-1)$):** By Lifting-The-Exponent (or direct induction), $3^{m+1} \mid 2^{3^m} + 1$ for all $m \ge 0$: base $m = 0$ gives $3 \mid 3$; inductive step uses $2^{3^{m+1}} + 1 = (2^{3^m} + 1)(2^{2\cdot 3^m} - 2^{3^m} + 1)$ and the second factor is $\equiv 1 - (-1) + 1 = 3 \equiv 0 \pmod 3$.
- **Verification Status:** Independently checked; elementary inductive proof ready to formalize.

### 2.4 $k = -2$ (Problem 323, *Mathematical Excalibur*, 2009)
- **Authors:** Problem 323 in *Mathematical Excalibur* **14** (2009), no. 2, p. 3 (solution by Chung Ping Ngai, Lam Cho Ho, Wong Ka Fai; edited by Kin Y. Li et al.). OEIS `A006517`.
- **URL:** `https://www.math.ust.hk/excalibur/v14_n2.pdf` (downloaded and inspected directly).
- **Exact Statement:** There are infinitely many positive integers $n$ such that $n \mid 2^n + 2$.
- **Proof Mechanism (Stronger Coupled Invariant!):** Define $n$ to be *good* if $n$ is even, $n \mid 2^n + 2$, and $n - 1 \mid 2^n + 1$. Base $n = 2$ is good. If $n$ is good, then $m = 2^n + 2$ is even (twice an odd integer) and $n \mid m$, so $m = n j$ with $j$ odd; also $m - 1 = 2^n + 1 = (n - 1) k$ with $k$ odd. Factoring $a^t + 1$ for odd $t$ yields $m = 2(2^{n-1} + 1) \mid 2(2^{(n-1)k} + 1) = 2^m + 2$ and $m - 1 = 2^n + 1 \mid 2^{nj} + 1 = 2^m + 1$.
- **Important Audit Observation:** Without the auxiliary invariant $n - 1 \mid 2^n + 1$, the map $n \mapsto 2^n + 2$ FAILS: e.g. $n = 946 \in A(-2)$, yet $2^{946} + 2 \notin A(-2)$ (verified computationally).
- **Verification Status:** Primary PDF inspected and proof independently verified.

### 2.5 $k = 2^i$ for all $i \ge 1$ (Graham–Lehmer–Lehmer / Quanyu Tang, Dec 2025)
- **Author / Title:** Quanyu Tang, *A Note on Erdős Problem #479: Infinitude of the Sets $A(2^i)$ and Related Results*, December 2025 manuscript.
- **Source URL:** `https://github.com/QuanyuTang/Erdos-Problem-479-Note/blob/main/A_note_on_Erdos_Problem_479.tex` (downloaded and inspected directly).
- **Exact Theorem:** For every integer $i \ge 1$, $A(2^i)$ is infinite.
- **Proof Mechanism:** Fix $i \ge 1$, write $i = 2^s \prod_{j=1}^t q_j^{e_j}$ ($q_j$ distinct odd primes). Set $d_j = \operatorname{ord}_{q_j^{e_j}}(2)$, $g_j = \gcd(d_j, i)$, $m_j = d_j / g_j$, $L = \operatorname{lcm}(m_1, \dots, m_t)$. For any prime $p \equiv 1 \pmod L$ with $p \nmid i$ (infinitely many by Dirichlet's theorem on primes in arithmetic progressions), $n = ip$ satisfies:
  - $p \mid 2^{ip} - 2^i$ by Fermat's Little Theorem ($2^p \equiv 2 \pmod p$),
  - $2^s \mid 2^i \mid 2^n - 2^i$,
  - $q_j^{e_j} \mid 2^{i(p-1)} - 1$ since $m_j \mid p - 1 \implies d_j \mid i(p-1)$.
  Since $\gcd(i, p) = 1$, $ip \mid 2^{ip} - 2^i$.
- **Audit Notes:** Proof is completely rigorous. Notably, Mathlib already contains Dirichlet's theorem on primes in arithmetic progressions (`Nat.forall_exists_prime_gt_and_modEq` / `Nat.setOf_prime_and_modEq_infinite` — exact name to be verified in Mathlib v4.36.0), OR one can check whether an elementary proof avoiding Dirichlet exists (e.g. prime factors of cyclotomic polynomials $\Phi_L(2^?)$ or Euclid-style primes $\equiv 1 \pmod L$ via $\Phi_L(x)$!). Wait: elementary infinitude of primes $\equiv 1 \pmod L$ IS in Mathlib or elementary via $\Phi_L$!
- **Verification Status:** Primary `.tex` inspected and proof independently verified.

### 2.6 $k = -2^i$ for all $i \ge 1$ (`mnn31/erdos-lean`, Lean 4 proof)
- **Author / Source:** `mnn31/erdos-lean`, `ErdosLean/Erdos479.lean` (commit `1b13018b741a8b89ec0e6ec797f1c935d6b97fd2`), linked from `formal-conjectures/479.lean` (`erdos_479.variants.neg_two_pow`).
- **Exact Statement:** $\forall i \ge 1, \{n \in \mathbb{N} : 2^n \equiv -2^i \pmod n\}$ is infinite.
- **Proof Mechanism:**
  - Proves Bang's theorem for base $2$: for all $N \ge 2$ with $N \neq 6$, there exists prime $p$ with $\operatorname{ord}_p(2) = N$ (using $\Phi_N(2)$, LTE for $p^2 \nmid \Phi_N(2)$, and cyclotomic size bounds $(x-1)^{\varphi(m)} < \Phi_m(x) \le (x+1)^{\varphi(m)}$).
  - Applies this to $N = 2(n - i)$ starting from seed $n = 2^i$ (maintaining invariant $n \mid 2^n + 2^i$, $2i \le n$, $n > 0$, $n \neq i + 3$).
  - Then $p \mid 2^{n-i} + 1$ and $2(n-i) \mid p - 1$, giving $p > n$ and $np \mid 2^{np} + 2^i$.
- **Audit Scope:** Covers ONLY $k = -2^i$ for $i \ge 1$. Wait — note that $k = -1 = -2^0$ is $i = 0$ (not covered by $i \ge 1$, though covered separately by Novák numbers).
- **Verification Status:** Primary Lean file downloaded and read completely; mathematical logic verified.

### 2.7 Other Related Identities
- **Max Alekseyev (OEIS Wiki `2^n mod n`, 2016–2017):**
  If $n \in A(c)$, then $m = 2^r(2^n - 1)$ satisfies $2^m \equiv 2^{2^r(c-1)} \pmod m$ for $c \ge 2$ (or $c = 1, r = 0$).
  - **Relevance:** Maps $A(c)$ into $A(2^{2^r(c-1)})$ — shifts the target residue $c$ exponentially rather than keeping $k$ fixed (except $c = 2, r = 0$, which fixes $2$).
  - **Phase 2 Boundary Audit:** For $c = 1, r \ge 1$, the map fails because $n = 1 \in A(1)$ yields $m = 2^r$, yet $2^r \nmid 2^{2^r} - 1$. Formalized with the exact guard $2 \le c \vee r = 0$ in `alekseyev_map_mem_A` (`Recurrences.lean`).

### 2.8 Two-Prime Base-2 Pseudoprimes ($k = 2$, $\omega_o(n) = 2$)
- **Classical Results (N. G. W. H. Beeger, *Amer. Math. Monthly*, 1951; A. Schinzel, *Bull. Acad. Polon. Sci.*, 1962; A. Rotkiewicz):**
  It is a classical result that there are infinitely many base-2 Fermat pseudoprimes $n = pq$ with two distinct odd prime factors (including via Aurifeuillean factorizations of $2^{4m+2} + 1$).
- **Phase 2 Lean 4 Realization (`A_two_omegaO_eq_two_infinite`):** Gives a completely self-contained elementary proof via $2^{2\ell} + 1 = L_\ell R_\ell$ for primes $\ell \ge 7$, avoiding Bang/Zsigmondy or Dirichlet by proving $25 \nmid 2^{2\ell} + 1$ directly via $4^{10} \equiv 1 \pmod{25}$.

---

## 3. Summary of Open State & Phase 2 Attribution Separation

As of December 2025 (Quanyu Tang's survey and `erdosproblems.com/479`):
- **Known infinite $A(k)$:** $k \in \{0, -1, 2^i, -2^i : i \ge 1\}$ (note $-2$ is $i = 1$ in $-2^i$).
- **Open for ALL other fixed $k \in \mathbb{Z} \setminus \{1\}$**, including $k = 3, -3, 5, 6, -6, 7, 9, 10, 12, \dots$.

### Phase 2 Attribution Audit
- **Prior Literature (Explicitly Credited):**
  - Erdős–Graham (1980), Novák numbers & Kalmynin (2018), *Math. Excalibur* Vol. 14 No. 2 Problem 323 ($k = -2$), Quanyu Tang (Dec 2025, $k = 2^i$), `mnn31/erdos-lean` ($k = -2^i$), Beeger–Schinzel–Rotkiewicz (infinitely many 2-prime base-2 pseudoprimes), and Max Alekseyev / OEIS Wiki (`oeis_2n_mod_n.txt`, recording `A(1) = {1}`, `4700063497 ∈ A(3)`, the shift identity, and sequences `A128122` (`6611474 ∈ A(6)`), `A051447` (`2228071 ∈ A(9)`), `A128123` (`16666 ∈ A(10)`), `A128124` (`167716 ∈ A(12)`)).
- **Established / Unified / Formalized in This Project:**
  - Universal non-triviality ($\forall k \neq 1, \exists n > 1 \in A(k)$) formalized in `LocalObstructions.lean`.
  - Complete one-odd-prime iff classification (`A_le_one_infinite_iff`) and `A_{\le 1}(-1) = \{3^m\}` (`mem_A_neg_one_omegaO_le_one_iff`).
  - Parameterized arbitrary-$\omega_o$ infinitude (`A_neg_one_omegaO_eq_infinite` for all $r \ge 1$) and `A_{=2}(2^{2^s p^e})` (`A_two_pow_mul_odd_prime_pow_omegaO_eq_two`).
  - Finite-support-plus-one-prime-power & two-prime-growth barriers (`finite_mem_A_of_primeFactors_sdiff_card_le_one`, `two_primes_gt_of_infinite_subset_A`).
  - Exact multi-prime adjoining iff (`adjoin_squarefree_finset_iff`) & formal Lean proofs that the OEIS witnesses `16666 ∈ A(10)` and `167716 ∈ A(12)` strictly bypass single-prime dead ends (`bypass_ten_witness`, `bypass_twelve_witness`).
