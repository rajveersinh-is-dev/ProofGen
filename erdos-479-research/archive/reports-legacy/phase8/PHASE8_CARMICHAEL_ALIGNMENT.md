# Phase 8 — Carmichael-Order & Alignment Route (`Track D`)

## 1. Audit of Phase 7 Criterion

In [Phase7UnboundedLiftAndTrackE.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7UnboundedLiftAndTrackE.lean):
- `carmichael_alignment_mem_A`: If `Odd n`, `(n : ℤ) ∣ 2^s - k`, and for every odd prime power `p^e ∣ n` (`1 ≤ e`), `orderOf (2 : ZMod (p^e)) ∣ Int.natAbs ((n : ℤ) - s)`, then `n ∈ A k`.
  - **Audit finding**: Sound and exact; `Int.natAbs ((n : ℤ) - s)` safely handles $s > n$. Logically, `d ∣ |n - s|` is identical to `n ≡ s [MOD d]`, so `carmichael_alignment_mem_A` is the `natAbs` restatement of `mem_A_of_dvd_and_orderAlign` (`ReductionAudit.lean`). Moreover, by `orderOf_two_zmod_dvd_of_dvd`, the hypothesis across all $p^e \mid n$ is equivalent to the single condition $\mathrm{ord}_n(2) \mid |n - s|$.
- `finite_carmichael_alignment_s_one`: Proves `{n : ℕ | Odd n ∧ (n : ℤ) ∣ 2 - k}.Finite` whenever `k ≠ 2`.
  - **Audit finding**: Sound, and does not use the Carmichael alignment hypothesis at all—it holds for divisors of $2^s - k$ at any fixed $s$ with $k \neq 2^s$.

---

## 2. New Phase 8 Theorems (`Phase8SeedAndObstructions.lean`)

1. **`finite_carmichael_alignment_fixed_s`**:
   For **every** fixed $s \in \mathbb{N}$ with $k \neq 2^s$, `{n : ℕ | Odd n ∧ (n : ℤ) ∣ 2^s - k}.Finite`. Hence any infinite Carmichael-aligned sequence must have $s_t \to \infty$.
2. **`exists_aligned_s_iff_mem_A`**:
   For any odd $n \in \mathbb{N}$,
   $$\bigl(\exists s \in \mathbb{N},\; (n : \mathbb{Z}) \mid 2^s - k \land \forall p^e \mid n,\; \mathrm{ord}_{p^e}(2) \mid |n - s|\bigr) \iff n \in A(k).$$
   Thus existential alignment over $s$ adds no constructive leverage beyond membership in $A(k)$ itself (explaining `odd_k_NAPUnbounded_iff_infinite`).

---

## 3. Candidate Construction Attempts & Exact Proof Gaps

Computational checks in [carmichael_and_divisor_probe.py](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/carmichael_and_divisor_probe.py) ([carmichael_divisor_results.json](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase8/computational/carmichael_divisor_results.json)) and algebraic analysis tested three non-circular construction routes:

1. **Whole-value alignment ($n_t = \mathrm{oddPart}(2^{s_t} - k_0)$)**:
   Works for $k = -1, s_t = 3^t$ (`expFamSeq_neg_one_three_pow`) because $2^{s_t} \equiv -1$ collapses $\mathrm{ord}_{n_t}(2) \mid 2 s_t$. For $k_0 \in K_{\mathrm{remaining}}$, $2^{s_t} \equiv k_0 \pmod{n_t}$ gives no upper bound on $\mathrm{ord}_{n_t}(2)$, so $\mathrm{ord}_{n_t}(2) \mid n_t - s_t$ only occurs in accidental small cases where $s_t \in A(k_0)$ and $(2^{s_t} - k_0)/s_t$ factors favorably (e.g., $k = -5, s = 7, 2^7 + 5 = 7 \cdot 19$).
2. **Prime-power-first CRT alignment**:
   Fixing odd prime powers $p_i^{e_i}$ first and solving CRT for $s_t \equiv e_i \pmod{\mathrm{ord}_{p_i^{e_i}}(2)}$ alongside $s_t \equiv n \pmod{\mathrm{ord}_{p_i^{e_i}}(2)}$ eliminates $s_t$ identically ($n \equiv e_i$), collapsing back to the direct CRT equations for $n \in A(k_0)$ (`two_pow_mul_prod_prime_pow_mem_A_iff_orderOf`).
3. **Prescribed-exponent subset-product alignment**:
   Choosing $s_t \to \infty$ first requires finding a composite divisor $n_t = \prod_{p \in S} p^{e_p} \mid 2^{s_t} - k_0$ ($|S| \ge 2$, since prime powers are finitely capped by `prime_dvd_k_sub_two_of_prime_pow_aligned` and `single_prime_exponent_le_factorization`) satisfying $n_t \equiv s_t \pmod{\mathrm{lcm}_{p \in S} \mathrm{ord}_{p^{e_p}}(2)}$. Because $2^{s_t} - k_0$ is non-cyclotomic, neither $\omega(2^{s_t} - k_0) \ge 2$ nor subset-product order alignment can be proved unconditionally.

**Exact Proof Gap**: A non-circular constructive theorem supplying infinitely many $(s_t, n_t)$ with $n_t \mid 2^{s_t} - k_0$ and $\mathrm{ord}_{n_t}(2) \mid |n_t - s_t|$ without choosing $s_t \equiv n_t \pmod{\mathrm{ord}_{n_t}(2)}$ from an already-known $n_t \in A(k_0)$.
