# Phase 10 — Direct Fixed-Parameter Seed Search (Programme B)

Synthesizes [`w1b_progB_direct_even.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1b_progB_direct_even.md), [`w2_deepen_odd_direct.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave2/w2_deepen_odd_direct.md), [`w1_progD_structural.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1_progD_structural.md), and [`Phase10StructuralAndObstructions.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase10StructuralAndObstructions.lean).

---

## 1. Exact Preseed-Adjoining & Quantitative Structural Advances

1. **Unconditional Preseed Order Identity (`orderOf_two_pow_mod_oddPart_eq_outsideOrderIndex`):**
   For **every** `M ≥ 1` (without assuming `M ∈ A(k)` or `M * p^e ∈ A(k)`),
   $$\operatorname{ord}_{\operatorname{oddPart}(M)}(2^M) = X(M).$$
2. **Exact `e = 1` Preseed-Adjoining `iff` (`preseed_adjoin_prime_iff`):**
   For `M ≥ 1`, prime `p ∤ 2M`, and any `k : ℤ`:
   $$M p \in A(k) \iff 2^{v_2(M)} \mid k \;\land\; p \mid 2^M - k \;\land\; (2^M)^p \equiv k \pmod{\operatorname{oddPart}(M)}.$$
   When `M ∈ A(k)` is squarefree, the last condition simplifies to `X(M) ∣ p - 1`.
   - Sharpness: `e > 1` fails (`M=1, p=3, e=2, k=5` → `9 ∉ A(5)`).
3. **Sharp Quantitative Bound (`mem_A_le_abs_mul_pow_outsideOrderIndex`):**
   For `k ∉ {-1, 0, 1}` and `n ∈ A(k)`, `n ≤ |k|(|k|^{X(n)} + 1)`.

---

## 2. Direct Even-`k` Search (`k = 6, 10, 12, 18, 34`)

- **2-adic ceiling:** For `k_0 = 2^s u` (`u` odd, `n > s`), `v_2(n) ≤ s` (`v_2(n) ≤ 1` for `k = 6, 10`; `v_2(n) ≤ 2` for `k = 12`).
- **Fixed-prime-power ceiling:** `v_p(n) ≤ v_p(k_0^{p-1} - 1)` is bounded for every fixed odd prime `p`.
- **Single-prime adjoining attempts:**
  - `k = 6`, `n = 10669 = 47 · 227` (`X = 5198`): no prime `q ∣ 2^{10669} - 6` with `q ≡ 1 (mod 5198)` up to `10^9`.
  - `k = 10`, `n = 16666 = 2 · 13 · 641` (`X = 96`): no such `q ≤ 10^8`.
  - `k = 12`, `n = 3763 = 53 · 71` (`X = 1820`): no such `q ≤ 10^9`.
  - `k = 18`, `n = 35` (`X = 12`) → `86555 = 35 · 2473 ∈ A(18)` (`X = 1236 = 12 · 103`), then stalls up to `10^7` because `ord_{2473}(2)` injects `103` into `X`.
- **Direct map `n ↦ 2^n - k_0`:** Fails at `k = 6, 10, 12` (e.g. `2^{10669} - 6 - 10669 ≡ 9 ≢ 0 (mod 23)`).

---

## 3. Direct Odd-`k` Search (`k = 3, 5, 9, 21, 27, 125, -3, -29`)

- **Fixed prime powers:** Impossible for every `k_0 ≠ ±1` except `(k_0, p) = (-1, 3)` (Novák).
- **Eisenstein norm chain at `k = 125`:**
  - `k_125_witnesses` (formalized in Lean): `3 ∈ A(125)`, `39 = 3 · 13 ∈ A(125)`, `29991 = 3 · 13 · 769 ∈ A(125)`.
  - At `n = 29991`, `L(n) = 384`. The Eisenstein norm factor `X^2 + 5X + 25` (`X = 2^m`, `gcd(X, 5) = 1`) only forces `p ≡ 1 (mod 3)` (e.g. `2239 ∣ 2^{39} - 125` has `2239 ≡ 7 (mod 12)`), not `p ≡ 1 (mod 384)`.

---

## 4. Conclusion

No fixed `k_0 ∈ K_remaining` was solved unconditionally by direct constructions. Every sequential or simultaneous CRT / prime-adjoining construction reduces to finding a prime divisor of `2^n - k_0` in a residue class modulo a growing modulus `X(n)`.
