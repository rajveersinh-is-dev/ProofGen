# Phase 9 Track C: Direct Seed Search, Witness Verification & Local Obstructions

Formalized in [`Phase9DirectSeed.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase9DirectSeed.lean).

---

## 1. Candidate Inventory & Newly Verified Witnesses in `K_{remaining}`

We evaluated small unresolved even parameters (`6, -6, 10, -10, 12, -12, 14, 18, 26`) and small gap parameters (`3, 9, -11, 27, -29, 33, -39, 73, 21`). Five new concrete membership theorems are unconditionally verified in Lean 4:

| Parameter `k` | Verified Solution(s) in `A(k)` | Structure / Significance | Lean Theorem |
| :--- | :--- | :--- | :--- |
| `9` | `7`, `2228071 = 17 * 131063`, `16888457 = 239 * 70663` | First & second odd reciprocal-pair witnesses above `A(9) ≤ 500000 = {7}` | `gap_nine_witnesses` |
| `27` | `5`, `174934013 = 11213 * 15601` | First odd reciprocal-pair witness beyond `A(27) ≤ 500000 = {5}` | `gap_twenty_seven_second_witness` |
| `-29` | `31`, `1502261 = 47 * 31963` | Asymmetric pair (`47 ∣ 2^31963 + 29`, `31963 ∣ 2^47 + 29`, `ord_{47}(2)=23`) beyond `{31}` | `gap_neg_twenty_nine_second_witness` |
| `6` | `6611474 = 2 * 211 * 15667` | First anchored-at-2 reciprocal pair for the minimal unresolved even `k = 6` | `even_six_anchored_witness` |
| `10, 12` | `16666 = 2 * 13 * 641 ∈ A(10)`, `167716 = 4 * 23 * 1823 ∈ A(12)`, `125714 = 2 * 239 * 263 ∈ A(12)` | Independent Lean verification of even witnesses & second `A(12)` reciprocal pair | `reported_witnesses_verified` |

Combined with Phase 8's `3175999 = 1069 * 2971 ∈ A(21)` (`gap_twenty_one_second_witness`), **four** previously singleton gap values below `500,000` (`k = 9, 21, 27, -29`) now have machine-verified two-prime solutions (`n = p * q`). Meanwhile, `k ∈ {3, -11, 33, -39, 73}` still have zero `p * q` reciprocal pairs up to `p, q ≤ 200,000`.

---

## 2. Generalized `T_k`-Orbit Criterion & `k = -6` Refutation

To test whether `T_k(n) = 2^n - k` could sustain an infinite orbit starting from a small witness (like `k = -2`'s Ngai–Lam–Wong invariant), we proved the exact membership equivalence for **every** parity (`generalized_tk_mem_iff`):

If `m = 2^a * m_odd` (`Odd m_odd`, `0 < m_odd`) satisfies `(m : ℤ) = 2^n - k` with `n ≤ m`, then
\[
m \in A(k) \iff (2^a \mid k) \;\land\; 2^{m - n} \equiv 1 \pmod{m_{\mathrm{odd}}}.
\]

At **`k = -6`**, the `T_{-6}` trajectory starts promisingly:
\[
2 \in A(-6) \;\longrightarrow\; 10 = 2^2 + 6 \in A(-6) \;\longrightarrow\; 1030 = 2^{10} + 6 \in A(-6),
\]
because `ord_5(2) = 4 ∣ 10 - 2 = 8` and `1030 = 2 · 5 · 103`. However, the third step collapses (`k_neg_six_tk_1030_not_mem`):
\[
m = 2^{1030} + 6 \notin A(-6),
\]
proved modularly without evaluating `2^{1030}`: since `2^8 ≡ 1 (mod 51)`, `m ≡ 2^{1030} + 6 ≡ 13 + 6 = 19 (mod 51)`, and since `ord_{103}(2) = 51` while `103 ∣ 1030 ∣ m`,
\[
2^m \equiv 2^{19} \equiv 18 \not\equiv -6 \pmod{103}.
\]

---

## 3. Exact Pre-Seed Cofactor Residue Pinning

Extending Phase 8's `outsideOrderIndex` framework (`preseed_cofactor_residue_pinning`), for any cofactor `M ≥ 1`, odd prime `p ∤ 2 * M`, and `e ≥ 1` with `M * p^e ∈ A k`, we prove two unconditional structural pinning laws:
1. `orderOf ((2 : ZMod (oddPart M)) ^ M) = outsideOrderIndex M`, and
2. `∀ r : ℕ, (2 : ZMod (oddPart M)) ^ (M * r) = (k : ZMod (oddPart M)) → p^e ≡ r [MOD outsideOrderIndex M]`.
Thus any fixed cofactor `M` locks all compatible prime-power extensions `p^e` into a unique residue class modulo `outsideOrderIndex M` while providing no mechanism to generate unboundedly many compatible prime factors.
