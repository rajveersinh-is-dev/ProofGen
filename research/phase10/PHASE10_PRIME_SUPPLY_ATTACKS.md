# Phase 10 — Prime-Supply Attacks (Programme A)

> **Scope note (added in Phase 13, G0 repair).** The barrier discussions in this note
> (sieve, large sieve, character sums, Bombieri–Vinogradov, Chebotarev) are *mathematical
> arguments written in prose*, not machine-checked theorems. Only the results that have
> Lean declarations (e.g. Lemma U `admissibleFourPrimes_discreteLog_endpoint_finite`, the
> network/composite criteria) are kernel-verified. Read "fails"/"dead" below as
> "argued to fail", with the cited reasoning.

All results below synthesize OpenCode Programme A reports ([`w1_progA_prime_supply_2.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1_progA_prime_supply_2.md), [`w1_progA_algebraic_nt.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1_progA_algebraic_nt.md), [`w1b_progA_analytic_nt.md`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/research/phase10/agent_outputs/wave1/w1b_progA_analytic_nt.md)), Cycle 2 referee audits, and Lean 4 formalizations.

---

## 1. The Prime-Supply Bottleneck

For fixed even `k ∈ K_remaining`, `admissibleFourPrimes k` (`P_k`) is unconditionally infinite (`admissibleFourPrimes_infinite`). Every `p ∈ P_k` has `d_p = ord_p(4) = ord_p(k)` and a unique discrete logarithm `a_p < d_p` with `4^{a_p} ≡ k (mod p)` and `gcd(a_p, d_p) = 1`. Closing `ReciprocalTwoHypothesis k` via `ReciprocalFourPrimeSupply k` requires finding a prime `q ∣ 4^p - k` (`q > p`) in the **single** residue class `q ≡ a_p (mod d_p)`.

---

## 2. Stronger Prime Relations & Discrete-Log Endpoint Escape (Lemma U)

- **No strengthening preserves supply (`w1_progA_prime_supply_2.md`):**
  - Any condition stronger than `q ≡ a_p (mod d_p)` must still imply it. Requiring `q ≡ 1 (mod d_p)` forces `a_p = 1`, hence `p ∣ k - 4` (finite for `k ≠ 4`). Requiring `d_q ∣ p - 1` forces `q ∣ k - 4` (finite). Requiring both `p, q ∈ P_k` excludes real pairs such as `(k=14, p=5, q=101)` where `1010 ∈ A(14)` yet `ord_{101}(14) = 10 ≠ 50 = ord_{101}(4)`.
- **Lemma U — Discrete-Log Endpoint Escape (`admissibleFourPrimes_discreteLog_endpoint_finite`, formalized in [`Phase10StructuralAndObstructions.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase10StructuralAndObstructions.lean)):**
  - For any `k ≠ 0` and `A ≥ 0` with `k ∉ {4^a : a ≤ A}` (in particular, all `k ∈ K_remaining`), `{p ∈ P_k : a_p ≤ A ∨ d_p - a_p ≤ A}` is **finite**.
  - Consequently (`exists_admissible_gt_and_log_far`), for every `B, A`, there exist `p > B` in `P_k` with `A < a_p` and `A < d_p - a_p`.
  - **Consequence for Cyclotomic / Aurifeuillean / Chebotarev Routes (`w1_progA_algebraic_nt.md`):**
    1. By Capelli's theorem, for large prime exponents `p`, the only uniform polynomial factorization of `4^p - k` is `k = c^2` (`(2^p - c)(2^p + c)`), plus base-2 identities for `k = 4t^4`, `-c^4`, `-c^2`.
    2. Primitive cyclotomic/Aurifeuillean divisors satisfy `q ≡ ±1 (mod d_p)` or `q ≡ 1 (mod 4)` (fixed modulus). By Lemma U, `a_p ≡ ±1 (mod d_p)` occurs only finitely often on `K_remaining`, and `d_p → ∞` (`prime_le_two_pow_orderOf_four_add_one`) kills every fixed-modulus/fixed-field Chebotarev construction.
    3. Varying-field Chebotarev in `ℚ(ζ_{d_p}, 4^{1/d_p}, k^{1/d_p})` only detects `ord_q(4) / gcd(ord_q(4), d_p)`-level power residues, not `4^p ≡ k (mod q)`, and effective bounds are exponential in `d_p^2`.

---

## 3. Analytic Number Theory & Sieve Audit (`w1b_progA_analytic_nt.md`)

Every standard unconditional analytic tool fails its hypotheses on `q ∣ 4^p - k, q ≡ a_p (mod d_p)`:
- **Brun / Selberg sieves:** The target sifting set `{q : q ≡ a_p (mod d_p)}` varies with `p`; `P_k` has no periodic density mod `m ≤ D`; the sifting modulus `d_p` grows with `φ(d_p) ≫ (log p)/(log log p)` so sieve dimension `→ 0` and the parity barrier blocks prime detection.
- **Large sieve / Character sums (Pólya–Vinogradov, Burgess, Weil):** Detecting `q ∣ 4^p - k` via characters mod `q` requires `Q` up to `4^{p/2}`, far exceeding `N = x`; encoding `q ≡ a_p (mod d_p)` couples `a_p` (a discrete log mod `p`) to `d_p`, outside fixed-conductor character sums.

---

## 4. Sharp Composite Reciprocal Partner Theory (Theorem C)

- **Naive composite supply is FALSE:** `naive_composite_counterexample_ten` (`Phase10ReciprocalNetworks.lean`) proves `71 ∣ 4^{2307} - 10` and `2307 ∣ 4^{71} - 10`, yet `2 · 71 · 2307 = 327594 ∉ A(10)` (failing at `769` since `ord_{769}(4) = 192 ∤ 71 · 2306`).
- **Theorem C (`two_mul_prime_mul_composite_mem_A_iff`, formalized in [`Phase10ReciprocalNetworks.lean`](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase10ReciprocalNetworks.lean)):**
  For even `k`, odd prime `p > 2`, odd `M > 1`, `Nat.Coprime p M`, `p ∣ 4^M - k`, `M ∣ 4^p - k`:
  $$2pM \in A(k) \iff \forall r\text{ prime},\; e \ge 1,\; r^e \mid M \implies \operatorname{ord}_{r^e}(4) \mid p(M-1).$$
- **Strictness at fixed `p`:** `composite_only_two_witness` (`215326 = 2 · 23 · 4681 ∈ A(2)`) shows a composite sharp partner `M = 31 · 151` exists where no prime divisor of `4^{23} - 2` lies in `6 (mod 11)`.
- **Infinitude bridge (`reciprocalCompositeSupply_implies_infinite`, `reciprocalFourPrimeSupply_implies_composite`):** `ReciprocalCompositeSupply k → (solutionSet k).Infinite` for even `k ≠ 0`, and `ReciprocalFourPrimeSupply k → ReciprocalCompositeSupply k`.
- **Remaining obstruction:** `ReciprocalCompositeSupply k` remains unproved for every `k ∈ K_remaining` (and no composite-only sharp example was found in `K_remaining` in searched ranges). Moreover, the **dominant-factor obstruction** (squarefree `M = r M'`) forces `d_r / gcd(d_r, p) ∣ M' - 1`, blocking `1 < M' < d_r / gcd(d_r, p)`.
