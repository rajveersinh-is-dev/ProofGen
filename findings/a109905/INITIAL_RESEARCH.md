# Project A109905 — Initial Research & Baseline Structure

## 1. Authoritative Formal Definition

Source: `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/OEIS/109905.lean`

```lean
def a (n : ℕ) : ℕ :=
  (Finset.Icc 1 (n / 2))
  |>.image (fun k => k * (n - k) + 1)
  |>.filter Nat.Prime
  |>.sup id
```

OEIS A109905 (`https://oeis.org/A109905`):
- Known zeros: `1, 6, 30, 54` (Robert Israel, Feb 23 2018).
- Finite search bound reported on OEIS: no additional zero for `n ≤ 10^9` (Mauro Fiorentini, Jul 24 2023).
- Note: finite bounds are background provenance only, never proof of a universal statement.

## 2. Exact Structural Reductions (Lean Target Baseline)

For $P_n(k) = k(n-k) + 1$ with $1 \le k \le \lfloor n/2 \rfloor$:

1. **Zero / Positive Characterization:**
   $a(n) = 0 \iff \forall k \in [1, \lfloor n/2 \rfloor],\; \neg\operatorname{Prime}(P_n(k))$.
2. **Centered-Variable Representation:**
   $4 P_n(k) = n^2 + 4 - (n - 2k)^2$, so $n \le P_n(k) \le (n^2+4)/4$ and $P_n$ is strictly increasing on $[0, \lfloor n/2 \rfloor]$.
3. **Primality Obstruction on $n$:**
   Since $P_n(1) = n$ for all $n \ge 1$, if $n$ is prime then $a(n) > 0$. Every zero $n \ge 2$ must therefore be composite. Similarly, $P_n(2) = 2n - 3$ forces $2n - 3$ composite for $n \ge 4$.
4. **Parity Reduction:**
   If $2 \mid n$ and $k$ is odd, then $2 \mid P_n(k)$ (composite for $n \ge 4$).
5. **Mod-3 Reduction:**
   If $3 \mid n$ and $3 \nmid k$, then $3 \mid P_n(k)$ (composite for $n \ge 6$).
6. **Combined $6 \mid n$ Reduction:**
   For $n = 6m$ ($m \ge 1$), every prime candidate must have $6 \mid k$. Writing $k = 6j$ with $1 \le j \le \lfloor m/2 \rfloor$:
   $$P_{6m}(6j) = 36 j(m - j) + 1 = 9m^2 + 1 - 9(m - 2j)^2.$$
   Observe that all three nontrivial known zeros $6 = 6\cdot 1$, $30 = 6\cdot 5$, $54 = 6\cdot 9$ satisfy $m \equiv 1 \pmod 4$ (i.e., $n \equiv 6 \pmod{24}$). Checking whether this congruence persists or breaks is a **mathematical** question (mod-4 / mod-8 parity of $P_{6m}(6j)$!).
7. **General Prime-Modulus Reduction:**
   If $p \mid n$ and $k^2 \equiv 1 \pmod p$, then $p \mid P_n(k)$ (composite whenever $p < n$).
8. **Odd-Prime Quadratic-Residue Characterization:**
   For any odd prime $p$ and $k \le n$,
   $$p \mid P_n(k) \iff (n - 2k)^2 \equiv n^2 + 4 \pmod p.$$
   Hence $p$ can never divide any $P_n(k)$ if $\left(\frac{n^2+4}{p}\right) = -1$.

## 3. MathMind Baseline Analysis (Native Rust MCP, 23 tools)

Raw output: [mathmind_baseline.json](./mathmind_baseline.json).
Database: `C:\Users\davea\OneDrive\Desktop\MathMind\data\a109905.db` (persistent SQLite, strict anti-conflation tiers).
Toolchain note: MathMind's `lean_workspace` uses `v4.38.0-rc2`; ProofGen uses `v4.36.0` and is the **sole authoritative Lean verifier**.

- **`analyze_structure`** on `k*(n - k) + 1` vs `(n^2 + 4 - (n - 2*k)^2)/4`:
  - Canonical form: `-k^2 + k*n + 1`
  - Structural fingerprint: `61b5bae3239d4815a11fe69dd2e6f620f4708d6f11cc85e75442f9822273b399`
  - Symbolic equivalence: `simplify(lhs - rhs) == 0` (`CANDIDATE` until Lean-verified in ProofGen)
- **`search_representations`**:
  - Returned expanded canonical form `k * n - k * k + 1` (fingerprint `fe7a7b0c65f6cb9e9b7e80fcc75ee8eb5f50493f9e095a4d931374a49936007b`).
- **`generate_intermediate_lemmas`**:
  - Confirmed candidate base/structural decomposition (note: automated Lean skeletons from MathMind require manual formalization in ProofGen and are never accepted unreviewed).
- **Explicitly excluded from primary discovery:** `attack_conjecture`, `experiment`, Monte Carlo, randomized sweeps, `orchestrate_reasoning`.
