# Phase 7 — Track E: Independent Approaches (Bypassing Phase 5/6 Reductions)

Two independent approaches were pursued in Phase 7 without relying on Phase 5/6's `outsideOrderIndex` or `ExpFamAP` reductions.

---

## Approach 1: Dynamical Orbit $T_k(n) = 2^n - k$ and Reciprocal Prime Pairs

- **Lean Modules**: [TrackFAnalyticDynamics.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/TrackFAnalyticDynamics.lean) (audited & wired into `Main.lean`), [Phase7UnboundedLiftAndTrackE.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7UnboundedLiftAndTrackE.lean).
- **Main Idea**: Work directly with the exponential map $T_k(n) = 2^n - k$ and symmetric prime pairs $(p, q)$ satisfying $q \mid 2^p - k$ and $p \mid 2^q - k$ (which immediately give $p q \in A(k)$ by Fermat's Little Theorem, `trackF_pair_mem_A`).
- **Strongest Proved Lemmas**:
  1. `trackF_tk_mem_iff_pow_eq_one`: for $m = 2^n - k$ odd ($n \le m$), $m \in A(k) \iff 2^{m-n} \equiv 1 \pmod m$.
  2. `trackF_tk_prime_image_not_mem`: a large prime image $m = 2^n - k$ ($m > |k - 2|, k \ne 2$) can never lie in $A(k)$.
  3. `trackF_infinite_of_pairHypothesis`: unbounded reciprocal prime pairs imply `(solutionSet k).Infinite`.
  4. `legendre_two_mul_k_eq_one_of_reciprocal_pair` (**New in Phase 7**): for **any** $k \in \mathbb{Z}$ (even or odd) and any reciprocal odd prime pair $(p, q)$, **both** $p$ and $q$ must satisfy $((2k : \mathbb{Z}) : \mathrm{ZMod}\; r)^{(r - 1)/2} = 1$, i.e. $\left(\frac{2k}{p}\right) = \left(\frac{2k}{q}\right) = +1$.
- **Exact Remaining Gap**: Proving unconditionally for a fixed $k \in K_{\mathrm{remaining}}$ that arbitrarily large reciprocal prime pairs $(p, q)$ exist (`TrackFPairHypothesis k`).
- **Relation to Existing Obligations**: Equivalent in analytic difficulty to prime-divisor equidistribution for exponential sequences $2^p - k$ modulo $p - 1$; avoids `outsideOrderIndex` completely, though for $k = 3, 9, 10, 14$ no reciprocal prime pair exists below $15{,}000$ (`phase7_focused_probes.json`).
- **Prime-Power Gap & `X(n)`**: Does cover the prime-power gap *if* `TrackFPairHypothesis` holds (e.g. `(11, 157)` for $k = 7$, `(1069, 2971)` for $k = 21$ found computationally), and automatically forces $X(pq) \ge \mathrm{ord}_p(k), \mathrm{ord}_q(k)$.

---

## Approach 2: Carmichael-Exponent Pseudoprime Alignment ($p$-adic / LTE / Euler)

- **Lean Module**: [Phase7UnboundedLiftAndTrackE.lean](file:///c:/Users/davea/OneDrive/Desktop/ProofGen/ProofGen/Erdos479/Phase7UnboundedLiftAndTrackE.lean).
- **Main Idea**: Construct odd $n$ satisfying $2^n \equiv k \pmod n$ by decoupling the divisibility condition $n \mid 2^s - k$ from the Carmichael-type exponent condition $\forall p^e \mid n,\; \mathrm{ord}_{p^e}(2) \mid |n - s|$ (so $2^n \equiv 2^s \equiv k \pmod{p^e}$).
- **Strongest Proved Lemmas**:
  1. `carmichael_alignment_mem_A` (**New in Phase 7**): Odd $n$, $(n : \mathbb{Z}) \mid 2^s - k$, and $\forall p^e \mid n,\; \mathrm{ord}_{p^e}(2) \mid |n - s|$ imply $n \in A(k)$.
  2. `finite_carmichael_alignment_s_one` (**New in Phase 7**): For fixed $s = 1$ and $k \ne 2$, only finitely many such $n$ exist (all bounded by $|2 - k|$).
- **Exact Remaining Gap**: Varying $s \to \infty$ while simultaneously producing composite odd divisors $n \mid 2^s - k$ whose prime-power orders divide $n - s$.
- **Relation to Existing Obligations**: Reaches the exact same simultaneous congruence barrier from the pseudoprime / Carmichael-function side (`λ(n) | n - s`) as `ExpFamSeq`.
- **Prime-Power Gap & `X(n)`**: Would cover the prime-power gap if solved for growing $s$, and forces $X(n) \to \infty$ whenever $n \to \infty$ in $A(k)$ ($k \notin \{-1, 0, 1\}$).
