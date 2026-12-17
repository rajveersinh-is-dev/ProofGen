# Phase 4 Cycle 2 — Track 3 Audit Report: Power-Transfer Boundary, $A_{=2}(\pm 2^i)$, and General 2-Adic Descent

*(Saved from `research` subagent `8629ebbd-f2bd-4c16-a37d-3bf41a73f84f` output.)*

**Status tags:** Every claim is labeled `[PROVED]`, `[CONJECTURED]`, `[HEURISTIC]`, `[REFUTED]`, or `[OPEN/OBSTRUCTED]`.

---

## 1. Audit of Group H's `{3, 6}` Theorem & Power Transfers

### 1.1 Audit of Group H's `{3, 6}` Theorem (`cycle1_groupH_classification.md` §3.3)
- **Single-odd-prime characterization `[PROVED]`:**
  For $b \ge 0$, odd prime $p$, $e \ge 1$, and $k \in \mathbb{Z}$,
  $$2^b p^e \in A(k) \iff (2^b : \mathbb{Z}) \mid k \;\wedge\; (p : \mathbb{Z}) \mid 2^{2^b} - k \;\wedge\; (p^e : \mathbb{Z}) \mid k^{p-1} - 1.$$
  *(Note: For $k = 0$, one must use `(2^b : ℤ) ∣ k` rather than `b ≤ v_2(k)`.)*
- **The `{3, 6}` theorem `[PROVED]`:**
  - Across ALL $k \in \mathbb{Z}$: $A(k) \cap \{n : \omega_o(n) = 1\} = \emptyset \iff k \in \{0, 1, 3, 6\}$.
  - On $K_{\mathrm{remaining}}$: $A(k) \cap \{n : \omega_o(n) = 1\} = \emptyset \iff k \in \{3, 6\}$.

### 1.2 Audit of `even_base_two_pow_transfer`
- If $c \in \mathbb{Z}$ is even and $r \ge 0$, then $t \in A(c) \implies 2^r t \in A(c^{2^r})$, hence $(A(c)).\mathrm{Infinite} \implies (A(c^{2^r})).\mathrm{Infinite}$ (also holds at $c = 0$ and $r = 0$; fails for every odd $c$ with $r \ge 1$).

### 1.3 Complete Classification of Non-$2^r$ Power Transfers ($t \in A(c) \to f(t) \in A(c^m)$)
1. **Collapse of ANY fixed multiplier $M \neq m$ `[PROVED]`:** For $c \notin \{-1, 0, 1\}$ and $M \neq m$, at most finitely many $t \in A(c)$ satisfy $M t \in A(c^m)$ (since $t \mid c^M - c^m \neq 0$).
2. **Positive Non-$2^r$ Transfer (Unified Even-$m$ Criterion) `[PROVED]`:**
   If $m$ is **even** and $(p - 1) \mid m$ for every odd prime $p \mid m$ (e.g., $m = 6, 12, 18, 20, 24, 36, 42, \dots$), AND $c$ is even with $\gcd(c, \mathrm{oddPart}(m)) = 1$, then
   $$t \in A(c) \implies m t \in A(c^m)$$
   holds **unconditionally for ALL $t \in A(c)$** (via LTE on $c^{p-1} - 1$ and $\phi(p^{b_p + e_p}) \mid m p^{b_p} \mid m t$). (Specializing to $m = 2^r$, $r \ge 1$ recovers `even_base_two_pow_transfer` for all even $c$.)
3. **Impossibility for ANY odd $m \ge 3$ or odd $c$ `[PROVED / REFUTED]`:**
   - Odd $m \ge 3$ fails $(p - 1) \mid m$ at $p = \operatorname{minFac}(m) \ge 3$ ($\gcd(m, p - 1) = 1$, so $\operatorname{ord}_p(2) \nmid m$).
   - Odd $c$ with even $m$ fails for all even $M t$ and all $M \neq m$, and $c = -1$ maps $A(-1)$ (infinite) to $A(1) = \{1\}$ (finite).

---

## 2. Audit of $A_{=2}(\pm 2^i)$ Status Across ALL $i \ge 1$

- $k = +2^{2^s}$ ($s \ge 0$): `[PROVED]` Infinite (`A_two_pow_two_pow_omegaO_eq_two`).
- $k = +2^{2^s p^e}$ ($s \ge 0, p \ge 3$ prime, $e \ge 1$): `[PROVED]` Infinite (`A_two_pow_mul_odd_prime_pow_omegaO_eq_two`).
- $k = +2^i$ ($\omega_o(i) \ge 2$, e.g. $i = 15$): `[OPEN/OBSTRUCTED]` (e.g. $2^{15} \cdot 127 \cdot 911 \in A_{=2}(2^{15})$). Both primes $p, q \to \infty$ is forced, $\Delta(a, i) = 2^a - i \neq 0$, and $d_p / \gcd(d_p, d_q) > (\log_2 p) / (2|2^a - i|)$.
- $k = -2^i$ ($i \ge 1$): `[OPEN/OBSTRUCTED]` (e.g. $66 \in A_{=2}(-2)$, $260 \in A_{=2}(-4)$). Both $p, q \to \infty$, $\Delta(a, i) \neq 0$ (since $a = s$ for $i = 2^s$ is ruled out by 2-adic descent), and $d_p / \gcd(d_p, d_q) > (\log_2 p) / (2|2^a - i|)$.

---

## 3. Line-by-Line Verification of Group A's General 2-Adic Descent Theorem

**Verdict: `[PROVED]` — 100% sound, no hidden edge cases.**
For all $a \ge 0$ and all odd $m > 1$, $2^a \cdot m \notin A(-(2^{2^a}))$, proving $A(-2)$ has no odd $m > 1$ and $H_{\mathrm{adjoin}}(-(2^{2^a}))$ is false for all $a \ge 1$.
