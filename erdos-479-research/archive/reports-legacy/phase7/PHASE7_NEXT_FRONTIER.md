# Phase 7 — Next Research Frontier

Because `Erdos479Statement` remains **OPEN** on $K_{\mathrm{remaining}}$, this note identifies the smallest concrete unresolved mathematical problems whose resolution would create genuine forward progress.

---

## 1. Smallest Concrete Unresolved Problem (Single Fixed $k$)

**Problem (`Erdos479` at $k = 3$ or $k = 5$ or $k = 6$):**
Prove unconditionally that there exist **infinitely many** $n \ge 1$ with $n \mid 2^n - 3$ (or even just **two** solutions $> 1$ for $k = 3$, or $k = 21$, or $k = 73$).

*Why this is the cleanest litmus test*:
- By Phase 7's `mod_six_eq_five_pow_quad_chain_infinite` and Phase 6's `mod_six_eq_five_pow_three_pow_infinite`, proving $(A(c)).\mathrm{Infinite}$ for **even one** $c \equiv 5 \pmod 6$ (say $c = 5, 11, 17, 23, 29$) immediately yields infinitely many solved parameters $c^{3^r}$ and $c^{3^r \cdot 7^a}$ inside $K_{\mathrm{remaining}}$.
- Similarly, by `even_order_power_transfer_infinite`, proving $(A(c)).\mathrm{Infinite}$ for **even one** even $c \in K_{\mathrm{remaining}}$ (say $c = 6$ or $c = 10$ or $c = 12$) immediately yields an infinite family $c^m$ inside $K_{\mathrm{remaining}}$.

---

## 2. Most Promising Structural Route: Two-Prime / Block Supply on $T_k(n) = 2^n - k$

1. **Track E1 (`TrackFPairHypothesis k`)**:
   Produce arbitrarily large prime pairs $(p, q)$ with $q \mid 2^p - k$ and $p \mid 2^q - k$ (both forced by `legendre_two_mul_k_eq_one_of_reciprocal_pair` to satisfy $\left(\frac{2k}{p}\right) = \left(\frac{2k}{q}\right) = +1$).
2. **Track D (`ExpFamSeq k s`)**:
   Replace fixed APs $s_0 + D t$ with highly divisible prescribed sequences $s_t$ (analogous to $s_r = 3^r$ for $k = -1$ in `expFamSeq_neg_one_three_pow`), aiming to force $\mathrm{ord}_p(2) \mid Q_t - s_t$ for prime factors $p \mid 2^{s_t} - k$.
3. **Track B (Fixed-$k$ Gap Multiplicity)**:
   Establish a deterministic CRT or Zsigmondy mechanism producing a **second** element $> 1$ (distinct from $p$) for all prime-power gap values $k = 2 \pm p^e$ ($p \ge 5$).
