# Project A109905 — Wave 2, Agent 2: Interval Covering Theory & Scaling Obstruction

You are **Agent 2** in **Wave 2** (five parallel OpenCode Subquadratic agents) for Project A109905.

## Context (DO NOT repeat Wave 1!)
Already PROVED:
- Your Theorem C (`no_finite_covering`, `no_finite_covering_six_mul`) is **Lean-verified** in `ProofGen/A109905/Congruences.lean`! All-$\mathbb{Z}$ covering classes are permanently dead.
- Exact 2/4/8-adic classifications (`two_dvd_P_iff`, `four_dvd_P_iff`, `eight_dvd_P_iff`) are **Lean-verified**.
- `exists_dvd_P_iff_legendreSym` (with necessary `p ≤ n`) is **Lean-verified**.
- Agent 4 proved the **lcm barrier**: any finite prime set $Q$ covering $D_n = \{d \in [0, n-2] : d \equiv n \pmod 2\}$ satisfies $\operatorname{lcm}(Q \cup \{2\}) > n$ and $2 \prod_{q \in Q}(1 - 2/q) \le 1 - n/M$.
- Agent 4 also refuted the naive "surviving fraction $> 0$ forbids interval covering" argument as a formal barrier.

## Strict Rules
- **NO brute-force search**, NO integer scanning for $a(n) = 0$, NO Monte Carlo.
- Do NOT edit `ProofGen/`. Write ONLY to `findings/a109905/waves/WAVE_002/AGENT2.md`.
- Keep all citations exact (check via `arxiv` MCP only if needed; mark unverified citations honestly). Finish cleanly within ~6 minutes.

## Wave 2 Assignment: Exact Theory of Symmetric-Pair Interval Coverings
1. **Exact Scaling Obstruction (CRT vs Erdős–Rankin!):**
   Compare **Erdős–Rankin prime gaps** with **A109905 interval coverings**:
   - In Erdős–Rankin, choosing $x \bmod q$ for $q \le y$ fixes $x$ modulo $P(y)\# \approx e^y$, while the covered interval $[x+1, x+L]$ has **fixed** length $L \approx y \log y \ll P(y)\#$.
   - In A109905, multiplying $N$ by a new prime $q$ (to gain CRT control mod $q$) **simultaneously multiplies the required interval length $L = \lfloor N/2 \rfloor$ by $q$**!
   - **Formally analyze this scaling:** Suppose $N$ is built from primes $p \le y$ plus auxiliary CRT moduli $q \in (y, z]$, so $N \ge \prod_{p \le y} p \cdot \prod_{q \in S_{\text{aux}}} q$.
     - Compute the exact survivor count `#Surv_Q(N)` after removing $p \mid N$ and $q \in (y, z]$ (with optimal CRT choice making $\left(\frac{N^2+4}{q}\right) = +1$ for ALL $q \in (y, z]$!).
     - Even if you choose $z$ to minimize `#Surv_Q(N) / N`: **compare** the size of `N` with the **maximum** gap `G(M, Q)` in the uncovered set $U(Q, N)$!
     - Specifically, cite/derive **explicit unconditional upper bounds on the maximal gap between integers coprime to $M$ (Jacobsthal's function $g(M)$!)** — e.g. Iwaniec (1978): $g(M) \ll (\log M)^2$ (and generalized **2-class-per-prime Jacobsthal function $g_2(M)$** for $\gcd(d^2 - A, M) = 1$)!
     - **STOP AND LOOK AT THAT:**
       $$a(N) = 0 \text{ using } Q \implies D_N \cap U(Q, N) = \emptyset \implies \text{there is a gap of length } \ge N \text{ in } \{d \in \mathbb{Z} : \gcd(d^2 - (N^2+4), M) = 1\}!$$
       **OH!!** Let $g_2(M; A)$ be the maximal gap between consecutive integers $d$ with $\gcd(d^2 - A, M) = 1$!
       If $Q$ covers $[1, \lfloor N/2 \rfloor]$ with $M = \prod_{q \in Q} q$:
       - **Can $g_2(M; A)$ be bounded in terms of $\omega(M)$ (number of primes in $Q$) using Iwaniec's shifted-sieve / Rosser–Iwaniec method?!**
       - Recall **Iwaniec (1978), *On the problem of Jacobsthal*, Demonstratio Math. 11, 225–231**: $g(M) \ll (\omega(M) \log \omega(M))^2$!
       - **Test the exact consequence for A109905:**
         If $g_2(M; A) \ll (\omega(M))^C$ (say $C = 2 + \varepsilon$, or even $C = 10$!), then $N \le g_2(M; N^2+4) \ll \omega(M)^C$.
         Wait: for a **covering set $Q$**, we do NOT know $\omega(M) \ll \log N$ — we could take $Q$ to be ALL primes $\le N/2$, giving $\omega(M) \approx N / (2 \log N)$, for which $\omega(M)^C \gg N$ is vacuous!
         **WHOA — compute the EXACT threshold!** For what size of `max Q` (say `max Q ≤ z`) does $g_2(M; N^2+4) \ge N$ yield a **rigorous lower bound on $z = \max Q$** (far stronger than Agent 4's $\max Q \ge (1+o(1))\log N$!!)?!
         - If $g_2(M; A) \ll (\omega(M))^C$ with $\omega(M) \le \pi(z) \sim z / \log z$:
           $$N \le g_2(M; A) \ll \left(\frac{z}{\log z}\right)^C \implies \boxed{z \gg N^{1/C} \log N!}$$
         - For $C = 2 + \varepsilon$ (generalized Iwaniec!), that would prove **unconditionally**:
           $$\text{If } a(N) = 0, \text{ then } \max_{1 \le k \le N/2} \operatorname{lpf}(P_N(k)) \gg N^{1/2 - \varepsilon}\text{?!}$$
           Wait: `lpf(P_N(k)) ≤ √(P_N(k)) ≤ N/2 + 1`! And `N^{1/2 - ε}` is **just below** `N/2` — **WHOA!!** If Iwaniec gives $g_2(M; A) \ll r^2 \log^2 r$ where $r = \omega(M)$, then for `z = max Q`, $r = \pi(z) \approx z/\log z$, so $g_2 \ll z^2$, giving **`z ≫ √N`**!
           **Check that exact exponent!!** And check if an **elementary sieve** (Brun/Selberg) gives `g_2(M; A) ≪ r^{C}` unconditionally (even proving $z \gg N^{1/C}$ rigorously in Lean-compatible form — a **HUGE** upgrade over $z \ge \log N$!).
2. **Prove the exact `min-cover` lower bound** on $z(N) = \min\{\max Q : Q \text{ covers } D_N\}$ using:
   - Elementary pigeonhole / inclusion-exclusion / second-moment (Turán) lower bound on $g_2(M; A)$!
   - Exact comparison with Iwaniec's Jacobsthal bound $g(M) \ll r^2 \log^2 r$.
   - Explicitly identify what exact **upper bound** on $g_2(M; A)$ is provable unconditionally (check the parity/dimension-2 sieve!).
3. **Evaluate Programme B constructively under this bound:** If every zero $N$ requires $\max Q \gg N^{1/C}$ (say $\ge \sqrt{N}$), what does that imply about constructing an additional zero $N > 10^9$ by CRT? (At $N = 10^9$, even $\sqrt{N} > 31{,}622$ primes are required — prove the exact lower bound on $|Q|$ and $\max Q$!)
4. **Provide exact Lean-ready theorem statements** (e.g. `lcm_covering_gt`, elementary `g_2` / Turán bound, `max_covering_prime_lower_bound`).

Write `findings/a109905/waves/WAVE_002/AGENT2.md` and conclude with a 3-line summary.
