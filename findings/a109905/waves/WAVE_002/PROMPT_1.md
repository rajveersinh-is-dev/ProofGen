# Project A109905 — Wave 2, Agent 1: Real Quadratic Fields & Norm-(-1) Unit Structure

You are **Agent 1** in **Wave 2** (five parallel OpenCode Subquadratic agents) for Project A109905.

## Context (DO NOT repeat Wave 1!)
Already PROVED & Lean-verified in `ProofGen/A109905/`:
- Exact `Statement.lean`, `a_1..a_6, a_30, a_54`, `a_eq_zero_iff`, `four_mul_P_add_sq`, `not_isSquare_n_sq_add_four`.
- Parity, mod-3, `6 ∣ n` reduction (`P_{6m}(6j) = 36j(m-j)+1`), exact 2/4/8-adic iff, mod 36/72 (`P_{6m}(6j) % 72 = 37 ↔ Even m ∧ Odd j`).
- `dvd_P_iff_sq_modEq_one_of_dvd`, `dvd_P_iff_zmod_sq`, `exists_dvd_P_iff_legendreSym` (`p ≤ n`).
- Theorem C (`no_finite_covering`, `no_finite_covering_six_mul`).
- Shift/pairing/Bézout (`P_bezout_int`, `dvd_bezout_of_dvd_P_pair`), linear-sub discriminant (`linear_sub_discriminant_int`).
- **Audit correction from Wave 1:** Your Theorem 4.3 had a counterexample for rational constants ($g=8/3, q=10/3$ gives $(8/3)^2+4=(10/3)^2$); the true statement is that every solution $(g,q)\in\mathbb{Q}[m]^2$ is constant (`g.natDegree = 0`), and over $\mathbb{Z}[m]$ only $g=0$.

## Strict Rules
- **NO brute-force search**, NO integer scanning for zeros, NO Monte Carlo.
- Do NOT edit `ProofGen/`. Write ONLY to `findings/a109905/waves/WAVE_002/AGENT1.md`.
- Aim to finish cleanly without long tool loops — focus on **deep, complete proofs**.

## Wave 2 Assignment: Real Quadratic Field $K = \mathbb{Q}(\sqrt{n^2+4})$ & Shifted Norm Form
1. **Richaud–Degert real quadratic structure:**
   Notice $\varepsilon = \frac{n + \sqrt{n^2+4}}{2}$ is an algebraic integer of **norm $-1$** in $\mathcal{O}_K$ ($K = \mathbb{Q}(\sqrt{n^2+4})$)!
   For $n$ odd, $\varepsilon$ is a unit in $\mathbb{Z}[\varepsilon] = \mathbb{Z}[\frac{1+\sqrt{n^2+4}}{2}]$; for $n = 2t$ even, $\varepsilon = t + \sqrt{t^2+1} \in \mathbb{Z}[\sqrt{t^2+1}]$.
   - Prove the exact relationship between $P_n(k) = N_{K/\mathbb{Q}}(\varepsilon - k)$ and **principal ideals / split primes / prime ideal factorization** in $\mathcal{O}_K$!
   - When $n$ is squarefree-discriminant (i.e. $n^2+4$ squarefree, or $9m^2+1$ squarefree for $n=6m$), $\varepsilon$ is the **fundamental unit** of $\mathcal{O}_K$ (prove it or state exact known theorem with conditions, e.g., checking small cases $n=1,2,3,6,30,54$ carefully!).
2. **Real quadratic analogue of Rabinowitsch's theorem!**
   - Classical Rabinowitsch: $k^2 + k + A$ is prime for $0 \le k \le A-2$ iff $h(\mathbb{Q}(\sqrt{1-4A})) = 1$.
   - Here we have the **opposite** extreme: $P_n(k) = -N_{K/\mathbb{Q}}(k - \varepsilon)$ is **composite** for ALL $1 \le k \le \lfloor n/2 \rfloor$!
   - Derive the **exact ideal-theoretic consequence**: if $a(n) = 0$, every prime ideal $\mathfrak{p}$ dividing $(\varepsilon - k)$ lies above a split/ramified prime $p \le \sqrt{P_n(k)} \le n/2 + 1$ (NO! Wait: if $P_n(k)$ is composite, it has SOME prime factor $p \le n/2+1$, so $(\varepsilon - k)$ is divisible by a split/ramified prime ideal of norm $\le n/2 + 1$!).
   - **Test whether this connects to:**
     (a) the **continued fraction** of $\sqrt{n^2+4}$ or $\varepsilon$ (Wait: $\sqrt{n^2+4} = [n; \overline{n/2, 2n}]$ for even $n$ and $[n; \overline{(n-1)/2, 1, 1, (n-1)/2, 2n}]$ for odd $n$ — **period 2 or 5**, compute explicitly and check the norms of reduced quadratic irrationals!),
     (b) **lower bounds on class number $h_K$** or **small split primes** (Mollin–Williams / Yokoi / Louboutin / Byeon–Kim theorems on Richaud–Degert fields!),
     (c) **explicit algebraic divisibility** between $\varepsilon - k_1$ and $\varepsilon - k_2$ in $\mathcal{O}_K$! (Note: $(\varepsilon - k_1) - (\varepsilon - k_2) = k_2 - k_1 \in \mathbb{Z}$! So any prime ideal $\mathfrak{p}$ dividing both $\varepsilon - k_1$ and $\varepsilon - k_2$ must divide $k_2 - k_1$ — derive the exact refinement of Bézout Theorem 3.4 inside $\mathcal{O}_K$!)
3. **Prove the corrected Theorem 4.3** (`g ∈ ℚ[m], g^2+4 = q^2 ⇒ g.natDegree = 0`, and `g ∈ ℤ[m] ⇒ g = 0`) cleanly with a complete proof and Lean 4 skeleton.
4. **Rank all new lemmas** (Discovery Class 1–5, Difficulty 1–5, exact status `PROVED`/`CANDIDATE`/`BARRIER`) and note whether real quadratic field theory yields ANY unconditional obstruction to $a(n) = 0$.

Write `findings/a109905/waves/WAVE_002/AGENT1.md` and conclude with a 3-line summary.
