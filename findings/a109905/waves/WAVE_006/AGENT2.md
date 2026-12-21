# Project A109905, Wave 6, Agent 2

## Setup

For n ≥ 1, a(n) = #{u ≥ 1 : u ≤ n-1, u(n-u)+1 prime}. Lean's `a_pos_iff_exists_shifted_prime_factorization` states

  a(n) > 0 ⇔ ∃ p prime, u, v ≥ 1, u + v = n, u·v = p - 1.

With d = |u-v| (so d ≡ n mod 2, 0 ≤ d < n) we have uv = (n²-d²)/4, hence a(n) = #{0 ≤ d < n : d ≡ n (mod 2), (n²-d²)/4 + 1 prime}. For even n > 2, u and v are both even, so p ≡ 1 (mod 4); for odd n, uv is even.

## 1. Ford's theorem is the wrong analogy

Ford's multiplication-table theorem counts *distinct* products xy, x,y ≤ N, where collisions dominate: only Θ(N²/(log N)^δ (log log N)^{-3/2}) entries occur, δ = 1-(1+log log 2)/log 2. Here u+v = n is fixed, so a pair collides only with its swap, and the ≈ n/2 values uv+1 are distinct numbers in [2, n²/4]. Heuristically each is prime with probability ≈ 2/log(n²/4) ≈ 1/log n (factor 2 from p ≡ 1 mod 4 for even n), so

  E a(n) ≈ (n/2)·(1/log n) = n/(2 log n) → ∞.

The prediction is a(n) → ∞ with finitely many zeros (a(6) = 0 is the first even exception). This is heuristic, not proof.

## 2. Maynard–Tao: the honest verdict

Two obstructions. (a) L_i(n) = k_i n + 1 - k_i² is linear in n, but A109905 involves (n²-d²)/4+1, quadratic in (n,d); Maynard–Tao does not apply to this problem. (b) Even for linear tuples, the answer is no. The inequality ∑(∑_i 1_{L_i(n) prime} − ρ)w_n² > 0 (ρ < ¼ log k) concerns a weighted sum; it gives a positive proportion of n with ≥ m primes, never density 1. The weights are a Selberg lower-bound sieve at level R = X^{θ/2}, θ = ½; w_n² lives where ∏ L_i(n) survives the sieve, and passing from the weighted inequality to a count loses the ratio of maximal to average weight. The certified proportion is a constant bounded by θ/2 = ¼ for m = 1, smaller for m ≥ 2, and does not tend to 1 as k → ∞. Lower-bound sieves also cannot break parity, so they never certify "prime" on a full-density set. The 1/8 figure is not an asymptotic theorem I can attribute; it matches small-scale data, not a step toward 1-o(1). No positive density is known at all: the proven inclusion {a(n)>0} ⊇ {n prime} (take u = 1, v = n-1, giving p = n) has density zero.

## 3. Other tools

Divisor statistics for p-1 (Erdős–Wagstaff, Ford–Luca–Pomerance) describe how divisor pairs spread the sums u+v but give no control over the union in p. Linnik produces primes in progressions, not primes of the exact value q(n-q)+1. Short-interval results (Matomäki–Radziwiłł, Teräväinen: almost all x have ≈ H/log x primes in [x, x+H], H = x^{1/6+o(1)}) fail because consecutive candidates are spaced ≈ n apart. One rigorous reduction: Cauchy–Schwarz gives P(a(n)>0) ≥ E[a]²/E[a²]; density 1-o(1) would follow from E[a²] ~ E[a]². That second moment is a two-point correlation between (n²-d₁²)/4+1 and (n²-d₂²)/4+1, a Chowla-type statement beyond current technology.

## 4. The exact obstacles

(i) From c > 0 to 1-o(1): the parity problem. No sieve distinguishes primes from P₂, so the second moment needs an Elliott–Halberstam-type theorem for degree-2 polynomials in two variables. (ii) From 1-o(1) to all n > 54: even n²+1 prime (n even, u = v = n/2) is open, so an "all n" theorem needs a uniform effective prime-producing result plus a finite check; neither exists.

**Summary.** Heuristically a(n) → ∞, yet unconditionally only density-zero families are known. Maynard–Tao does not apply here (quadratic, not linear), and even where it applies it gives c < ¼, never 1-o(1). The remaining gaps are the parity/Chowla barrier (almost all n) and the open quadratic-prime problem (all n).