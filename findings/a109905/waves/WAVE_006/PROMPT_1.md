Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Markdown proof report for Project A109905 Wave 6 Agent 1 (Global 1/8 Audit + Bombieri-Davenport 8 -> 4 Upgrade to 25%!).
PART A — Independently audit Antigravity's new GLOBAL 1/8 theorem (all n <= X, both even and odd!):
Fix r >= 1, Q_r = P_r#. For X large, K = floor((log X)^2), M = floor(K / Q_r). For 1 <= m <= M, set k = Q_r m and
  A_m(X) = {n in [2K, X] : P_n(Q_r m) is prime}.
- First moment: sum_{m<=M} |A_m| = (1+o(1)) C_r M X / log X, where C_r = (prod_{p<=p_r} p/(p-1)) * prod_{p>p_r} (1 + 1/(p(p-1))).
- Second moment: for p <= p_r, p | k_1, k_2 so omega_p = 0 and g_p(k_1,k_2) = (p/(p-1))^2; for p > p_r, avg g_p = 1 + (3p-z-2)/(p(p-1)^2).
- Paley-Zygmund gives liminf #{n<=X : a(n)>0}/X >= (1/8) * prod_{p>p_r} E[S_p]^2 / E[g_p] -> 1/8 = 12.5% as r -> inf!
Verify EVERY step and check for any hidden flaw (especially: uniform Siegel-Walfisz, uniform 2D Selberg, whether n in [2K,X] has 1 <= Q_r m <= floor(n/2), and why fixed r then r->inf is 100% rigorous).

PART B — Attack the 8 -> 4 upgrade (12.5% -> 25.0% global density!):
Using the exact identity (verified for all 1<=k1,k2<30):
  k_1 P_n(k_2) = k_2 p + (k_1 - k_2)(1 + k_1 k_2)   where p = P_n(k_1) == 1 (mod k_1),
and gcd(k_2, (k_1-k_2)(1+k_1 k_2)) = gcd(k_1, k_2) =: g, so writing a = k_2/g, b = (k_1-k_2)(1+k_1 k_2)/g, c = k_1/g,
  P_n(k_2) = (a p + b) / c   with gcd(a, b) = 1.
Can we apply the Bombieri-Davenport (1966) / Halberstam-Richert Theorem 5.8 / Montgomery-Vaughan large-sieve + Bombieri-Vinogradov upper bound (constant 4 instead of 8, i.e., 8*C_2 = 4*(2*C_2) for twin primes!) to count primes p <= k_1 X, p == 1 (mod k_1) such that (a p + b)/c is also prime, UNIFORMLY for k_1, k_2 <= (log X)^2?
WAIT — check carefully! In 1D Selberg on primes p == 1 (mod k_1) using Bombieri-Vinogradov up to modulus k_1 d <= X^{1/2-eps}, we get z = D^{1/2} = X^{1/4-eps}, so 2 / (1/4) = 8 (NOT 4!). How DOES Bombieri-Davenport get 4 instead of 8 for twin primes? (Hint: Halberstam-Richert Thm 5.8 / Bombieri-Davenport large sieve? Wait — actually HR Thm 5.8 gets 8*C_2 = 4*(2*C_2) via Selberg with z = X^{1/2-eps} on p(p+2) OR large sieve! CHECK whether it's 4 or 8 — do NOT confuse 8*C_2 with 8*(2*C_2) = 16*C_2!)
State clearly what the EXACT constant is (4 vs 8!) and whether 1/4 = 25% is unconditionally proved or has a specific gap. End with a 3-line summary.