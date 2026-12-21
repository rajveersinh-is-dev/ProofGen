Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Markdown report for Project A109905 Wave 11 Agent 2:
**Chen (1978) Switching for 25.0% -> 25.5% (BV-Only Uniformity Audit).**
Recall:
- Wave 9 proved 1-step Buchstab at BV level theta = 1/2 is identically flat at 4 (25.0% global density for A109905).
- Our exact pair count for k_1 = Q_r m_1, k_2 = Q_r m_2 <= K = floor((log X)^2) is:
    #{p <= k_1 X : p == 1 (mod k_1), (a p + b) / c prime},
  where g = gcd(k_1, k_2), a = k_2/g, c = k_1/g, b = (k_1 - k_2)(1 + k_1 k_2)/g, gcd(a, b) = 1.
Audit ruthlessly whether **Chen's (1978) / Pan's (1978) / Bombieri-Davenport (1966) BV-only improvement** of twin primes from 8 C_2 (= 4 * S) to 7.8342 C_2 (= 3.9171 * S) — or **Chen's 1973/1978 upper-bound sieve** (note: do NOT confuse Chen's LOWER bound for P_2 with Chen's UPPER bound for twin primes!) — applies to our sequence A = {(a p + b)/c : p <= k_1 X, p == 1 (mod k_1)}!
1. State precisely HOW Chen (1978) beat 8 C_2 using ONLY Bombieri-Vinogradov (theta = 1/2): was it Chen's weighted/bilinear sieve on p + 2 = q_1 q_2, OR **Bombieri-Davenport's (1966)** theorem (which got 8 C_2, NOT < 8 C_2!), OR **Pan's (1978) / Chen's (1978) 7.8342 C_2** (which uses Chen's switching identity + a 1-parameter weighted sieve, still at BV level 1/2)?
2. Check explicitly what modulus q appears in the switched sum #{p_1 p_2 = (a p + b)/c : p_1 in [X^{1/3}, X^{1/2}]} when we write p = k_1 m + 1 and sift p by q <= X^{1/4}!
   Notice: the upper limit of (a p + b)/c is Y = k_2 X <= K X = X (log X)^2. Does the BV range Y^{1/2} / (log Y)^B absorb BOTH k_1 <= (log X)^2 AND |b| <= (log X)^6?
3. Be 100% honest: if Chen's 7.8342 C_2 uses any theorem beyond standard BV (e.g. a double-large-sieve or mean-value theorem of Halberstam-Richert Ch. 9 / Pan's mean value theorem), state its EXACT hypothesis and mark it PROVED vs CANDIDATE vs CITATION_GAP.
End with a 3-line summary.