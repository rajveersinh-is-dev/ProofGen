Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, self-contained Markdown report for Project A109905 Wave 8 Agent 3:
**Brun's COMBINATORIAL Sieve (NOT Pure Sieve!) for Self-Contained g_2(M; A) << r^{C_0} (log r)^{D_0}.**
CRITICAL FIX from Wave 7 Agent 3:
Brun's *pure* sieve fails as r -> inf because loglog z = loglog r grows while log s = O(1), so the pure-sieve hypothesis loglog z <= log s fails!
Use **Brun's COMBINATORIAL sieve** (Halberstam-Richert Theorem 2.1 / 2.5, or Iwaniec-Kowalski Theorem 6.1):
1. Partition the primes p < z into intervals P_j = [z_j, z_{j-1}) with z = z_0 > z_1 > ... > z_J = 2 and log z_j = e^{-j/lambda} log z (parameter lambda > 0, e.g. lambda = 1/4 or 1/2; so V(z_{j-1})/V(z_j) <= (1 + o(1)) e^{2/lambda}!).
2. State the exact combinatorial truncation condition chi^-(d): for d = d_1 ... d_J (d_j | P_j), keep d iff omega(d_1) + ... + omega(d_j) <= 2b - 1 + 2j (for some integer b >= 1, or Iwaniec-Kowalski's equivalent).
3. Show the exact **remainder bound** max d <= z^{2b + 2/(1 - e^{-1/lambda})} (verify the exact geometric sum of log z_j!!). Notice this exponent s_0 = log D / log z is **COMPLETELY INDEPENDENT OF z AND r**!!
4. Show the exact **main-term error** E_2(b, lambda) using ONLY the ratio V(z_j)/V(z_{j-1}) <= A_0^{1/lambda} (a FIXED constant, NOT loglog z!). Pick explicit (b, lambda) so E_2(b, lambda) <= 1/2 unconditionally for all large r!
5. Derive the resulting explicit exponents C_0, D_0 in g_2(M; A) <= K r^{C_0} (log r)^{D_0} and the implied Horn I elimination & max Q >> N^{1/C_0} / (log N)^{D_0/C_0} — flagging every constant that Antigravity should verify in Python.
End with a 3-line summary.