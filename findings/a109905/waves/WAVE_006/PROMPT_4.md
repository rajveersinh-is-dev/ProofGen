Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Markdown report for Project A109905 Wave 6 Agent 4 (Smooth/Primorial Survivor Bounds & Horn II Constructive Frontier).
For any integer n >= 2, let S(n) = {k in [1, floor(n/2)] : forall p | n, p nmid P_n(k)} be the set of indices NOT eliminated by prime divisors of n itself.
1. Prove the exact CRT survivor count mod n:
   #{k in [0, n-1] : forall p | n, p nmid P_n(k)} = prod_{p^e || n, p=2} 2^{e-1} * prod_{p^e || n, p odd} (p - 2) * p^{e-1}.
   Verify explicitly on n = 6 (1), 30 (3), 54 (9), 210 (15), 2310 (135).
2. Deduce the exact bound on |S(n)| (accounting for k = 0 and the symmetry k <-> n - k, plus k = n/2 when n is even):
   show |S(n)| = (1/2) * (surv_mod_n - 1 - 1_{even n and n/2 survives})!
   Check on n=6 (0), 30 (1), 54 (4), 210 (7), 2310 (67)!
3. Prove unconditionally that for ALL n > 6 (even or odd!), |S(n)| >= 1, and determine the EXACT finite list of n with |S(n)| = 0 (is it ONLY n = 1, 2, 4, 6? Check carefully: for n=2, S={}; n=3, S={}; n=4, S={}; n=5, k=2 gives 2*3+1=7, 5 nmid 7 so S={2}; n=6, S={}; n=12, k=4 gives 4*8+1=33, 3|33, k=2 gives 2*10+1=21, 3|21, k=6 gives 37, 2,3 nmid 37 so S={6} -> |S(12)|=1!).
   Even better: prove an explicit asymptotic lower bound |S(n)| >> n / (loglog n)^2 as n -> inf! (Hint: prod_{3<=p|n} (1 - 2/p) >> 1/(loglog n)^2 by Mertens!)
4. Connect to Horn I-bis and Horn II: every k in S(n) (all >> n/(loglog n)^2 of them!) must be killed by primes in Q_ram cup Q_out, with |Q_ram| <= (2/log_2 5) log_2 n + o(1) and |Q_out| >> n^{1/5}/(log n)^{8/5} at CRT density ~ 2^{-r}.
   Ask sharply: is there ANY structured family where the ratio |S(n)| / n is anomalously small enough to help Programme B, or does Mertens' 1/(loglog n)^2 bound make |S(n)| always almost-linear in n?
End with a 3-line summary.