Do NOT call any tools. Write a sharp, rigorous Markdown report (550-800 words) for Project A109905 Wave 5 Agent 4 (Horn I-bis: Ramified Primes q | N^2 + 4 & Non-Horn-I Constructive Barriers).
For any zero N > 54 of A109905 with minimal covering prime set Q, partition Q into three disjoint subsets:
- Q_in  = {q in Q : q | N}        (gives nu_q = 2 for odd q, 1 for q = 2),
- Q_ram = {q in Q : q | N^2 + 4, q nmid N} (gives nu_q = 1 for odd q; only q == 1 mod 4 can lie in Q_ram!),
- Q_out = {q in Q : q nmid N(N^2 + 4), ((N^2+4)/q) = +1} (gives nu_q = 2).
Prove rigorously:
1. Horn I-bis: 2^{|Q_in|} <= N and 2^{|Q_ram|} <= N^2 + 4 (in fact 5^{|Q_ram|} <= N^2 + 4 since every odd q in Q_ram satisfies q == 1 mod 4, so q >= 5!).
   Hence |Q_in| + |Q_ram| <= log_2 N + log_5(N^2 + 4) = (1 + 2/log_2 5) log_2 N + o(1) ~ 1.861 * log_2 N!
   (Verify: can q = 3 lie in Q_ram? N^2 + 4 == N^2 + 1 mod 3, never 0 mod 3! Can q = 2 lie in Q_ram? If 2 | N^2+4 then 2 | N, so 2 in Q_in, NOT Q_ram! Therefore EVERY q in Q_ram satisfies q == 1 mod 4, hence q >= 5!!)
2. Combine with Theorem J2 (|Q| >> N^{1/5} / (log N)^{8/5}):
   |Q_out| >= |Q| - 1.862 * log_2 N >> N^{1/5} / (log N)^{8/5}!
   Thus neither dividing N nor dividing N^2 + 4 can supply more than O(log N) covering primes!
3. Check the CRT cost of making N satisfy ((N^2+4)/q) = +1 for r = |Q_out| distinct primes q_1, ..., q_r:
   for each odd q_i >= 5, exactly (q_i - 3)/2 (if q_i == 1 mod 4) or (q_i - 1)/2 (if q_i == 3 mod 4) nonzero residues mod q_i satisfy ((N^2+4)/q_i) = +1, so the fraction of admissible N mod prod q_i is ~ 2^{-r} (matching Wave 2 Horn II!).
4. State the exact remaining constructive frontier for Programme B and finish with a 3-line summary.