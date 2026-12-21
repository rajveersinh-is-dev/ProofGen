Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous Markdown report for Project A109905 Wave 7 Agent 2:
**Can Chen (1978) / Pan (1978) / Fouvry-Grupp (1986) / Wu (2004) Push 4 -> 3.416 (Global Density 25.0% -> 29.27%)?**
We just established (via 1D Selberg + Bombieri-Vinogradov on p = P_n(k_1) == 1 mod k_1 and P_n(k_2) = (a p + b)/c):
  |A_{m_1}(X) cap A_{m_2}(X)| <= (4 + o(1)) S'(k_1, k_2) X / (log X)^2 + R(m_1, m_2)
which gives global unconditional lower density 1/4 = 25.0% for ALL n <= X (even and odd)!
(Note: for twin primes, 4 * (2 C_2) = 8 C_2 is HR Thm 3.11; Wu 2004 improves 8 C_2 to 6.8325 C_2 = 3.41625 * (2 C_2), which in our formula would give 1/3.41625 = 29.27%!)
Analyze with complete precision:
1. How do Chen (1978), Fouvry-Grupp (1986), and Wu (2004) beat 4 (8 C_2 -> 6.8325 C_2)? They apply the upper-bound linear sieve with Buchstab's identity to #{p <= X : p + 2 prime} (NOT lower-bound Chen switching — that's for P_2!), replacing BV level 1/2 by Bombieri-Friedlander-Iwaniec (BFI 1986) / Fouvry (1984) level 4/7 (or 1/2+delta) for well-factorable remainder weights in fixed residue class h = 2!
2. Does BFI (1986) / Fouvry (1984) apply to our varying linear forms a p + b with a = k_2/g, b = (k_1-k_2)(1+k_1 k_2)/g, and p == 1 (mod k_1), where k_1, k_2 <= (log X)^2?
   Check specifically: in BFI Theorem 1/2/3, the residue class a_0 (mod q) must be FIXED (or bounded by (log X)^C), and the error term depends on |a_0|! Here |b| <= K^3 <= (log X)^6 and k_1 <= (log X)^2! Does BFI stay uniform over a, b <= (log X)^6 and q_0 = k_1 <= (log X)^2?
3. What about the simplest post-BV improvement: just replacing Selberg's 4 by the **Bombieri-Davenport (1966) / Pan (1978) / Chen (1978) sieve constant 3.917 or 3.56** using ONLY standard BV (level 1/2)? Does Pan/Chen's BV-only Buchstab identity beat 4 (8 C_2) unconditionally and uniformly?
4. State clearly the exact frontier of global unconditional density achievable for A109905 via upper-bound pair sieves (25.0% vs ~27-29% vs Elliott-Halberstam 50%). End with a 3-line summary.