Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a sharp, honest Markdown audit report for Project A109905 Wave 8 Agent 2:
**Strict Hypothesis Audit of Pan (1978) / Chen (1978) / Fouvry-Grupp (1986) / Wu (2004) for A109905 (25.0% -> 28.1%-29.27%).**
Recall our pair count reduces to counting primes p <= k_1 X with p == 1 (mod k_1) such that
  (a p + b) / c  is prime,
where g = gcd(k_1, k_2), a = k_2/g <= (log X)^2, c = k_1/g <= (log X)^2, b = (k_1-k_2)(1+k_1 k_2)/g with |b| <= (log X)^6, gcd(a, b) = 1.
Audit ruthlessly (do NOT assume uniformity without proof!):
1. In **Bombieri-Friedlander-Iwaniec (Acta Math. 1986, Thms 1/2/3)**, what is the exact dependence on the residue class a_0 in E(X; q, a_0) = pi(X; q, a_0) - li(X)/phi(q)? Specifically: if we substitute p = 1 + k_1 m, the condition a p + b == 0 (mod d) becomes m == -(a+b)(k_1 a)^{-1} (mod d), which is NOT a fixed integer residue class a_0! Can BFI (1986) be applied to a *linear congruence* a p + b == 0 (mod d) with |a| <= (log X)^2 and |b| <= (log X)^6, or does BFI Theorem 1 require a FIXED nonzero integer a_0?
2. What about **Pan (1978) / Chen (1978) / Bombieri-Davenport (1966)** using ONLY standard Bombieri-Vinogradov (theta = 1/2)? Does standard BV tolerate arbitrary varying residue classes (a_0, q) = 1? YES! So verify whether **Chen (1978) / Halberstam-Richert-style BV+Buchstab** gives a strictly better constant than 4 (e.g. 3.917 or 3.56?) unconditionally and uniformly in k_1, k_2 <= (log X)^2!
3. Give the exact honest status label (PROVED / CANDIDATE / REFUTED / CITATION_GAP) for each step in the chain 25.0% -> 25.5% -> 28.1% -> 29.27% -> 50.0%.
End with a 3-line summary.