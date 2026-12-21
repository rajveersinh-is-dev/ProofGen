Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, honest Markdown report for Project A109905 Wave 12 Agent 2:
**Chen (1978) / Pan (1978) Exact BV-Only Upper-Bound Functional for Twin Primes & A109905 Pairs (25.0% -> 25.5%).**
We know BV level `θ = 1/2` gives `4 = 2/θ` (`25.0%` global density for A109905, flat under 1-step Buchstab).
Check precisely:
1. State the exact switching/weighting identity of **Chen (1978)** (*Sci. Sinica* 21:421–430) that improves the twin-prime upper-bound constant from `8 C_2` (`4 · S`) to `7.8342 C_2` (`3.9171 · S`) using BV level `1/2` (or clarify if Chen 1978 used **Pan's mean-value theorem / Halberstam–Richert Ch. 9**!).
2. Recall the exact **Selberg–Buchstab–Chen inequality** (e.g., for `A = {(ap+b)/c : p ≤ k_1 X, p ≡ 1 (mod k_1)}`):
     `S(A, P, z) ≤ S(A, P, X^{1/10}) - (1/2) ∑_{X^{1/10} ≤ q < X^{1/3}} S(A_q, P, X^{1/10}) - (1/2) ∑_{X^{1/3} ≤ q < X^{1/2}} S(A_q, P, X^{1/10}) + ...`
   Wait: that `(1/2)` weight is Chen's **lower** bound for `p + 2 = P_2`! What is the exact **upper** bound weight for `p + 2` *prime*?
   Write out the exact mechanism (counting primes `p + 2` via `1_{p+2 prime} ≤ 1_{gcd(p+2, P(z)) = 1} - (1/2) ∑ ...`? No, if `p+2` is prime it has NO factor `q < z` at all, so the extra subtraction must come from switching `S(A, P, z)` to `#{q_1 q_2 - b prime}` for `q_1, q_2` in a narrow box, OR upper-bounding the `P_2` terms with a sieve!).
3. Check rigorously whether ANY part of Chen's 1978 upper-bound constant `7.8342` (specifically: `7.8342 / 2 = 3.9171`!) is genuinely known unconditionally under **standard BV (`θ = 1/2`) alone**, and whether it transfers to `A = {(ap+b)/c : p ≤ k_1 X, p ≡ 1 (mod k_1)}` with `k_1, k_2 ≤ (log X)^2`. Mark every step `PROVED`, `CANDIDATE`, or `CITATION_GAP`.
End with a 3-line summary.