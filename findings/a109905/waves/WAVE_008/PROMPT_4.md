Do NOT call any tools. Strictly OEIS A109905 ONLY (do not mention any other problem). Be concise (500-650 words).
Write a rigorous, honest Markdown report for Project A109905 Wave 8 Agent 4:
**Conditional Resolution Map for A109905 (GRH, EH, Bateman-Horn, Schinzel, Dickson, Cramér) & Real Quadratic Field Obstructions.**
We know Outcome B (noAdditionalZeros) holds heuristically with overwhelming margin (E[#{zeros > 10^9}] ~ sum_{N>10^9} exp(-N/(4 log N))), yet unconditionally we have 25.0% global density (Programme A) and |Q_out| >> N^{1/5}/(log N)^{8/5} (Programme B).
Determine with exact logical rigor:
1. Does **GRH** alone prove a(N) > 0 for all sufficiently large N? Check carefully! (Hint: GRH bounds character sums & primes in APs q <= X^{1/2-eps}, and bounds the least split prime in K = Q(sqrt(N^2+4)) by O((log N)^2), AND gives primes in short intervals [x, x + x^{1/2+eps}] — does ANY of these produce a prime of the quadratic form k(N-k)+1 for 1 <= k <= N/2? Be exact and honest!)
2. Does **Elliott-Halberstam (EH)** alone prove a(N) > 0 for all large N? (Careful: EH gives primes in APs up to X^{1-eps}, which pushes our global density from 25.0% to 50.0% — NOT to 100% or all large N! Verify!)
3. Does **Cramér's conjecture** on prime gaps imply a(N) > 0 for all large N? (Careful: prime gaps are about consecutive integers, not values of P_N(k)!)
4. What about **uniform Bateman-Horn / uniform Hardy-Littlewood / uniform Dickson** or **effective prime-gap-in-quadratic-progressions**? State the **weakest known standard conjecture** that implies a(N) > 0 for all sufficiently large N (and distinguish fixed-N vs varying-N!).
5. State whether ANY new angle in K = Q(sqrt(N^2+4)) (e.g., splitting prime ideal density, Brauer-Siegel, Siegel zero) breaks even the conditional GRH barrier.
End with a 3-line summary.