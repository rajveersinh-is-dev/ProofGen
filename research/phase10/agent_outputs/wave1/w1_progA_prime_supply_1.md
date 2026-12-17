I'll start by inspecting the two Lean files and the surrounding project context.
I have the two files' full content. Let me pull in the surrounding context (statement, obstructions, seed) to understand exactly what is already established.
I have the full context now. This is the Erdős 479 reduction where the target `ReciprocalFourPrimeSupply` asks for primes `p < q` with `q ∣ 4^p - k` and `q ≡ a_p mod ord_p(4)`. Let me set up computational experiments for `k = 6, 10, 12` to see the actual distribution before formulating a theorem.
Python 3.15 is available (no sympy), so I'll write self-contained number-theory helpers. Let me build an exploration script for `k = 6, 10, 12`.
The first data is informative: for `k=6, p=19`, `4^19-6 = 2·47189·2912521`, and neither factor is `≡ 7 mod 9`. Also I can see the structural fact `a_q ≡ p (mod e_q)` holds automatically. Let me examine the known successful witnesses and larger ranges.
