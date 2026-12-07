Investigating Track D — why `ExpFamAP` resists unconditional instantiation, and whether a weaker alignment condition suffices.
Found `ExpFamAP` at lines 328–333 — it forces every prime-power divisor of `Q_t` to align with the AP exponent. Now checking the solved cases and existing Bang/Zsigmondy machinery.
Key structural point spotted: a prime witness `Q=p` forces `p | k-2` (since `p≡1 mod ord_p(2)`), so for `k≠2` witnesses must be genuinely composite. Now running a computational search over small `k, D, s₀`.
Computation: `k=2` survives 42 AP steps, but `k=-1,3,4,5,-2` show no long AP runs — and for `k=-1` even exponents are provably impossible (`Q` odd vs `s` even mod 2). Checking the two-prime structure lemmas next.
Striking pattern for `k=-1`: at `s=9,27` the full `2^s+1` itself is aligned. Testing whether `s=3^r` always works and whether other prime factors of `s` truly obstruct.
