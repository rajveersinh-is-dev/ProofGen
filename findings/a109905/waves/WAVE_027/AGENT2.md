Project A109905 — Wave 27 Agent 2, Programme B: Exact Bateman–Horn / Extreme-Value L(1,χ_{N²+4}) Heuristic for Pr(a(N)=0)

HEURISTIC, not proof: Bateman–Horn predicts the mean number of prime values P_N(k) for k in the survivor set, and a Poisson approximation converts that mean λ(N) into Pr(a(N)=0)≈e^{−λ(N)}.

1. The (loglog N)² cancellation on N=P_r#

HEURISTIC: Let V(p_r)=∏_{p≤p_r}(1−ν_p/p), where ν_p=#{k mod p:P_N(k)≡0}, so ν_2=1 and ν_p=1+χ_{N²+4}(p) for odd p∤N in the usual quadratic model.

HEURISTIC: Mertens' theorem gives V(p_r)∼2C_2e^{−2γ}/(log p_r)²∼2C_2e^{−2γ}/(loglog N)², because log P_r#=θ(p_r)∼p_r and hence log p_r∼loglog N; consequently, after the pairing halving, |S(P_r#)|=(survFactor(P_r#)−1)/2∼C_2e^{−2γ}N/(loglog N)²≈0.4162N/(loglog N)² in the normalisation of the brief.

HEURISTIC: For a primorial this cancellation is exact before asymptotics: the period is N itself, so the full survivor count is NV(p_r) by CRT, and |S|V(p_r)^{-1}=(N−V(p_r)^{-1})/2∼N/2, with no (loglog N)² left at all.

HEURISTIC: Conditioning on survival divides the Bateman–Horn probability by V(p_r); writing the tail p>p_r against L(1,χ_D), D=N²+4, gives Pr(P_N(k) prime∣k∈S)∼[V(p_r)^{-1}·(1/log P_N(k))]·[A_D/L(1,χ_D)], where A_D=∏_p[(1−ν_p/p)/(1−1/p)](1−χ_D(p)/p) is an absolutely convergent Θ(1) Euler-factor correction and averaging 1/log P_N(k) over survivors contributes Θ(1/log N).

HEURISTIC: Therefore E[#primes in S(P_r#)]∼|S|V(p_r)^{-1}·A_D/(L(1,χ_D)log N)∼(N/2)·Θ(1)/(L(1,χ_D)log N)=cN/(log N·L(1,χ_{N²+4})), with c absorbing A_D, the pairing, and log P_N(k)≈2log N.

HEURISTIC: For general N the same identity is only asymptotic — survivors are counted by inclusion-exclusion/Mertens with error, not by exact CRT at period N — but the (loglog N)² in |S(N)| still cancels the (loglog N)² in V(p_r)^{-1}, leaving the displayed N/(log N·L(1,χ_D)).

2. Summability and the known zeros

HEURISTIC: If the prime values in S(N) behaved like a Poisson(λ) count, λ=cN/(log N·L(1,χ_D)), then Pr(a(N)=0)≈e^{−λ}.

HEURISTIC: For typical D, L(1,χ_D)=Θ(1) in distribution, so Pr(a(N)=0)≈exp(−cN/log N).

HEURISTIC: Extremes hurt only through large L(1,χ_D), since small L increases λ; unconditionally L(1,χ_D)≪log D∼2log N, and on GRH L(1,χ_D)≪loglog D, so even the worst case gives λ≫N/(log N)² (unconditionally) and Pr(a(N)=0)≲exp(−c′N/(log N)²) as a heuristic upper envelope.

HEURISTIC: exp(−c′N/(log N)²)=o(N^{−2}) because N/(log N)²/log N→∞, hence Σ_NPr(a(N)=0) converges heuristically and the expected number of zeros beyond any X is dominated by the first, astronomically tiny term.

HEURISTIC: At N=10^9, even N/(log N)²≈2.3×10^6, so λ is at least of order millions up to the unknown constant c′, and e^{−λ} is effectively zero; typical N gives λ∼5×10^7c, larger still.

HEURISTIC: The observed zeros {1,6,30,54} create no tension: at N=6,30,54 — including the primorials 6=P_2# and 30=P_3# — λ is only of order unity to tens, e^{−λ} is not negligible, and (loglog N) asymptotics are not yet operative.

HEURISTIC: Outcome B (noAdditionalZeros beyond 10^9) is therefore overwhelmingly favoured: the heuristic expected count of further zeros is ≪exp(−c′10^9/(log10^9)²), despite possible cross-N correlations and failures of Poisson independence, which could change c′ but not the superpolynomial decay.

NOT A PROOF PATH: proving a(N)>0 for every large N requires a lower-bound/prime-existence theorem for values of one quadratic polynomial in a short range k<N — Bateman–Horn-strength equidistribution, past the sieve parity barrier — whereas bounds on L(1,χ_D) only control the heuristic mean λ and GRH for that L-function alone still does not construct a prime value.

HEURISTIC caveat: λ is itself random through L(1,χ_D); integrating e^{−cN/(log N·L)} over the limiting distribution of L is dominated by rare large-L events, but the unconditional envelope L≪log D already caps that contribution at exp(−c′N/(log N)²), so the conclusion survives worst-case extremes.

HEURISTIC caveat: Shared large prime factors among the P_N(k) could cluster or repel prime values relative to Poisson(λ); BH predicts the mean, not the variance, so e^{−λ} should be read as the natural null model, not as a derived error bound.

Summary: On primorials the (loglog N)² factors cancel exactly by CRT, leaving heuristically λ∼cN/(log N·L(1,χ_{N²+4})).
HEURISTIC: Even maximal L(1,χ_D)≪log N gives Pr(a(N)=0)≈exp(−c′N/(log N)²), summable and astronomically small for N>10^9, consistent with no further zeros.
HEURISTIC only: Outcome B is overwhelmingly favoured, but proving it needs new prime-existence results for quadratic values; no bound on L(1,χ_D) alone closes the gap.