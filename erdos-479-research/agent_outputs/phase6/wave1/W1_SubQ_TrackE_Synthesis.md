[Definitions] `A(c)`, `W_k^*`, `X(n)`, `H_alt`, `ExpFamAP` are not defined in the prompt, so claims about them are [OPEN]. Only the quoted boost iff is usable. Let `q` be odd, `q∤k`, `d=ord_q(k)`, `V_q(k):=v_q(k^{q-1}-1)`.

1. [PROVED] `V_q(k)=v_q(k^d-1)`: `d|q-1` and `q∤(q-1)/d`, so LTE gives
   `v_q(k^{q-1}-1)=v_q(k^d-1)+v_q((q-1)/d)=v_q(k^d-1)`.
   [PROVED] For `p` odd and `r∤2p`: `ord_r(p^a)=ord_r(p)/gcd(ord_r(p),a)`; `ord_r(-p^a)=lcm(2,ord_r(p^a))`, i.e. `d_a` if `d_a` is even, `2d_a` if odd.
   [PROVED] For `q∤p`: `V_q(±p^a)=v_q(p^{q-1}-1)+v_q(a)=V_q(p)+v_q(a)` (LTE on `(p^{q-1})^a`): `a` changes capacities, not the set `{q:q∤p}`.
   [OPEN] `W_k^*` is undefined. If `W_k^*:={q odd:q∤k,V_q(k)>0}`, then `W_{±p^a}^*=W_p^*={q:q∤p}`; if it records `q|k-1` or order parity, then `W_{-p^a}^*` differs, e.g. all orders of `-p^a` are even.
   [PROVED, given the lemma] Every odd prime power `q^b` in a boosting chain for `n∈A(±p^a)` satisfies `b≤V_q(±p^a)`; `q|k` (e.g. `q=p`) is never boostable since `V_q(k)=0`. `v_q(a)` is the only difference from the `p` case. The number of distinct primes is not bounded.
   [PROVED] `k=2±p^a` is odd, so the same analysis applies with `V_q(2±p^a)=v_q((2±p^a)^{q-1}-1)`; no `W`-comparison follows [OPEN].

2. [PROVED] Pure `q`-boosting fixes `M=n/q^b`. A boost of size `e≥1` is legal iff `k^{q^e}≡k (mod M)` and `b+e≤V_q(k)`. Since `b` grows by `e` and `b+e≤V_q(k)<∞`, no infinite chain exists. [REFUTED] "boosting infinitely".
   [PROVED] Exact stopping exponent: `B*:=max{B: b≤B≤V_q(k), B reachable by legal increments}`. If `k^q≡k (mod M)`, then `B*=V_q(k)`; otherwise `B*` may be smaller, though a larger `e` can still jump when `k^{q^E}≡k`. Hence the final exponent is `≤V_q(k)=v_q(k^{ord_q(k)}-1)`, and pure single-prime boosting ALWAYS terminates.

3. [PROVED] Track A alone gives `n∈A(k) ⇒ oddPart(n)|k^{X(n)}-1`, `X(n)=ord_{oddPart n}(k)`, hence `X(n)|φ(oddPart n)`. With (1)-(2), `X(n)=lcm_{q^b||oddPart n} ord_{q^b}(k)`, where `ord_{q^b}(k)|q^{b-1}(q-1)` and each boosted exponent is `≤V_q(k)`; unbounded growth can only come from new distinct primes.
   [OPEN] A bridge to `H_alt/ExpFamAP` is not formulable: both are undefined, and no [PROVED] statement can mention them without axioms. Please supply their definitions and the gap invariant to close Track A/B.
