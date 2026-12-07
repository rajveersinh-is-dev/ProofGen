Notation: Inv(Q,s) ⇔ Q odd ∧ Q|2^s−k ∧ Q≡s (mod L_Q), L_Q:=ord_Q(2); read solutionSet k as {s:∃Q Inv(Q,s)}; ExpFamAP(k) is the case S={s_0+Dt}.

1. Non-AP criterion
- NAP(k): ∃ infinite S⊆ℕ and odd Q_s (s∈S) with Inv(Q_s,s). Then S⊆solutionSet k, hence (solutionSet k).Infinite. [PROVED]
- ExpFamAP(k)⇒NAP(k) (take S={s_0+Dt}); NAP⇔Infinite by definition, so NAP is the weakest sufficient criterion and drops both the fixed D and the AP form of S. [PROVED]
- Strictly weaker: NAP requires only one Q per s with arbitrary S; AP imposes an affine S with uniform witnesses. The converse NAP⇒ExpFamAP is [OPEN] for every k (a counterexample sequence is needed); the implication is one-way.
- Recurrence criterion R(k): ∃(s_t,Q_t) with Inv(Q_0,s_0) and, for each t, a prime q_{t+1}∤Q_t such that q_{t+1}|2^{s_{t+1}}−k, s_{t+1}=s_t+L_{Q_t}, q_{t+1}≡1 (mod L_{Q_t}), Q_t≡s_{t+1} (mod ord_{q_{t+1}}(2)); set Q_{t+1}=Q_t q_{t+1}. Then Inv(Q_t,s_t) for all t. [PROVED]
- Proof: Q_t|2^{s_{t+1}}−k since L_{Q_t}|s_{t+1}−s_t; Q_t≡s_t≡s_{t+1} mod L_{Q_t}; L_{Q_{t+1}}=lcm(L_{Q_t},ord_q); modulo L_{Q_t}, Q_{t+1}≡Q_t q≡s_{t+1}; modulo ord_q, Q_{t+1}≡Q_t q≡s_{t+1} because ord_q|q−1. [PROVED]
- Steps L_{Q_t} are nonconstant once Q_t grows, so R is a genuine recurrence/tree alignment, not an AP family.

2. Obstruction
- Minimal self-congruence: for fixed odd Q, ∃s with Inv(Q,s) ⇔ Q|2^Q−k; then all such s are exactly s≡Q (mod L_Q). [PROVED]
- Proof: Inv gives s≡Q mod L_Q and 2^Q≡2^s≡k (mod Q); conversely Q|2^Q−k and s≡Q mod L_Q give 2^s≡2^Q≡k and Q≡s. [PROVED]
- Local CRT form: for Q=∏q_i (coprime), Inv(Q,s) ⇔ Q|2^s−k and ∀i: q_i(Q/q_i)≡s (mod ord_{q_i}(2)); L_Q=lcm of the local orders. [PROVED]
- Primitive-p obstruction: if p|2^s−k is primitive (ord_p(2)=s) and p^e∥Q, then Inv(Q,s) forces s|Q, Q/s≡1 (mod L_Q/s), and ord_{p^e}(k)|(Q/s−1). [PROVED]
- Proof: Q≡s mod L_Q with s|L_Q gives s|Q; then 2^Q≡k and s|Q give k^{Q/s}≡2^Q≡k mod p^e; p∤k, so ord_{p^e}(k)|(Q/s−1). [PROVED]
- Shortcut refuted: Q=p^e with p primitive and s>1. Since s|p−1, Q≡1 mod s, but Inv needs Q≡0 mod s. [REFUTED] So a primitive factor must be paired with other factors cancelling it modulo s.

3. Unconditional subclass
- A new infinite subclass of K_remaining cannot be certified from the stated data: K_remaining is not characterized here, and R still needs a prime q with q≡1 mod L_{Q_t} and Q_t≡s_{t+1} mod ord_q. [OPEN]
- Conditional theorem: any k for which the append step succeeds infinitely often has (solutionSet k).Infinite, via R. [PROVED]
- The missing unconditional input is a Linnik–Chebotarev-type theorem for primes dividing 2^s−k in prescribed residue classes; this is not available for arbitrary k. [OPEN]
- Thus generalized AP alignment is proved only as the reduction R; an unconditional new infinite subclass remains open.
