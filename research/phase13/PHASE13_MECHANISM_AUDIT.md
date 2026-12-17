# Phase 13 --- Mechanism Audit: Can Classical Infinitude Proofs Reach `A(k)`?

**Agent S4 (Mechanism Inventor / Literature). Status: research note, not a proof.**
`A(k) = {n >= 1 : n | 2^n - k}`; `K_remaining = Z \ ({0,-1,1} u {±2^i : i >= 1})`.
No web search was available (HTTP 402), so nothing below relies on an external fetch; literature statements are either in the local corpus or marked not locally verifiable. Labels: **[PROVED] [CONDITIONAL] [COMPUTED] [HEURISTIC] [REFUTED] [OPEN]**.
Sources read: `research/phase10/PHASE10_PRIME_SUPPLY_ATTACKS.md`, `PHASE10_UNRESOLVED_OBLIGATIONS.md`, `research/phase12/PHASE12_ANALYTIC_CONDITIONAL.md`, `ProofGen/Erdos479/SubclassClassification.lean`, `research/phase10/agent_outputs/wave2/w2_literature_researcher.md`, `research/phase13/PHASE13_UNRESOLVED_OBLIGATIONS.md`, `PHASE13_RECURSION_LEDGER.md`.

## 0. Common setup, notation, and rigidity

For an odd prime `p ∤ k` with `k ∈ <2>` in `F_p^x`: `d_p = ord_p(2)`, `a_p ∈ [0,d_p)` with `2^{a_p} ≡ k (mod p)`. Project base-4 convention for even `k`: `D_p = ord_p(4)`, `A_p = log_4 k`, `P_k = {p : ord_p(k) = ord_p(4)}`; on `P_k`, `gcd(A_p,D_p) = 1` **[PROVED-LEAN]**. The dictionary is `a_p ≡ 2 A_p (mod d_p)` and `D_p = d_p / gcd(d_p,2)` **[PROVED]**.

**Fact 0.1 (supply dictionary). [PROVED]** For odd prime `p ∤ k`: `p | 2^n - k` with `k ∈ <2> (mod p)` iff `n ≡ a_p (mod d_p)`. (Elementary cyclic group; the base-4 Lean form is `four_pow_sub_dvd_iff_discreteLog`.)

**Fact 0.2 (structure recorded in Lean). [PROVED-LEAN]** For `n ∈ A(k)`: `orderOf (k : ZMod (oddPart n)) = orderOf (2 : ZMod (oddPart n)) / gcd (orderOf (2 : ZMod (oddPart n))) n` (`orderOf_k_eq_orderOf_two_div_gcd_of_mem_A`); for `k ∉ {0,1,-1}` and any `L`, `{n ∈ A(k) : orderOf (2 : ZMod (oddPart n)) <= L}` is finite (`finite_mem_A_of_orderOf_two_le`); the two-large-order-primes law (`finite_mem_A_lt_two_large_order_primes`) and Lemma U (`admissibleFourPrimes_discreteLog_endpoint_finite`) hold. If `k` is odd then every `n ∈ A(k)` is odd **[PROVED]** (`2^n - k` odd).

**Fact 0.3 (power transfers). [PROVED-LEAN]** For even `c`: `t ∈ A(c)` implies `2^r t ∈ A(c^(2^r))` (`even_base_two_pow_transfer_mem_A`), and more generally `m t ∈ A(c^m)` when `m` is even, `p-1 | m` for odd `p | m`, and `Nat.Coprime c.natAbs (oddPart m)` (`even_base_unified_power_transfer_mem_A`). This is the main transfer of infinitude between `k`-values recorded in the files read; it moves along `k -> k^m`, so applied to a hypothetical seed `c ∈ K_remaining` it would stay in `K_remaining` (e.g. `3 -> 9 -> 81`), but no seed is known.

**Fact 0.4 (disjointness). [PROVED]** If `k_1 != k_2` and `n ∈ A(k_1) ∩ A(k_2)`, then `n | |k_1 - k_2|`. Hence known families for distinct `k` cannot be recycled: `A(-1) ∩ A(-1-2^j) ⊆ {1}`.

**Fact 0.5 (homogeneity rigidity). [PROVED]** Suppose a mechanism yields infinitely many `n`, and for every `p | n` an exponent `A` *independent of `p`* with `n ≡ A (mod d_p)` and `2^{a_p} ≡ k (mod p)`, `a_p ≡ A (mod d_p)`. Then `k = 2^A`: indeed `k ≡ 2^A (mod p)` for infinitely many primes `p`, so `k - 2^A = 0`. With a fixed sign twist (`2^{d_p/2} = -1`) the conclusion becomes `k = ±2^A`.
**Consequence [PROVED]:** every mechanism whose target exponent is constant is confined to `k ∈ {±2^i}` --- exactly the classes `K_remaining` excludes. A mechanism for `K_remaining` must make `a_p` genuinely vary with `p`.

**Three ingredients of any mechanism. [PROVED]** A mechanism for `A(k)` must supply
(i) a seed `n_0 ∈ A(k)`,
(ii) a closure `n -> Φ(n)` with `Φ(n) ∈ A(k)` whenever `n ∈ A(k)`, and
(iii) unboundedness (`Φ(n) > n` or infinite branching).
The classical proofs provide all three for their `k`; for `k ∈ K_remaining` only (i) is known (single witnesses, e.g. `10669 ∈ A(6)` [PROVED-LEAN]), and neither (ii) nor (iii) is available.

**Target dichotomy [PROVED].** Every classical proof below is of one of two shapes:
(H) it forces `n ≡ 1 (mod e_p)` for a modulus `e_p` attached to `p` (Carmichael, Frobenius, Lucas--Carmichael up to sign);
(V) it forces `n ≡ a_p (mod d_p)` with `a_p` a genuine discrete logarithm (the twisted AGP and the coupled systems).
Shape (H) can only reach `k = ±2^A` by Fact 0.5. Shape (V) is not a statement about a fixed group, and is exactly where all the difficulty sits.

## 1. Carmichael numbers

### 1.1 Mechanism reconstruction

- **Korselt criterion. [PROVED]** A composite odd `n` is Carmichael iff `n` is squarefree and `p - 1 | n - 1` for every prime `p | n`. Then `2^{n-1} ≡ 1 (mod p)` for all `p | n`, so `n | 2^n - 2`.
- **Chernick's construction. [PROVED]** If `6m+1, 12m+1, 18m+1` are prime, then `n = (6m+1)(12m+1)(18m+1)` is Carmichael: `n - 1 = 36m(36m^2 + 11m + 1)`, divisible by `6m`, `12m`, `18m`.
- **AGP subset-product. [PROVED in literature]** Choose a smooth `L`, let `P = {p prime : p - 1 | L}`, and find a subset `S ⊆ P` with `∏_{p∈S} p ≡ 1 (mod L)`. Then `n = ∏_{p∈S} p` has `p - 1 | L | n - 1` for every `p | n`. The subset-product lemma converts the finite pool into a solution of the congruence.

### 1.2 Exactly where `n ≡ 1 (mod p-1)` is used

In Fermat's theorem, once per prime divisor: `2^{n-1} ≡ 1 (mod p)`, hence `2^n ≡ 2 (mod p)` **[PROVED]**. The target is therefore `k = 2`, the fixed point of `x -> 2^x` on exponents. The modulus `p-1` (not `d_p`) is used only to make the pool finite: `p - 1 | L` has finitely many solutions for fixed `L` **[PROVED]**.

### 1.3 Can `a_p` (a discrete log, `gcd(a_p,d_p) = 1`) replace `1`?

- **Local step: yes. [PROVED]** If `n ≡ a_p (mod d_p)` then `2^n ≡ k (mod p)`; this is Fact 0.1 and needs no homogeneity.
- **CRT consistency. [PROVED]** The system `{n ≡ a_p (mod d_p) : p ∈ S}` is solvable iff `a_p ≡ a_q (mod gcd(d_p,d_q))` for all `p,q ∈ S`. Since `gcd(A_p,D_p) = 1` on `P_k` **[PROVED-LEAN]**, compatibility modulo `2` is automatic on `P_k` whenever both `D_p,D_q` are even. For a common odd `ℓ | gcd(d_p,d_q)`, the condition is a joint Chebotarev condition on `p,q` in the Kummer extension `Q(ζ_ℓ, k^{1/ℓ})` **[PROVED, standard Kummer theory]**; it is not automatic and not implied by `p - 1 | L`.
- **Uniform-multiplier template: impossible. [PROVED]** Suppose all `p ∈ S` satisfy `p ≡ 1 (mod L)` (so `n ≡ 1 (mod L)` automatically). Then `n ≡ 1 (mod d_p)` for all `p`, while membership needs `n ≡ a_p (mod d_p)`; hence `a_p ≡ 1 (mod d_p)`, i.e., `k ≡ 2 (mod p)` for all `p ∈ S`. For fixed `k != 2` this forces `p | k - 2`, so `S` and `n` are bounded.

### 1.4 No-go for the untwisted Carmichael mechanism

**Theorem 1.4. [PROVED]** Let `n` be odd with `p - 1 | n - 1` for all `p | n`. Then `2^n ≡ 2 (mod n)`, hence `n ∈ A(k)` iff `k ≡ 2 (mod n)`. For fixed `k != 2` this gives `n | |k - 2|`, so only finitely many such `n` lie in `A(k)`.
*Proof:* `2^n ≡ 2 (mod p)` for each `p | n`, then CRT. `[]`
Thus no infinite Carmichael-type family can live in `A(k)` for `k != 2`; in particular the whole AGP output is useless for `K_remaining` **[PROVED]**.

### 1.5 The twisted AGP mechanism and its exact obstruction

Let `S` be a finite set of odd primes, `L = lcm_{p∈S} d_p`, `n = ∏_{p∈S} p`, and assume `k ∈ <2>` modulo every `p ∈ S`. Then `n ∈ A(k)` iff `n ≡ a_p (mod d_p)` for all `p ∈ S` **[PROVED]** (Fact 0.1 + CRT). Put `A = n mod L`. Since `p ≡ 1 (mod d_p)`, this is equivalent to the fixed-point system `∏_{q∈S, q!=p} q ≡ a_p (mod d_p)` for all `p ∈ S` (which also gives `A ≡ a_p (mod d_p)`). Necessarily `A ∈ H_S := <p mod L : p ∈ S>` (trivially, as `A = ∏ p`).

- For `k = 2`, `a_p = 1` and `A = 1`, so the homogeneous AGP lemma applies **[PROVED]**.
- For `k != 2`, `a_p != 1` for all but finitely many `p` **[PROVED]**, so `A != 1` and the fixed-point system is nontrivial.
- Whether `H_S` contains the CRT element `A` for infinitely many growing `S` is **[OPEN]**; no proof and no counterexample are known for any `k ∈ K_remaining`.
- The smallest cases are exactly the project's network criteria: for `|S| = 2`, `q ≡ a_p (mod d_p)` and `p ≡ a_q (mod d_q)` (reciprocal pair); for `|S| = 3`, `qr ≡ a_p`, `pr ≡ a_q`, `pq ≡ a_r` modulo `d_p, d_q, d_r` [PROVED, specialization of the squarefree network theorem].

### 1.6 Chernick's linear-form trick under the twist

Chernick sets `p_i = a_i m + 1` with `a_i | 36(36m^2 + 11m + 1)`, so `p_i - 1 | n - 1` holds by construction and `m` is a free parameter.
Under the twist the requirement becomes `a_{p_i} ≡ A (mod d_{p_i})` for a common `A` with `n ≡ A (mod L)`.
But `a_{p_i} = log_{p_i} k` is a function of the prime `p_i` in a Kummer extension whose conductor grows with `d_{p_i}`; the linear-form parameter `m` can adjust `p_i` modulo fixed integers, not `a_{p_i}`.
Hence the Chernick template does not twist **[PROVED for the template; the general question is OPEN]**.

## 2. Frobenius pseudoprimes (Grantham)

### 2.1 Framework

Let `f ∈ Z[x]` be monic of degree `D`, `R_p = (Z/p)[x]/(f)`, and for `p ∤ disc(f)` let `e_p = ord_{R_p^x}(x)` (the order of the root `x` in the unit group). Then `x^n ≡ x (mod p, f)` iff `e_p | n - 1` **[PROVED]**; and `e_p | p^D - 1` because `x^{p^D} = x` in the splitting algebra **[PROVED]**. Grantham's theorem: for every `f` there are infinitely many composite `n` with `x^n ≡ x (mod n, f)` **[PROVED in literature; not re-verified here]**. The group-theoretic content is that `F_p` acts on the roots and `x^{n} = x` is the fixed-point equation of the power map, so the condition is always `n ≡ 1` modulo the order of `x`.

### 2.2 Can a Frobenius-style condition produce `2^n ≡ k`?

- For `f = x - 2` (`D = 1`), `e_p = d_p`, and the condition is exactly `n ≡ 1 (mod d_p)`, i.e., `2^n ≡ 2 (mod p)`: the homogeneous target `k = 2` **[PROVED]**.
- A twisted condition `x^n ≡ x^A (mod p, f)` for a *fixed* `A` gives `n ≡ A (mod e_p)`; for `f = x - 2` this gives `2^n ≡ 2^A (mod p)` for all `p | n`, hence `k = 2^A` by Fact 0.5 **[PROVED]**. With a fixed sign twist, `k = ±2^A`; no `k ∈ K_remaining` is of this form.
- A *varying* target `A = a_p` is not a Frobenius condition in a fixed group: `a_p` is a discrete logarithm in `F_p^x`, and `e_p | p^D - 1` while `d_p | p - 1`; in the base-2 linear case `e_p = d_p`, and `d_p | L` for all `p | n` would force `n` finite by `finite_mem_A_of_orderOf_two_le` **[PROVED-LEAN]**. Thus any infinite construction needs unbounded `e_p` and unbounded Kummer conductors `Q(ζ_{d_p}, 2^{1/d_p}, k^{1/d_p})` **[PROVED]**.

**Verdict.** The Frobenius framework contributes flexibility in the *modulus* `e_p`, never in the *target*: the fixed-target analysis reduces it to the product obstruction of §1.5, and the varying-target version is exactly the discrete-log supply **[OPEN]**.

## 3. Sorenson--Webster constructions for Lucas--Carmichael numbers

- **Criterion. [PROVED, standard]** For a Lucas sequence `U(P,Q)` with discriminant `D = P^2 - 4Q`, a squarefree `n` with `(D/n) = -1` and `p + 1 | n + 1` for every `p | n` is Lucas--Carmichael. Sorenson--Webster prove infinitely many such `n` **[PROVED in literature]**, by the AGP template with `p + 1 | L` and a subset product `n ≡ -1 (mod L)`.
- **Why `p+1`: [PROVED, standard]** If `(D/p) = -1`, the roots `α, β` of the Lucas characteristic polynomial lie in `F_{p^2}^x` with `α^{p+1} = αβ = Q`; for `Q = 1` the relevant exponent divides `p + 1`, and `n ≡ -1 (mod p+1)` makes the `n`-th power the inverse. If `(D/p) = +1` the exponent divides `p - 1`, which is the Carmichael case.
- **Relative to `A(k)`. [PROVED]** `d_p = ord_p(2) | p - 1`, hence `gcd(d_p, p + 1) | gcd(p - 1, p + 1) = 2`. Therefore `p + 1 | n + 1` determines `n` modulo `d_p` only up to parity: if `d_p` is even then `n` is odd; if `d_p` is odd, nothing follows. The only prime with `d_p <= 2` is `p = 3` (`d_3 = 2`), where `n` odd gives `2^n ≡ 2 (mod 3)` **[PROVED]**.
- **The correct analogue.** For `A(k)` the needed congruence is `n ≡ a_p (mod d_p)`, a modulus dividing `p - 1`: this is the *split* case, i.e., Carmichael, not Lucas--Carmichael. Because `2 ∈ F_p^x` always, `A(k)` is intrinsically a `p - 1` phenomenon **[PROVED]**.
- **Verdict. [REFUTED]** Lucas--Carmichael numbers cannot transfer to `A(k)`: beyond `k ≡ 2 (mod 3)` and parity they carry no information about `2^n mod p`.

## 4. Novák numbers (`k = -1`)

- **Characterization. [PROVED]** `n | 2^n + 1` implies `n` odd, `d_p` even, and `n ≡ d_p/2 (mod d_p)` for every `p | n`. Equivalently `v_2(n) = v_2(d_p) - 1` for every `p | n`, hence (as `n` is odd) `v_2(d_p) = 1`, i.e., `ord_p(2) ≡ 2 (mod 4)` for every `p | n` **[PROVED]**.
- **The `3^m` family. [PROVED]** LTE gives `v_3(2^{3^m} + 1) = 1 + m >= m`, hence `3^m | 2^{3^m} + 1` for every `m`.
- **Euclid-style closure. [PROVED]** If `n | 2^n + 1` and `n` is odd, then `n(2^n + 1) ∈ A(-1)`: for odd `p | n`, LTE with `m = 2^n + 1` odd gives `v_p(2^{nm} + 1) = v_p(2^n + 1) + v_p(m) = 2 v_p(2^n + 1) >= v_p(n) + v_p(m)`, so `n(2^n + 1) | 2^{n(2^n+1)} + 1`. Hence `A(-1)` is infinite. This is the coupled system of §5 with `m = 2^n + 1`: `(S1)` holds by construction, and `(S2),(S3)` hold because `ord_n(-1) = ord_m(-1) = 2` and `m` is odd **[PROVED]**.
- **Kalmynin's lower bounds. [PROVED in the cited literature]** The local literature audit records a 2018 quantitative lower bound for `# {n <= x : n | 2^n + 1}`; the exact exponent is not reproducible in this environment and is **[OPEN]** here.
- **What is special about `k = -1`. [PROVED]** `k` is torsion (`k^2 = 1`), so `a_p = d_p/2` is a *fixed fraction* of `d_p`, and the coupled conditions `k^{m-1} ≡ 1` are automatic for odd `m`. No discrete log has to be controlled.
- **Generalization to `k = -1 - 2^j`.** `j = 0` gives `k = -2` (Ngai--Lam--Wong, known infinite); `j >= 1` gives `-3, -5, -9, ...`, all in `K_remaining`. **[PROVED]** `A(-1) ∩ A(-1-2^j) ⊆ {1}`: if `n ∈ A(-1)` and `p | n`, then `2^n ≡ -1 (mod p)`, whereas the target would need `2^n ≡ -1 - 2^j`, forcing `2^j ≡ 0 (mod p)`. **[PROVED]** `3^m ∉ A(-1-2^j)` for all `m >= 1`, since `2^{3^m} ≡ -1 (mod 3^m)`. A new coupled invariant (the system of §5) is required; its existence is **[OPEN]**.

## 5. Ngai--Lam--Wong coupled invariant (`k = -2`) and the general 2-step system

- **Recorded invariant. [PROVED in the local literature audit]** The NLW proof for `k = -2` uses the coupled invariant `n even, n | 2^n + 2, n - 1 | 2^n + 1`; the bare map `n -> 2^n + 2` fails: `946 ∈ A(-2)` maps out **[COMPUTED, recorded]**. `k = -2` is itself in the `±2^i` family, so it is not in `K_remaining`; the question is whether the invariant generalizes.
- **Why the second component is stable. [PROVED]** If `n - 1 | 2^n + 1` and `n' = 2^n + 2`, then `n' - 1 = 2^n + 1 ≡ 0 (mod n - 1)`: the condition `n - 1 | 2^n + 1` passes to `n' - 1 | ...` at least divisibly. The failure recorded at `946` is in the first component `n | 2^n + 2`, which needs `(-2)^{t-1} ≡ 1 (mod oddPart n)` with `t = (2^n + 2)/n` **[PROVED reformulation]**.
- **Exact 2-step system. [PROVED]** Let `n ∈ A(k)`, `m >= 1`, `gcd(n,m) = 1`, `N = nm`. Then `N ∈ A(k)  <=>  k^m ≡ k (mod n)  and  (2^m)^n ≡ k (mod m)`. If one additionally asks `m | 2^n - k` (so `2^n ≡ k` modulo both `n` and `m`), both conditions collapse to `k^m ≡ k (mod nm)`, giving the sufficient system `(S1) m | 2^n - k`, `(S2) m ≡ 1 (mod ord_n(k))`, `(S3) m ≡ 1 (mod ord_m(k))`, where the order forms require `gcd(k, nm) = 1` **[PROVED]**.
- **Worked instance. [COMPUTED]** `k = -2`, `n = 6`, `m = 11`: `11 | 2^6 + 2 = 66`; `(-2)^11 ≡ -2 (mod 6)` and `2^6 ≡ -2 (mod 11)`; indeed `66 ∈ A(-2)` (`2^66 + 2 ≡ 0 mod 66`). Here `gcd(k,n) = 2`, so the order form must be read as the congruence form.
- **No 2-step chain is known for `k ∈ K_remaining`. [OPEN]** For `k = -2` the invariant is a 2-step object; for `k ∈ K_remaining` the analogous object would need `m ≡ 1 (mod ord_n(k))` and `m ≡ 1 (mod ord_m(k))` simultaneously with `m | 2^n - k`, and no such pair `(n,m)` has been recorded.
- **2-adic obstruction. [PROVED]** For even `k` with `s = v_2(k)` and any `N ∈ A(k)` with `N > s`, `v_2(2^N - k) = s`, hence `v_2(N) <= s`. In the 2-step system `N = nm` with `n` even (which happens for `k = -2`), `m` must be odd when `s = 1`. The naive closure `m = 2^n - k` is even for even `k`, so for even `n` it violates this whenever `s = 1`; for `k = -2`, `m = 2^n + 2` is even. For `k = -1`, `m = 2^n + 1` is odd and `k^m = k`: that is Novák's closure.
- **`m = q` prime. [PROVED reduction]** Then `ord_q(k) | q - 1`, so `(S3)` is automatic and `(S2)` reads `q ≡ 1 (mod ord_n(k))`. The system is `q | 2^n - k` and `q ≡ 1 (mod ord_n(k))`, a PSP-type supply condition (`PHASE13_UNRESOLVED_OBLIGATIONS.md` §2.3), still **[OPEN]**; in the `X(n)` language `ord_n(k) | X(n)·liftingExcess(n)` **[PROVED-LEAN]**.
- **Solvability for other `k`.** For `k = ±1` the order conditions are trivial **[PROVED]**. For `k ∈ K_remaining` no solution chain is known and none is excluded **[OPEN]**. A necessary condition is that `m` be a simultaneous `1`-residue modulo `lcm(ord_n(k), ord_m(k))` while `m | 2^n - k`; this self-referential congruence is the exact obstruction.

## 6. Candidate mechanism: Chebotarev-seeded twisted subset product

**Idea. [CONDITIONAL]** Keep the AGP mechanism but replace the target `1` by the discrete-log class `A`, and choose the prime pool so that `A` is the common class.

**Exact construction.** Fix `k ∈ K_remaining` (base 2 for simplicity; the base-4 form uses `D_p, A_p` on `P_k`). Let `L` be smooth and `A ∈ (Z/L)^x`. Put `P(A,L) = {p odd prime : p - 1 | L, p ∤ k, k ∈ <2> (mod p), A ≡ a_p (mod d_p)}`. Find a squarefree `S ⊆ P(A,L)` with `∏_{p∈S} p ≡ A (mod L)` and set `n = ∏_{p∈S} p`.

**Exact congruences.** `(C1) A ≡ a_p (mod d_p)` for all `p ∈ S`; `(C2) ∏_{p∈S} p ≡ A (mod L)`.

**Proof sketch. [PROVED]** If `(C1),(C2)` hold, then for each `p ∈ S`, `d_p | L` and `n ≡ A ≡ a_p (mod d_p)`; Fact 0.1 gives `2^n ≡ k (mod p)`. As the `p` are distinct, `n | 2^n - k`. `[]`

**Computed support. [COMPUTED]** For `L = lcm(1..y)` and `k` in `{3,5,6,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,24,25,26,27,28,29,30}` I searched all subsets of `P = {p : p - 1 | L}` satisfying the fixed-point form of `(C1),(C2)`.
- `y <= 14` (`|P| <= 65`): no coherent set of size `>= 3`; only isolated size-2 sets (`k = 7,12,13,15,18,23`).
- `y = 15,16,18,20` (`|P| = 65,80,147,251`): coherent triples exist, e.g. `k = 18, S = (5,29,131), n = 18995`; `k = 23, S = (3,5,37), n = 555`; `k = 29, S = (3,7,37), n = 777`; `k = 7, S = (13,103,2861), n = 3830879` (each verified by `pow(2,n,n) == k % n`).
Beyond `y = 14` the search was restricted to `|S| = 3`.

**Precise missing lemma (Twisted AGP Lemma).** *For every even `k ∈ K_remaining` there are infinitely many smooth `L` and subsets `S_L ⊆ P(A_L, L)` with `|S_L| -> ∞` satisfying `(C1),(C2)` for some `A_L`.* Equivalently: `A_L` lies in the squarefree subset-product set of `P(A_L, L)` modulo `L`.

**Two sub-obstructions. [PROVED/OPEN]**
(i) *Semigroup membership:* `A ∈ H_A := <p mod L : p ∈ P(A,L)>`. This is necessary for `(C2)` and is not implied by `(C1)`. A necessary condition is `A ≡ 1 (mod ℓ^{s_ℓ})` with `s_ℓ = min_{p∈P(A,L)} v_ℓ(p-1)`, since every generator is `1` modulo `ℓ^{s_ℓ}` **[PROVED]**; this is compatible with `(C1)` but not implied by it.
(ii) *Subset surjectivity:* even with `A ∈ H_A`, one needs `A` to be a squarefree subset product, not just a product with repetitions. AGP's combinatorial lemma handles (ii) for `A = 1` **[PROVED in literature]**; no analogue is proved for `A != 1` **[OPEN]**.

**Assessment. [HEURISTIC]** The computed triples show the template is non-vacuous for `k != 2`, and the number of subsets grows like `2^{|P|}` while `|H_A| <= φ(L)`, so one expects `(C2)` to have solutions for large `L`. The honest status is a conditional mechanism with a precise missing lemma, not a proof.

## 7. Bottom line

| Mechanism | Target exponent | Modulus | Forced equation | Reach for `A(k)` |
|---|---|---|---|---|
| Carmichael / AGP | `1` | `p - 1` | `2^n ≡ 2` | `k = 2` only [PROVED] |
| Frobenius (Grantham) | `1` | `e_p` | `x^n ≡ x` | `k = ±2^A` [PROVED] |
| Lucas--Carmichael (SW) | `-1` | `p + 1` | inverse in `F_{p^2}^x` | no information beyond parity [PROVED] |
| Novák | `d_p/2` | `d_p` | `2^n ≡ -1` | `k = -1` [PROVED] |
| Ngai--Lam--Wong | coupled `1` | `ord_n(k), ord_m(k)` | 2-step system | `k = -2` known; others [OPEN] |
| Twisted AGP | `a_p` | `d_p` | fixed-point system | candidate [CONDITIONAL] |

- Carmichael and Frobenius have a constant target exponent `A` and reach only `k = ±2^A` by Fact 0.5 **[PROVED]**. Novák and NLW are homogeneous in a weaker sense: their target is a fixed torsion element or a fixed coupled residue, so the order conditions are trivial for `k = -1` and 2-step for `k = -2` **[PROVED]**.
- Carmichael (untwisted) is provably empty on `A(k)` for `k != 2` (Theorem 1.4) **[PROVED]**; Lucas--Carmichael is provably orthogonal to `ord_p(2)` beyond parity **[PROVED]**.
- The twisted subset-product mechanism survives as a candidate only in conditional form; its missing lemma is exactly the subset-product statement above **[OPEN]**.
- No mechanism in this audit proves `(A k).Infinite` for any `k ∈ K_remaining`, and none is refuted for all `k ∈ K_remaining`.
- The strongest no-go proved here is Theorem 1.4: the entire Carmichael class, including every AGP number, is disjoint from `A(k)` for `k != 2` beyond the divisors of `|k - 2|` **[PROVED]**.
- The strongest positive lead is the twisted subset product, whose missing lemma is a self-contained subset-product statement rather than a new prime-divisor distribution theorem **[CONDITIONAL]**.
