**Part 1 (odd p | n).**
Let n∈A(k), p odd prime, p|n. Then p∤k; put h=ord_p(2), e=ord_p(k), α=v_p(2^h−1), β=v_p(k^e−1). [PROVED] e|h and h/e=gcd(h,n)|n.
Write n=(h/e)m, gcd(m,e)=1. With A=2^{h/e}, k≡A^j (mod p), m≡j (mod e), and S=Σ_{i<e}A^{mi}k^{e−1−i}≡e k^{e−1} (mod p) a unit, hence
v_p(2^n−k)=v_p(A^{em}−k^e)=v_p((A^{em}−1)−(k^e−1)), and LTE gives v_p(A^{em}−1)=α+v_p(n), v_p(k^e−1)=β.
Therefore v_p(2^n−k) ≥ min(α+v_p(n),β), with equality unless α+v_p(n)=β. [PROVED]
Divisibility gives v_p(n)≤β. [PROVED] If β≤α then v_p(2^n−k)=β exactly; if β>α then v_p(2^n−k)=α+v_p(n) for v_p(n)<β−α, =β for v_p(n)>β−α, and only ≥β at equality.
Sharp p-adically: n=(h/e)p^β m' with gcd(m',e)=1 and m'≡j (mod e) has v_p(n)=β=v_p(2^n−k), so the bound cannot be lowered. [PROVED]
p=2: k odd ⇒ n odd; k=2^j u (u odd), n>j ⇒ v_2(n)≤j. [PROVED]

**Part 2 (LTE families).**
Bounded-prime-support obstruction: if v_p(n_t)→∞, then along a subsequence 2^{n_t}→ζ, a Teichmüller root of unity; n_t|2^{n_t}−k forces k=ζ, hence k=±1. [PROVED]
Thus for k∉{−1,0,1}, sup_{n∈A(k)}v_p(n)<∞ for every p: any infinite family must acquire infinitely many new primes; LTE alone cannot build it. [PROVED]
One-step lemma: if n∈A(k), q odd prime, q|2^n−k, q∤nk, q≡1 (mod lcm_{p|n}ord_p(k)), then nq∈A(k). [PROVED] The obstruction is producing such q.
For k=1−2^a p^b: β_p=b, e=1, h=ord_p(2). If h is even and k is odd, h|n forces n even while k odd forces n odd, so p∤n for every n∈A(k). [PROVED]
Counterexamples: k=−5 (p=3,h=2), k=−9 (p=5,h=4). Also n=p^t is impossible for k≠±1 by the boundedness above, so no LTE-built infinite family exists here; infinitude for such k is [OPEN].

**Part 3 (target).**
A k := {n:ℕ | 0<n ∧ (n:ℤ) | 2^n−k}.
Target: `theorem A_infinite (k : ℤ) (hk : k ≠ -1 ∧ k ≠ 0 ∧ k ≠ 1) : (A k).Infinite` [OPEN]
If it fails, A(k)⊆{∏_{p∈P}p^{a_p}: a_p≤B_p} for a finite P; LTE gives B_p but cannot force P finite. [OPEN]
Lean 4 signature of the proved law:
```lean
theorem padicVal_A (k : ℤ) (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hn : n ∈ A k) (hpn : p ∣ n) :
    let h := orderOf (2 : ZMod p); let e := orderOf (k : ZMod p)
    e ∣ h ∧ h / e ∣ n ∧ padicValNat p n ≤ padicValNat p (k^e - 1).natAbs ∧
    padicValNat p (2^n - k).natAbs ≥
      min (padicValNat p (2^h - 1) + padicValNat p n)
          (padicValNat p (k^e - 1).natAbs)
```
