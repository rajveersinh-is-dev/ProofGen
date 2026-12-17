**1. Twisted cyclotomic repair**
[PROVED] Arithmetic: ord_19(7)=3, Q=7≡1 (mod 3), 2^8≡9≡4·7=kζ (mod 19).
[PROVED] ord_19(2)=18, so 2^56≡2^2≡4=k; LHS true. Also 4^6≡7^2≡11≡7^{-1}; untwisted ≡ζ or ≡1 false.
[PROVED iff, under link] Assume 2^n≡kζ (mod p), p∤2k.
Raise to Q: 2^{nQ}≡k^Qζ^Q≡k^Qζ, using ζ^Q=ζ (D|Q−1).
Cancel k: LHS ⇔ k^Qζ≡k ⇔ k^{Q−1}≡ζ^{−1}; every step reversible.
[REFUTED bare iff] Without link, p=19, ζ=7, Q=7, n=1, k=4: LHS 2^7−4≡10≠0, RHS 4^6≡11 true.
Hence counterexample and twisted iff: [PROVED]; unqualified iff: [REFUTED].
**2. Monomial bridge, d≥2**
[PROVED d=1 conditional] For odd p with 2^n≡k and ord_p(2)|Cn: k^C≡2^{Cn}≡1, so p|k^C−1; with C≤R, p lies among prime divisors of ∏_{C≤R}(k^C−1).
[PROVED sharpening] If q_i,q_{i+1}|oddPart(n), ord_{q_{i+1}}(2)=q_i^2, and ord_q(2)|Cn ∀q|oddPart(n), then q_i^2|Cn.
If n is squarefree at q_i, v_{q_i}(n)=1 forces q_i|C. Thus gcd(C,n)=1 ⇒ q_{i+1}∤n.
[PROVED] Zsigmondy (q_i^2≥9) gives a primitive prime of that order, but does not force it into n or A(k).
[REFUTED unconditional closure] n=219=3·73, C=6: ord_3(2)=2, ord_73(2)=9 both divide 6n=1314.
Exception is exactly 3|C; a further chain prime of order 73^2 in squarefree n would force 73|C.
[OPEN in A(k)] Gap remains exactly when v_{q_i}(n)≥2, q_i|C, or A(k) does not force chain-closure/squarefreeness/gcd(C,n)=1.
[PROVED conditional closure] If A(k) supplies squarefree + gcd(C,n)=1 + chain-closure, a d≥2 chain is impossible above.
