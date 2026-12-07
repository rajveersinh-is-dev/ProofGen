[PROVED] Exact/sharpest criterion (c≠0): mt∈A(c^m) ⇔ (c odd ⇒ m odd) and, for every odd prime p|m, p∤c and ord_p(2^t c^{-1}) | m. For c=0: mt∈A(c^m) ⇔ m is a power of 2.
[PROVED] p=2, c odd (c≠0): t | 2^t−c forces t odd; if m is even then n=mt is even but 2^n−c^m is odd, impossible. If m is odd then v_2(n)=0. Hence “2|m ⇒ 2|c” is necessary and exact here.
[PROVED] p=2, c even (c≠0): let e=v_2(c)≥1, a=v_2(t), b=v_2(m), n=mt. If em<n then t>e and t | 2^t−c gives a≤e, so a+b≤e+m−1≤em=v_2(2^n−c^m); if em≥n then v_2(2^n−c^m)≥n≥a+b=v_2(n). No 2-adic restriction remains.
[PROVED] c=0: t∈A(0) ⇒ t | 2^t ⇒ t=2^a; then mt | 2^{mt} iff m is a power of 2. So “2|m ⇒ 2|c” is necessary but not sufficient: t=1,m=6 gives 6∉A(0).
[PROVED] p odd, p|c (c≠0): p∤2^t−c, hence p∤t; also v_p(2^n−c^m)=0. Thus p|m is impossible: the first disjunct is false and the second correctly excludes p|c.
[PROVED] p odd, p∤c, p|2^t−c: this covers v_p(t)≥1 and v_p(t)=0 with p|2^t−c. LTE gives v_p(2^n−c^m)=v_p(2^t−c)+v_p(m)≥v_p(m)=v_p(n) (as p∤t). Automatic.
[PROVED] p odd, p∤c, p∤t, p∤2^t−c: set z=2^t c^{-1}, r=ord_p(z)>1. Then p|2^n−c^m ⇔ r|m. If r|m, LTE gives v_p(z^m−1)=v_p(z^r−1)+v_p(m/r)≥v_p(m); if r∤m, p∤2^n−c^m while p|m. Exact.
[PROVED] The displayed condition a|mt ∧ b|m (a=ord_p(2), b=ord_p(c)) is sufficient: a|mt ⇒ 2^{mt}≡1 and b|m ⇒ c^m≡1, hence 2^{mt}≡c^m and r|m.
[REFUTED] It is not necessary, so not “sharpest”: take p=13, c=4, t=5, m=52. Then t∈A(4) since 5|28; 13|m; 13∤4 and 13∤(2^5−4). But a=12∤260=mt and b=6∤52, whereas r=ord_13(2^5·4^{-1})=ord_13(8)=4 | 52.
[PROVED] In that same example mt=260∈A(4^52): 4^52=2^104, 2^260−2^104=2^104(2^156−1), and 260=4·5·13 divides it because v_2=104≥2, 4|156 (so 5|2^156−1), and 12|156 (so 13|2^156−1).
[PROVED] No [OPEN] cases remain; all edge cases c=0, p|c, p|t, and p∤(2^t−c) are covered.
