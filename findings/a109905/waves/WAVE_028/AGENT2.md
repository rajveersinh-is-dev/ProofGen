Programme B Report — Project A109905, Wave 28, Agent 2
**New Structural Restriction on Q_out(N): Combining coprime_P_add_two_of_coprime_n and gcd_P_shift_dvd With P_6**

Fix sufficiently large N with a(N)=0, survivor set S(N), and outside prime set Q_out(N). We combine the Lean-verified shift lemma coprime_P_add_two_of_coprime_n, giving gcd(P_N(k),P_N(k+2))=1 for all k∈S(N) when N is odd, with gcd_P_shift_dvd, giving the distance-one divisor N^2+3 for odd N and, on multiples of six when N=6t, the distance-six divisor 9t^2-8. The resulting restrictions are genuine, but their effect on the usual union bound is negligible: for q≥z=N^{1/22}, congruence spacing already excludes the relevant small collisions except for O(1) exceptional primes.

## 1. The sextic step: distance six on 6t

Assume 6|N, N=6t, and q∈Q_out(N). If q divides both P_{6t}(6j) and P_{6t}(6(j+1)) for some j with both points in S(6t), then q divides their gcd, hence q|9t^2-8 by gcd_P_shift_dvd. Contrapositively, every q∈Q_out(6t) with q∤9t^2-8 hits at most one point from each consecutive pair {6j,6(j+1)} in S(6t); equivalently, its hit set contains no two S-elements at distance six lying on the six-grid. This is unconditional for q∤9t^2-8. The exceptional primes are tightly limited by size: distinct primes q≥z dividing 9t^2-8 have product at most 9t^2-8<N^2/4, whereas z^{44}=N^2. Hence there are fewer than forty-four such primes; in particular ω(9t^2-8)=O(log N), and the large exceptional set has cardinality at most 44. Here Q_out^* imposes q≥z.

## 2. Odd N: distance two unconditionally, distance one generically

Let N be odd with a(N)=0. coprime_P_add_two_of_coprime_n asserts gcd(P_N(k),P_N(k+2))=1 for every k∈S(N), with no exceptional prime and no size hypothesis. Thus S(N) cannot contain both k and k+2 if those two values share any prime factor whatsoever. For a fixed q∈Q_out(N), the hit set H_{N,q}={k∈S(N):q|P_N(k)} is therefore distance-two-free inside S(N): it contains no pair at exact integer distance two. Distance one is almost as strong. gcd_P_shift_dvd gives gcd(P_N(k),P_N(k+1))|N^2+3. Hence if q∤N^2+3, H_{N,q} is also distance-one-free. Only primes dividing N^2+3 can hit consecutive S-elements, and, as above, only O(1) of them can satisfy q≥z for large N, by the same product estimate.

## 3. Honest check against the union bound

The question is whether these exclusions reduce Σ_{q∈Q_out^*} (N/q+2) below |H_6|≥cN/(log N)^2. They do not, for a simple congruence reason. For q≥z, P_N(k)≡0 mod q has at most two roots r1,r2 modulo q, accounting for the per-prime estimate N/q+2. Two hits from the same root differ by a multiple of q, hence by at least q≥N^{1/22}≫6 for large N; they cannot be at distance one, two, or six. Two hits from distinct roots at small integer distance d would require r1-r2≡±d (mod q) for d∈{1,2,6}. For d=6 on the six-grid, the shift calculation says precisely that this collision forces q|9t^2-8. For d=2 it is impossible for every q, and for d=1 it forces q|N^2+3. Thus the new lemmas merely name the already exceptional residue coincidences; they do not remove a positive proportion of the roughly 2N/q hits of a generic q.

For the at most forty-four large exceptional primes, even retaining the crude bound N/q+2≤N/z+2 gives total O(N^{21/22})=o(N/(logN)^2), so they are asymptotically negligible either way. The main term comes from generic primes, where distance freeness is already implied by root spacing. Programme B therefore gains a clean structural description of Q_out(N), but no quantitative improvement of the union bound.

**Summary:** For 6t, q∤9t^2-8 hits no consecutive points 6j,6(j+1); at most 44 large primes divide 9t^2-8.
For odd N, distance two is impossible for every q, and distance one forces q|N^2+3.
For q≥z, root spacing already gives this; hence no quantitative union-bound gain.