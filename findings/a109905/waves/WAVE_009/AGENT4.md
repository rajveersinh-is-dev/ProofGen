# A109905 · Wave 9 · Agent 4
## Programme B Angles: Product Smoothness, Baker/Thue–Mahler, and the Exact A/B Gap

**Setting.** A zero N of A109905 means every P_N(k)=k(N-k)+1 (1≤k≤⌊N/2⌋) is composite. Since P_N(k)≤N²/4+1, any composite P_N(k) has a prime factor ≤ N/2+1 (Lean-verified); the bound constrains only the *smallest* factor.

**1. Smoothness of ∏ P_N(k).** A109905 never requires smoothness, and cannot be pushed there. With Q = {primes ≤ N/2+1}, Q-smooth means *every* factor of P_N(k) lies in Q; since P_N(k) ≈ (N/2)², this is exactly "√x-smooth", whose density is Dickman's ρ(2) = 1 − ln 2 ≈ 0.3069. This is decisive and negative: ρ(2) > 0 predicts ~30.7% of individual P_N(k) are fully Q-smooth, so smoothness can never force a contradiction. Heuristically ~69.3% of values have some factor ≤ N/2+1 (the A109905-relevant event), ~38.6% have a small factor yet are not smooth, ~30.7% have no small factor at all. P_30(12) = 217 = 7·31 already refutes blanket smoothness: 7 ≤ 16 but 31 > 16 = N/2+1. The *product* being Q-smooth needs all ⌊N/2⌋ factors smooth, ≈ 0.3069^{N/2} — astronomically unlikely and irrelevant to zeros. Any Programme B argument assuming Q-smoothness proves a false statement.

**2. Pell/norm and Baker.** From 4P_N(k)+(N−2k)² = N²+4, set m = N−2k. The S-unit/Thue–Mahler machinery applies *only* to the stronger, false Q-smooth condition: for fixed N and u = P_N(k) an S-unit, (√(N²+4)−m)(√(N²+4)+m) = 4u is an S-unit equation in Q(√(N²+4)) with finitely many Baker-effective solutions. It does *not* apply to A109905. There the requirement is "P_N(k) has at least one factor in Q", i.e. P_N(k) = q^e·v with v unrestricted; no S-unit equation bounds v. Concretely q | k(N−k)+1 iff k²−Nk−1 ≡ 0 (mod q), giving at most two classes k ≡ (N±t)/2 mod q with t² ≡ N²+4. A109905 is a covering-congruence problem, not a Thue–Mahler problem.

**3. The Programme A/B gap.** If finitely many primes Q cover all residues by these ≤2 classes, then for a compatible residue class of N every k gets a small factor, yielding infinitely many zeros (Outcome B). The converse fails: without a covering, zeros are not forced finite, since bad factors can be ad hoc per N. Heuristically ~0.3069·N/2 bad k per N, so generic N are not zeros.

Sharpest open sub-problems:
- **SP1 (Outcome B, constructive).** Find or refute a finite covering of ℤ by classes (N±t)/2 mod q, CRT-compatible with a residue class of N. Discovery Class 2, Difficulty 3. Decidable by search; a positive answer is terminal for Outcome B.
- **SP2 (toward Outcome A).** Prove infinitely many N admit some k with no prime factor ≤ N/2+1. Discovery Class 1–2, Difficulty 5; needs prime values of a quadratic form.
- **SP3 (boundary lemma).** Formally separate "S-unit (finite, Baker-effective)" from "has-a-Q-factor (union of progressions)", recording P_30(12) as witness. Discovery Class 4, Difficulty 2.

**Summary.**
1. Smoothness is a dead end: ρ(2)=0.3069>0, and P_30(12)=7·31 breaks Q-smoothness while satisfying A109905.
2. Thue–Mahler/Baker applies only to the false Q-smooth condition, never to A109905's "has a factor in Q".
3. The only terminal routes are SP1 (covering ⇒ Outcome B) versus SP2 (prime existence ⇒ Outcome A); the gap is exactly a covering-congruence versus quadratic-prime dichotomy.