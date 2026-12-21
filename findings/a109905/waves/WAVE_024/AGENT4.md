**Wave 24 Agent 4 — Programme B: Universal prime-forcing families beyond `N ≥ 29` (OEIS A109905)**

**Verified starting point.** In Lean 4, `no_zero_with_card_S_lt_twelve` gives: for `N>0` with `a(N)=0` and `N∉{1,6,30,54}`, one has `24 ≤ survFactor N` and `12 ≤ |S(N)|`. Wave 23 extracted `N≥29` from `24≤survFactor N` alone, and `N≥58` for even `N`. Write `P_N(k)=k(N-k)+1` for `1≤k≤⌊N/2⌋`; `a(N)=0` means no `P_N(k)` is prime.

**1. The identity family `k=1` kills every prime.** For prime `N≥2`, `1≤⌊N/2⌋`—equality at `N=2`, and clear for `N≥3`—and `P_N(1)=1·(N−1)+1=N`, prime. Hence `a(N)≥N>0` for every prime `N`. This uniform lemma, not enumeration, removes `29,31,37,41,…` and all larger primes.

**2. Fixed `k≥2`: useful witnesses, not universal laws.** In general `P_N(k)=kN−(k²−1)`. Thus `k=2:2N−3 (N≥4)`, `k=3:3N−8 (N≥6)`, and `k=4:4N−15 (N≥8)`. For example `P₄₉(2)=95` is composite but `P₄₉(3)=139` and `P₄₉(4)=181` are prime; `P₅₅(2)=107` is prime. Yet modulo `3`, if `3|N` and `3∤k`, then `3|P_N(k)`; so `k=2,4` fail for every multiple of `3`. More generally, for any fixed finite set of `k≥2`, choose distinct primes `ℓ_k∤k` and impose `kN≡k²−1 (mod ℓ_k)` by CRT. Then `ℓ_k|P_N(k)`, and for large `N` this value is composite. The even subfamilies show the same pattern: `N=2p` with `p` an odd prime has `survFactor=p−2`, so `sf≥24⇒p≥29⇒N≥58`; `N=2^a` has `survFactor=2^{a−1}`, so `a≥6` and `N≥64` (at `a=5`, `sf=16`).

**3. Structural bound and its ceiling.** For odd `N=∏p^{e_p}`, `survFactor N=∏p^{e_p−1}(p−2)=N∏(1−2/p)`. Let `Ω` count prime factors with multiplicity. If `Ω≥3` and `3|N`, then `survFactor≤N/3`, so `survFactor≥24` forces `N≥72`; if `3∤N`, then `N≥5³=125`. If `Ω=2`, write `N=pq`, `p≤q`: if `p=q`, then `p(p−2)≥24` forces `p≥7`, hence `N≥49`; if `p<q`, then `(p−2)(q−2)≥24` gives `N≥87` for `p=3`, `N≥55` for `p=5` (since `q=7` gives only `15`), and `N≥77` for `p≥7`. Therefore the smallest odd composite with `survFactor≥24` is `49=7²`, with `sf=35`; the next is `55`, with `sf=27`. Checks agree: `sf(33)=9`, `sf(35)=15`, `sf(39)=11`, `sf(45)=9`, `sf(51)=15`.

Combining only these uniform facts—`sf≥24`, the `k=1` prime lemma, `N≥58` for even `N`, and the odd-composite `Ω` theorem—an additional zero outside `{1,6,30,54}` has `N≥49` overall and is never prime. That is the honest ceiling of pure `sf` theory: `49` itself passes, and `N=3q` with prime `q≥29` has `sf=q−2≥24`, giving arbitrarily large passers. Further progress is finite elimination of individual passers: `49` via `P₄₉(3)=139`, `55` via `P₅₅(2)=107`, `65` via `P₆₅(2)=127`, and so on. At `81` (`sf=27`), even `k=2,3,4` give `159,235,309`, all composite, whereas `P₈₁(12)=829` is prime.

A genuinely uniform advance would produce, for a broad infinite class of composite `N`, some `k≤N/2`—necessarily unbounded as `N` grows—with `P_N(k)` prime. No fixed-`k` family can do this, by the CRT obstruction above. Checking all `N≤X` for a specified finite `X` is legitimate bounded elimination, but it is not a new unbounded structural theorem.

**Summary:**
- `k=1` is the only identity family: it kills every prime `N`, since `P_N(1)=N`.
- Uniform `sf≥24` plus parity/`Ω` analysis improves `29` to `49` (odd composite) and `58` (even); `49` is the first odd composite passer.
- Beyond `49`, progress is finite passer-by-passer witness elimination, not another universal fixed-`k` theorem.