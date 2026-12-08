# Phase 37 (S2) — Sharpness Theory Audit for Erdős Problem 479

**Status.** Research theory note only. No Lean files were edited. Nothing
here proves Erdős 479, `ReciprocalFourPrimeSupply k`, HT-AD, or infinitude
of `A(k)` for any `k`. Claims are tagged **[PROVED]** (elementary proof
given here), **[HEURISTIC]** (random-model estimate), or **[COMPUTED]**
(script output, protocol in §5). Erdős 479 remains **OPEN**.

**Scope.** Even `k` throughout (the base-4 composite route). Notation is
Phase 36's (S2 theory note, `research/phase36/PHASE36_COMP_THEORY.md`):
`P_k = {p prime >2, p∤k, ord_p(k)=ord_p(4)}`, `d_p=ord_p(4)`,
`a_p` the unique residue with `4^{a_p}≡k (mod p)`, `N_p=4^p-k`,
`φ_p=φ(d_p)`, `S(X)=Σ_{p∈P_k,p≤X}1/φ_p`,
`ν^{sharp,comp}_p = #{M>1: M|N_p, M≡a_p (mod d_p), CompositeSharp p M,
ω(M)≥2}` (with the standing `M` odd, `gcd(M,p)=1` of the Phase 10
criterion; `ω` counts distinct prime factors). Prime hits `ν_p` are the
`|M|=1` case. `f_r = ord_r(k)` for prime `r∤k`, `e_r = ord_r(4)`.

## 0. Verdict

> **Sharp-composite census: still rare/blocked at any feasible larger X.**
>
> (i) **[PROVED, §1]** For odd `M | 4^p-k` (`p` prime),
> `CompositeSharp p M ⟺ ∀ r^e‖M: ord_{r^e}(k) ∣ M-1`
> (per-prime-power ord-Korselt; squarefree case is `ord_r(k)∣M-1`).
> For a squared prime `r^e‖M`, `e≥2`, this is equivalent to
> `ord_r(k)∣M-1` **and no lifting** (`ord_{r^e}(k)=ord_r(k)`); the naive
> prime-level ord-Korselt condition does **not** imply sharpness
> (explicit counterexample `k=34,p=5,M=9`, §1.4).
> (ii) **[HEURISTIC + COMPUTED, §2]** The dual truncated constant is
> `C_k^{(600)} = 0` for every `k∈{36,18,10,6}`: over the complete
> admissible-prime pool with `f_r≤600`, every sharp subset found
> (24/5/1/3 subsets of sizes 2–4) is CRT-incompatible, so none of them
> ever divides any `4^p-k`. Random-compat extrapolations of the
> realized sharp subsets give only
> `C_36∼10^{-2}`, `C_18,C_6≲10^{-3}`, `C_10≪10^{-3}` (order-of-magnitude,
> §2.5–2.6), and the expected in-class count is
> `Σ_{p≤X}ν^{sharp,comp}_p ∼ C_k·S(X) ∼ C_k·loglog X`:
> `≲0.03` expected hits by `X=10^6` even for `k=36`. Asymptotically
> this is positive **iff** a compatible sharp composite exists at some
> level `>600` (or in the case-(ii)/non-squarefree sectors, both
> heuristically negligible, §2.7) — a Poisson event of heuristically
> small probability (§2.6), and even then the first hit sits at
> `loglog X ∼ 1/C_k`, i.e. doubly-exponential `X`.
> (iii) **[PROVED inputs list, §3]** Paley–Zygmund on `ξ_p=ν^{sharp,comp}_p`
> needs, beyond `C_k>0` and `S(X)→∞` (both open, and `C_k^{(600)}=0`
> computed), first- and second-moment asymptotics that are exactly
> averaged equidistribution of sharp-divisor classes mod `d_p` plus
> pair/AP uniformity — HT-AD-strength, with a main term `C_kS(X)`
> far smaller than the prime main term `∼log X`. Dropping the class
> condition does not help: sharpness is intrinsic to `(k,M)`, but
> supply still needs `p∈P_k` in arithmetic progressions (and a
> compatible sharp `M` to exist at all), and without the class
> condition no element of `A(k)` is produced.

## 1. The exact sharp algebra **[PROVED]**

`CompositeSharp` (`ProofGen/Erdos479/Phase10ReciprocalNetworks.lean:297-299`):
`∀ r e, r.Prime → 1≤e → r^e∣M → orderOf (4 : ZMod (r^e)) ∣ p*(M-1)`.
The Phase 10 criterion (ibid. :305-309) says, for even `k`, prime
`p>2`, `M>1` odd, `gcd(p,M)=1`, `p∣4^M-k`, `M∣4^p-k`:
`2pM∈A(k) ⟺ CompositeSharp p M`. For `p∈P_k` the condition
`p∣4^M-k` is `M≡a_p (mod d_p)`.

### 1.1 Two elementary lemmas

**Lemma A.** For prime `p`, `E≥1`, `T≥0`:
`E∣pT ⟺ (E/gcd(E,p))∣T`.
*Proof.* Let `g=gcd(E,p)∈{1,p}`, `E=gE'`, `p=gp'`. Then
`gcd(E',p')=1` and `E∣pT ⟺ E'∣p'T ⟺ E'∣T` (Euclid). ∎

**Lemma B.** In any group, `ord(g^p)=ord(g)/gcd(ord(g),p)`.
*Proof.* `(g^p)^t=1 ⟺ E∣pT` with `E=ord(g)`, `T=t`; by Lemma A the
minimal such `t>0` is `E/gcd(E,p)`. ∎

### 1.2 Prime-power equivalence (both directions)

**Theorem.** Let `p` be prime, `k∈ℤ`, `M>1` **odd**, `M∣4^p-k` in `ℤ`.
Then the following are equivalent:

(i) `CompositeSharp p M`;
(ii) for every prime `r` with `e=v_r(M)≥1`: `ord_{r^e}(k) ∣ M-1`
    (orders in `(ℤ/r^e)^×`, `k` read mod `r^e`);
(iii) for every prime `r` and every `1≤f≤v_r(M)`: `ord_{r^f}(k)∣M-1`.

*Proof.* First note every odd `r∣M` is coprime to `4k`:
`gcd(r,4)=1` since `r` is odd, and if `r∣k` then `r∣4^p-k`
forces `r∣4^p`, so `r=2`, contradiction. Hence all orders above are
genuine unit-group orders, and `4^p≡k (mod r^f)` for all `f≤e`
(since `r^f∣M∣4^p-k`).

Monotonicity: for `f≤e`, reduction `(ℤ/r^e)^×→(ℤ/r^f)^×` sends `k`
to `k`, so `ord_{r^f}(k) ∣ ord_{r^e}(k)`, and similarly for `4`.
Hence (ii)⟺(iii) (take `f=e` one way; divisibility the other).

(i)⇒(ii): fix `r`, `e=v_r(M)`. Since `r^e∣M`, (i) gives
`E := ord_{r^e}(4) ∣ p(M-1)`. Mod `r^e`, `k≡4^p`, so by Lemma B
`ord_{r^e}(k) = ord_{r^e}(4^p) = E/gcd(E,p)`. By Lemma A with
`T=M-1`, `ord_{r^e}(k)∣M-1`.

(ii)⇒(i): fix `r` and `1≤f≤e=v_r(M)`. By (ii) and monotonicity,
`ord_{r^f}(k)∣ord_{r^e}(k)∣M-1`. Lemma B at modulus `r^f` gives
`ord_{r^f}(k) = E_f/gcd(E_f,p)` with `E_f=ord_{r^f}(4)`; Lemma A
reversed gives `E_f∣p(M-1)`, which is the `(r,f)`-clause of (i). ∎

Remarks. (a) The hypothesis `gcd(p,M)=1` of the Phase 10 criterion is
**not** used: the equivalence is pure order algebra and needs only
`p` prime and `M∣4^p-k`. (In the application `p∣M` would force
`p∣4^p-k≡4-k`, finitely many `p` per `k`; see §1.4 for the `p=r`
case `k=18`, `p=r=7`.) (b) `M` odd is essential: for `r=2`,
`4 mod 2^e` is not a unit, `orderOf` in the multiplicative monoid of
`ℤ/2^e` is `0`, and `0∣p(M-1)` is false for `M>1`; so even `M>1` is
never `CompositeSharp` in Lean's sense, and the theorem is stated
for odd prime divisors only, as in the application. (c) `M=1` is
vacuously sharp on both sides; the supply question is `M>1`.

### 1.3 Squarefree corollary and the pair cross-form

If `M` is squarefree, `e=1` throughout: (Phase 36 §1.3)
`CompositeSharp p M ⟺ ∀r∣M: ord_r(k)∣M-1` ("ord-Korselt").
Korselt `r-1∣M-1` implies it since `ord_r(k)∣r-1`, strictly
(e.g. `k=2,p=23,M=31·151`: `ord` values `5,15∣4680`, but
`150∤4680`).

For a product `M_S=∏_{j∈S}q_j` of distinct odd primes, `q_i≡1
(mod f_i)` (since `f_i∣q_i-1`), so `M_S≡∏_{j≠i}q_j (mod f_i)` and

```
sharp(M_S) ⟺ ∀i: f_i ∣ (∏_{j≠i} q_j) - 1        (cross form)
```

For a pair `M=q_1q_2`: `f_1∣q_2-1 ∧ f_2∣q_1-1`. In particular
`f_i≤q_j-1` for `i≠j` (size guard), and Korselt pairs are impossible
(`q_1-1∣q_2-1∧q_2-1∣q_1-1⇒q_1=q_2`), so `ω=2` sharp composites exist
only in the ord-Korselt (non-Carmichael) sense.

### 1.4 Prime powers: lifting is the whole obstruction

Fix odd prime `r∤k`, `e≥1`, `f=ord_r(k)`, `f_e=ord_{r^e}(k)`.
Reduction `(ℤ/r^e)^×→(ℤ/r)^×` has kernel `1+rℤ/r^eℤ` of order
`r^{e-1}`. Writing `g=k mod r^e`, `ord(g)=ord(πg)·ord(g^{ord πg})`
(minimality argument as in Lemma B), and `g^f` lies in the kernel,
so

```
f_e = f · r^{t_e},   0 ≤ t_e ≤ e-1,
```

with `f_{j+1}/f_j∈{1,r}` stepwise. `t_e=0 ⟺ k^f≡1 (mod r^e)`
("no lift to `r^e`").

**Corollary [PROVED].** If `r^e‖M` then `r∤M-1`, hence

```
ord_{r^e}(k) ∣ M-1   ⟺   ord_r(k) ∣ M-1  ∧  t_e = 0.
```

Indeed `⇒`: `f∣f_e∣M-1` and `r^{t_e}∣M-1` with `gcd(r,M-1)=1`
force `t_e=0`. `⇐`: `t_e=0` gives `f_e=f`. In particular, sharpness
at a squared prime (`e≥2`) **forces** `r∤ord_r(k)` and
`k^{ord_r(k)}≡1 (mod r^e)`. The naive prime-level condition
`ord_r(k)∣M-1 ∀r∣M` does **not** imply `CompositeSharp` for
non-squarefree `M`.

Counterexamples and positives **[COMPUTED]** (direct integer checks,
script §5, `synthetic_validations`):

- `k=34, p=5, M=9`: `9∣4^5-34=990`; `ord_3(34)=1∣8` (naive holds)
  but `ord_9(4)=3∤5·8=40` (sharp fails). Here `t_2=1`:
  `ord_9(34)=3` since `34≡7 (mod 9)` has order `3`.
- `k=16, p=5, M=9`: identical (`16≡7 mod 9`, `≡1 mod 3`).
- `k=10, p=3, M=9`: `9∣64-10=54`; `ord_3(10)=ord_9(10)=1` (`t_2=0`),
  `ord_9(4)=3∣3·8`: sharp holds. This is a prime-power (`ω(M)=1`)
  sharp example; note `t_2(4)=1` is absorbed because `p=3=ord_9(4)`.
  Via the Theorem, sharpness at `r^e` is governed by `t_e(k)`, not
  `t_e(4)`: the `p`-factor in `CompositeSharp` is exactly Lemma A's
  `gcd(E,p)` correction.

Rarity of no-lift squares: given `r` adm-type (`ord_r(4)=ord_r(k)`),
heuristic `P(k^f≡1 mod r^2)=1/r` (uniform in `1+rℤ/r^2ℤ`), and
both-`4`-and-`k` no-lift `∼1/r^2`. **[COMPUTED]** over adm-type
primes `r≤2·10^5` (`7190/3532/3903/4055` primes for
`k=36/18/10/6`): `k`-no-lift counts `0/1/1/0` (the `1`s are
`k=18,r=7,f=3` with `ord_49(4)=21`, and `k=10,r=3,f=1` with
`ord_9(4)=3` — both have `t_2(4)=1`, so **both-no-lift count is `0`
for all four target `k`**; control `k=2`: `1`). Expected
`Σ_{adm r}1/r∼O(1)` at this range, consistent.

Natural `r^2∣4^p-k` search (`p≤200` prime, `r≤5·10^4`) **[COMPUTED]**:
`k=36`: `(p,r,t)=(17,71,1),(47,13,1),(89,11,1),(163,23,1),(199,11,1)`
— all `t=1`, `M=r^2` not sharp (naive `ord_r(k)∣r^2-1` always holds
since `ord_r(k)∣r-1`, so these are clean failures of
naive⇒sharp). `k=10`: `(3,3,0)` sharp, `(5,13,1),(83,13,1)` not.
`k=18`: `(7,7,0)` sharp-direct but `p=r=7` (excluded by
`gcd(p,M)=1` in the application). `k=6`: none in bounds.

## 2. Heuristic density and the constant `C_k`

### 2.1 Typical `ord_q(k)` for `q∣4^p-k`

Let `q∣N_p` odd, `e=ord_q(4)`, `f=ord_q(k)`, `4^α≡k (mod q)`.
Since `k≡4^p (mod q)`, `f=e/gcd(e,p)` (Lemma B). Dichotomy
(Phase 11 F7):

- **case (i)** `p∤e`: `f=e`, i.e. `q` is adm-type (`q∈P_k` as a
  prime), `gcd(α,e)=1`, and `q∣N_p ⟺ p≡α (mod e)=p≡α (mod f)`.
- **case (ii)** `p∣e`: `f=e/p`, `p∣q-1`, `α≡p (mod e)`,
  `gcd(α,e)=p`. For fixed `q`, at most one prime `p` (namely
  `p=gcd(α,e)` if prime) can occur in case (ii).

For a random prime `q` (random-element model for `k mod q`),
`P(f=d)=φ(d)/(q-1)` for `d∣q-1`, so the elementary bound
`P(f≤y)≤Σ_{d≤y}φ(d)/(q-1)∼3y^2/(π^2q)` gives `f>q^α` w.h.p. for
`α<1/2`; heuristically `log f/log q→1` (typical `f` is `(q-1)` up
to a slowly varying cofactor) — precise order distribution of a
fixed integer mod primes is Artin-type territory and is used here
only as a heuristic. Conditioning on `q∣N_p` with `p≤500`,
`q≤2·10^5` biases `f` strongly down. **[COMPUTED]** small-`q`
census (§5): divisor instances over adm. `p≤500`
(`37/18/19/19` values of `p` for `k=36/18/10/6`; `100/27/53/26`
instances; **case-(ii) instances `0` in all four**), with
`f`-histograms (instances with `f≤10 / 11–30 / 31–100 / 101–1000 /
>1000`): `k=36`: `39/7/11/21/22`, median `f≈10^{1.59}≈39`,
mean `log10 f=1.95`; `k=18`: `5/1/7/7/7`, median `≈117`;
`k=10`: `32/0/5/4/12`, median `≈6` (dominated by the always-present
`q=3`, `f=1`, since `3∣4^p-10` for all `p`); `k=6`: `0/6/6/3/11`,
median `≈251`. Large prime divisors `q∼4^p` (outside the
`q≤2·10^5` truncation) typically have `f` enormous; they contribute
to sharp pairs only via the rare small-`f` cyclotomic pool (§2.4).

### 2.2 Pair probability: correct form of `Σ 1/(f_1f_2)`

Fix `f_1,f_2`, `L=lcm(f_1,f_2)`. Model a prime `q` with
`ord_q(k)=f` as a uniform unit residue mod `L` conditioned on
`q≡1 (mod f)` (Dirichlet equidistribution in the progression
`1 mod f`; heuristic). The units mod `L` that are `≡1 (mod f_1)`
number `φ(L)/φ(f_1)` (kernel of `(ℤ/L)^×→(ℤ/f_1)^×`); exactly one
of them is `≡1 (mod L)`. Hence
`P(f_2∣q_1-1 ∣ f_1)=φ(f_1)/φ(L)`, symmetrically for `q_2`, and
(under independence of the two primes' residues)

```
P(pair sharp | f_1,f_2) ≈ φ(f_1)φ(f_2)/φ(L)^2,   L=lcm(f_1,f_2),
```

**times the deterministic size guard**: the actual pair contributes
`0` unless `f_1≤q_2-1` and `f_2≤q_1-1`. For coprime `f_1,f_2` this is
`1/(φ(f_1)φ(f_2)) = (1/f_1f_2)·∏(f_i/φ(f_i))`: the brief's
`1/(ord_{q_1}·ord_{q_2})` is the right leading shape but misses the
`∏f_i/φ(f_i)` factor `≥1` and, critically, the size guard.
For a subset `S`, `|S|=s`, the same independence model gives
`P(sharp|f_i)≈∏φ(f_i)/φ(L)^2` (one cross-condition per `i`).

### 2.3 Per-`p` model vs exact: why the naive sum overstates

**[COMPUTED]** over adm. `p≤500`, `q≤2·10^5` (§5): exact sharp
pairs/triples among small divisors `=0` for all four `k`, while

| k | mean/p `Σ1/(f_1f_2)` (naive) | mean/p model, no size guard | mean/p model, size guard | exact |
|---|---|---|---|---|
| 36 | 0.0124 | 0.121 | 0.0959 | 0 |
| 18 | 0.00061 | 0.0030 | 0.00012 | 0 |
| 10 | 0.122 | 0.364 | `2.5×10^{-8}` | 0 |
| 6 | 0.00046 | 0.0024 | 0.00073 | 0 |

Two failure modes, both visible in the top contributors: (a) `k=10`:
pairs `(3,q)` have naive weight `1/f_q` and occur for every `p`, but
size guard requires `f_q≤2`; the size-guarded model collapses to
`∼0`. (b) `k=36`: the pair `(13,19)` (`f=6,9`) co-occurs `8` times
with model probability `φ(6)φ(9)/φ(18)^2=1/3`, contributing `0.072`
of the `0.0959` mean — but `13,19` are *fixed* primes:
`9∤13-1=12`, so the pair fails sharpness at every occurrence.
Resampling residues per occurrence is wrong for recurring small
primes, which dominate. The fixed-prime (dual) accounting of §2.4
is the correct level.

### 2.4 Dual fixed-`M` accounting

Sharpness (Theorem §1.2) is intrinsic to `(k,M)`. For fixed
squarefree `M` composed of adm-type primes, `M∣N_p ⟺ p≡α_M
(mod e_M)`, `e_M=L=lcm(f_r)`, where CRT-compat of the `α_r` is
necessary and sufficient, and `gcd(α_M,L)=1` (each `α_r` is a unit
mod `f_r`). Heuristically, for `p` uniform in `P_k`,
`P(M∣N_p)≈1/φ(L)` (`P_k`-in-AP equidistribution; Artin-strength,
**[HEURISTIC]**/open). Hence the no-class per-`p` mean (adm
squarefree sector) is

```
C_k = Σ_{M compat, sharp} 1/φ(lcm f_r)  (+ case-(ii) o(1) + non-sqf, §2.7),
E[ν^{sharp,comp}_p] ≈ C_k/φ_p,   Σ_{p≤X} E[ν^{sharp,comp}_p] ≈ C_k·S(X).
```

Under uniform-`α` model, `P(compat|f_i)=φ(L)/∏φ(f_i)` (compatible
tuples are exactly the `φ(L)` reductions of units mod `L`).
Three distinct expectations must not be conflated (per subset
specimen with orders `f_i`, level `L`):

- prior expected **count** of compat∧sharp:
  `P(compat)·P(sharp)=1/φ(L)^2`;
- prior expected **C-weight**: `1/φ(L)^3`;
- conditional on the *realized* sharp subsets, expected C-weight
  over random `α` only: `W* = Σ_{sharp} 1/∏φ(f_i)`.

### 2.5 Computed pool to `f≤600`: `C_k^{(600)}=0` **[COMPUTED]**

Pool = adm-type primes with `f≤600`, complete via
`gcd(Φ_d(4),Φ_d(k))` for `d≤600` merged with sieve `r≤2·10^5`
(target-`k` gcd factoring complete within protocol, §5).
Sizes 2,3 enumerated over the full pool `f≤600`; size 4 over the
`f≤120` subpool. `w_any=Σ_{sharp}1/φ(L)` (pre-compat),
`ΣP_comp=Σ_{sharp}φ(L)/∏φ(f_i)` (expected compat count if `α`
re-randomized), `W*` as above.

| k | pool `f≤600` (≤240) | sharp subsets sizes 2/3/4* | `w_any` | `W*` | `ΣP_comp` | `C_k^{(600)}` |
|---|---|---|---|---|---|---|
| 36 | 102 (46) | 15 / 8 / 1 | 0.190 | 0.00638 | 0.545 | **0** |
| 18 | 54 (28) | 4 / 1 / 0 | 0.036 | 0.00042 | 0.039 | **0** |
| 10 | 62 (27) | 1 / 0 / 0 | 0.0042 | 0.000017 | 0.0042 | **0** |
| 6 | 53 (22) | 2 / 1 / 0 | 0.018 | 0.00021 | 0.044 | **0** |

*size-4 subpool entries `26/14/13/15`. Examples (all incompatible):
`k=36`: `103·307` (`f=51,51`, `α=10,43 mod 51`) and
`13·61·67` (`f=6,30,33`, `α=5,7,7`) — Phase 36's examples, reproduced;
`193·769` (`f=48,192`); `167·499` (`f=83,83`). `k=18`: `191·761`
(`f=95,190`). `k=10`: `1831·2441` (`f=305,305`, `α=97,49`).
`k=6`: `167·499` (`f=83,83`), `883·3529` (`f=441,441`).
Note the realized sharp subsets skew to equal/multiple `f` values
(where compat probability `φ(L)/∏φ(f_i)` is smallest, e.g.
`1/φ(d)` for equal `f=d`).

Specimen *prior* (pre-data, from `A_d` counts, sizes 2+3, **no size
guard**): `E[count]=Σ1/φ(L)^2`, `E[C]=Σ1/φ(L)^3` give
`k=36`: `0.162 / 0.0143`; `k=18`: `0.0117 / 0.00031`;
`k=10`: `0.279 / 0.126` (invalid without size guard — dominated by
`f=1` pairs like `(r=3,f=1)` whose partners fail the guard
deterministically); `k=6`: `0.0136 / 0.00037`. Size-4 specimen terms
are `≤0.019` (count) / `≤2.3×10^{-4}` (`E[C]`, `k=36` largest).
The specimen prior is superseded for `f≤600` by the exact pool
computation: `C_k^{(600)}=0` deterministically (within the
probable-prime protocol of §5).

Control `k=2` (excluded case): pool `f≤600` has `484` primes,
`684` sharp pairs **all compatible**, truncated
`C_2≈7.66` (sizes 2–4 with the §5 restrictions; pool incomplete
due to unfactored gcd remainders, so this understates).
Structurally, for `k=2`: `ord_r(2)=ord_r(4)=f` forces
`2α_r≡1 (mod f)`, i.e. `α_r` depends only on `f_r`, so CRT-compat
is automatic. This is exactly what fails for `k` with odd part
`>1` (`36,18,10,6` have odd parts `9,9,5,3`).

### 2.6 Tail, Poisson, and expected hit counts **[HEURISTIC]**

`C_k>0` in the adm squarefree sector iff at least one compat sharp
subset exists at some level. Levels `≤600` contribute exactly `0`.
For the tail, size guard forces any sharp subset touching level
`>600` to have all cross-divisibilities `f_i∣(∏_{j≠i}q_j)-1` with
the large `f`'s in play, and specimen terms sum to
`Σ_{future}1/φ(L)^2` (expected compat count) / `Σ1/φ(L)^3`
(expected weight) with `L>600`. With empirical mean
`μ_d≈0.09–0.17` (`pool≤600/600`) decaying slowly and
`Σ_{d>600}1/φ(d)^2∼5×10^{-3}` (integral heuristic), the mixed
small/large specimen sums are `≲10^{-3}–10^{-2}` in count for
`k=36` (largest pool) and smaller for the others; realized-`W*`
increments `240→600` were `+0.0008` (`k=36`), `+0.00002–0.00006`
(others). Order-of-magnitude total heuristic constants
(random-compat extrapolation, **not** computed values):

```
C_36 ∼ 10^{-2},   C_18 ∼ 10^{-3},   C_6 ∼ 10^{-3},   C_10 ≪ 10^{-3},
```

with the crucial caveat that the *actual* `C_k` is `0` truncated
and is either `0` in total (probability heuristically high: no
compat subset at any level in the adm sector) or a sum of terms
`1/φ(L)`, `L>600`, each `≤1/φ(601)≈0.006` and typically far smaller.
Conditional on `C_k>0` and `S(X)→∞` (heuristic `S(X)∼loglog X`),
Poisson thinning with `λ_p≈C_k/φ_p≪1` gives
`Σ_{p≤X}ν^{sharp,comp}_p∼C_k·S(X)→∞` and hits at infinitely many
`p` — but at `loglog X∼1/C_k`. Numerically (taking
`C_36∼10^{-2}` at face value, `S(10^6)∼2–3`): expected hits by
`X=10^6` are `≲0.03` (`k=36`), `≲0.003` (others); by
`X=10^{100}` (`loglog≈5.4`) still `∼0.05` for `k=36`. First
expected hit: `X∼exp(exp(1/C_k))`. This is consistent with all
censuses: Phase 36 complete-factorisation probe `0/389`
sharp-compound candidates (`p≤500`); Phase 36 S1 truncated census
`X≤10^6`, `Q≤10^7`: `0` Carmichael subsets (sharp is weaker than
Carmichael but the compat/size filters above kill it in the same
range; S1 tested Carmichael, not sharp, so this is a comparison,
not a sharp census to `10^6`).

### 2.7 Case-(ii) and non-squarefree sectors **[HEURISTIC]**

Case-(ii) primes contribute per-`p` mean `→0`: expected case-(ii)
prime divisors per `p` is `≲Σ_{q≡1(p)}1/q∼(log p)/p`, sharp-comp
subsets involving them are rarer still, and with the class factor
`1/φ_p` the total expected contribution over all `p` converges —
finite hits are not excluded, but no `C_k>0` supply arises.
Non-squarefree `ω≥2` subsets need both-no-lift squares
(`t_e(4)=t_e(k)=0` for a clean dual AP; `k`-only no-lift with
`t_e(4)≥1` forces `p=r^{t_e(4)}`-type specialisations, cf.
`k=10,M=9,p=3`): both-no-lift adm squares `≤2·10^5` count `0` for
all target `k` **[COMPUTED]**, expected total `Σ_{adm r}1/r^2=O(1)`
with small constant, and each needs further sharp/compat partners.
Contribution to `C_k` for `ω≥2`: heuristically `≪` the squarefree
tail already estimated at `≤10^{-2}`.

## 3. Paley–Zygmund revisited: what remains HT-AD-strength

Let `ξ_p=ν^{sharp,comp}_p`. Paley–Zygmund/Cauchy–Schwarz,
`#{p≤X:ξ_p>0}≥(Σξ_p)^2/Σξ_p^2`, is pure algebra. **[PROVED]**
sharpness is intrinsic to `(k,M)` (Theorem §1.2: `ord` conditions
at prime powers of `M`, no `p`); the `p`-dependence of supply is
entirely in (a) divisibility `M∣N_p` (`p≡α_M mod e_M` for adm `M`;
case-(ii) primes pin `p` uniquely) and (b) class
`M≡a_p (mod d_p) ⟺ p∣4^M-k`. The moment inputs needed are:

- **(M1) First moment / equidistribution:**
  `Σ_{p∈P_k,p≤X}ξ_p = C_k·S(X)(1+o(1))`. This is averaged
  equidistribution of the classes mod `d_p` of sharp-compound
  divisors — HT-AD with the prime-divisor set replaced by the
  sharp set and main term `C_kS(X)` in place of `Main∼log X`.
- **(M2) Second moment / pairs:** `Σξ_p^2=Σ_{M,M'}N(M,M')` with
  `N(M,M')=#{p∈P_k: M,M'∣N_p, p∣gcd(4^M-k,4^{M'}-k)}`, i.e.
  `p≡α_M(e_M)`, `p≡α_{M'}(e_{M'})` (CRT-compat pair), `p∣gcd(...)`.
  Joint AP uniformity mod `lcm(e_M,e_{M'})` *and* pair class
  uniformity mod `d_p` — strictly more than (M1).
- **(M3) Non-degeneracy:** `C_k>0` and `S(X)→∞`. Both open;
  `C^{(600)}_k=0` computed (§2.5) makes (M3) the first thing to
  check, and it may simply fail in the adm sector.

Given (M1)–(M3) heuristically, `Σξ_p^2∼Σξ_p+O(1)`
(`Σ1/φ_p^2` converges: group by `d_p=d`, at most
`ω(Φ_d(4))` values of `p`), so PZ gives
`#{ξ_p>0}≳C_kS(X)→∞`. But (M1) is already HT-AD-strength
(Phase 36 §4–5: the sharp restriction `lcm(f_r)∣M-1` destroys the
product generating function `Π(1+χ(q))` available for all
squarefree divisors, and the defect must be `o(C_kS(X))` with
`C_k∼10^{-2}` at best — a far tighter relative tolerance than
HT-AD's `o(Main)`), and (M2) is stronger still.

**Without the class condition?** No easier, in three senses.
(a) *Insufficient:* no-class sharp divisors do not give
`2pM∈A(k)`. (b) *Still HT-strength:* existence of no-class sharp
divisors infinitely often needs a compat sharp `M` to exist
(computed: none with `f≤600` in the adm sector) **and**
`P_k`-in-AP equidistribution to produce `p≡α_M (mod e_M)` —
Dirichlet alone (ignoring `p∈P_k`) is not enough, since the
supply family is indexed by admissible `p`. (c) *Fixed-`M` trick
fails with the class:* for fixed `M`, class `p∣4^M-k` allows only
finitely many `p` (prime divisors of a fixed integer), so no
single `M` supplies infinitely often; supply must vary `M` with
`p`, which is exactly the equidistribution content.

## 4. Bottom line

- Exact condition **[PROVED]**: `M∣4^p-k`, `M≡a_p (mod d_p)`,
  `ord_{r^e}(k)∣M-1 ∀r^e‖M`; squared primes additionally need
  no-lift (`t_e=0`), with counterexamples to the naive extension.
- Density **[HEURISTIC+COMPUTED]**: `C_k^{(600)}=0` (all compat
  sharp subsets absent); heuristic totals
  `C_36∼10^{-2}`, `C_18,C_6∼10^{-3}`, `C_10≪10^{-3}`, possibly
  exactly `0` in the adm sector; expected hits `∼C_k·loglog X`,
  `≲0.03` by `10^6`.
- Paley–Zygmund **[OPEN inputs]**: arithmetic fine conditional on
  (M1)–(M3); (M1)/(M2) are HT-AD-strength equidistribution for a
  thinner, non-multiplicative divisor set with smaller main term;
  no-class supply is weaker logically but still needs
  `P_k`-in-AP uniformity and a compatible sharp `M` whose
  existence is itself heuristically doubtful.

**Verdict: sharp census still rare/blocked** — not expected
positive at larger feasible `X`; conditional positivity requires
a compat sharp subset at level `>600` plus HT-AD-strength
equidistribution, with first hits at doubly-exponential scale.

## 5. Computational protocol **[COMPUTED]**

Script: `research/phase37/computational/phase37_sharp_probe.py`
(stdlib only), output `phase37_sharp_probe.json`. Command:
`python research/phase37/computational/phase37_sharp_probe.py --dmax 600`
(runtime `35.9s` recorded in JSON). Protocol: pool by cyclotomic
gcd `gcd(Φ_d(4),Φ_d(k))`, `d≤600` (trial division `≤10^4`, then
`≤10^6` for remainders `<10^{12}`, 12-base Miller–Rabin + bounded
Pollard–Brent; target-`k` gcds fully factored, `unfactored_bits=[]`;
pool prime orders verified exactly by power checks, primality of
large cyclotomic candidates is MR-probable) merged with sieve
`r≤2·10^5` (exact primes). Subsets sizes 2,3 over pool `f≤600`
(`102/54/62/53` entries; `k=2` control: triples restricted
`f≤150`, `135` entries), size 4 over `f≤120` subpool.
Small-`q` census: adm. `p≤500`, `q≤2·10^5` by direct
`pow(4,p,q)` comparison. Prime-power search: `p≤200`, `r≤5·10^4`.
Adm-square nolift census: adm-type `r≤2·10^5`.
Validations: synthetic cases §1.4 (all direct checks pass);
Phase 36 examples `k=36: 103·307 (α=10,43 mod 51)`,
`13·61·67 (α=5,7,7)` reproduced as incompatible sharp subsets;
`k=2,p=23,M=4681` sharp, non-Korselt. Caveats: size-4 enumeration
is `f≤120`-restricted (specimen size-4 terms `≤2×10^{-4}` in
`E[C]`); `k=2` cyclotomic pool incomplete (many unfactored gcd
remainders — control conclusion unaffected, it is overwhelmingly
positive); small-`q` census is `q≤2·10^5`-truncated and
`p≤500`-small against `loglog` scales.

## References (in-tree)

- `research/phase36/PHASE36_COMP_THEORY.md` §§1–5 (Phase 36 S2:
  squarefree ord-Korselt, dual constant, PZ verdict, probe
  `0/389`); `research/phase36/computational/phase36_comp_probe.json`.
- `ProofGen/Erdos479/Phase10ReciprocalNetworks.lean:297-309`
  (`CompositeSharp`, iff criterion);
  `Phase11DivisorSpectrum.lean:180-202` (`composite_spectrum_mem_A`);
  `Phase13FactorizedTarget.lean:32-78` (Carmichael sufficient
  condition).
- `research/phase36/PHASE36_COMP_CENSUS.md` (S1 truncated census:
  `0` Carmichael subsets, `X≤10^6`, `Q≤10^7`).
- Script/output: `research/phase37/computational/phase37_sharp_probe.py`,
  `phase37_sharp_probe.json`.
