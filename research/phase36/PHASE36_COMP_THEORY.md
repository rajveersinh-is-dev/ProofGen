# Phase 36 (S2) — Composite Supply Theory for Erdős Problem 479

**Status.** Research theory note only. No Lean files were edited. Nothing here
proves Erdős 479, `ReciprocalFourPrimeSupply k`, HT-AD, or infinitude of
`A(k)` for any `k`. Claims are tagged **[PROVED]** (elementary proof given
here, not formalized in Lean unless a file/line is cited),
**[HEURISTIC]** (random-model estimate), **[COMPUTED]** (script output,
protocol in §6), or **[OPEN]**. Erdős 479 remains **OPEN**.

**Scope.** Even `k` throughout (the Phase 10/11/13 composite route is the
even-`k`, base-4 route). Prime hits `ν_p` are the `|M|=1` case of the same
criterion; composite hits are `ω(M) ≥ 2`. The question is whether composite
supply `ν^comp_p > 0` infinitely often is easier to obtain — heuristically
larger, or provable by moments — than the prime supply encoded in HT-AD.

## 0. Verdict

> **Composite supply reduces to divisor-class equidistribution of
> HT-AD strength. It is not genuinely weaker via Paley–Zygmund.**
>
> (i) The exact minimal condition for `2pM ∈ A(k)` in this family is
> `CompositeSharp p M` together with `M ∣ 4^p − k` and `M ≡ a_p (mod d_p)`
> (§1, Phase 10/11 statements quoted verbatim). Carmichael/Korselt is a
> strict sufficient strengthening; the sharp condition itself is
> equivalently (for `M ∣ 4^p − k`) the "ord-Korselt" condition
> `ord_r(k) ∣ M − 1` for all `r ∣ M` **[PROVED, §1.3]**.
> (ii) Heuristically `Σ_{p≤X} ν^comp_p ≍ C_k · S(X)` with
> `S(X)=Σ_{p∈P_k,p≤X}1/φ(d_p)`, i.e. `~(log log X)` scale (`c=0` in
> `(log X)^c`), versus prime-hit `Main_μ(X) ~ log X`: composite Carmichael/
> sharp supply is suppressed by `≍ C_k/log p` per prime, with
> `C_k` a small (possibly zero) compat-filtered dual constant
> (§3, [HEURISTIC] + [COMPUTED] pool data). The naive
> `Σ 2^{ω_p}/φ_p ~ (log X)^3` scale in the brief is doubly wrong and is
> corrected in §3.1–3.2.
> (iii) Paley–Zygmund arithmetic would work *given* first- and
> second-moment asymptotics for `ν^comp_p`, but those moments are exactly
> averaged equidistribution of sharp-divisor classes mod `d_p` plus
> pair equidistribution / `P_k`-in-AP uniformity — HT-AD-strength inputs
> (§5). Even `S(X)→∞`, which the first moment needs, is **[OPEN]**
> (empirical `~log log X` only). Logically the unbounded composite-supply
> statement `H2^sharp_∞` is a genuine weakening of prime supply
> (Phase 11), but no analytic route to it weaker than HT-AD is known;
> the moment route needs HT-AD-strength input with a *smaller* main term
> and *less* structure (sharp restriction destroys the product generating
> function, §4).

## 1. Notation and the exact criterion

### 1.1 Notation

Fix even `k ∈ K_remaining` (in particular `k ≠ 0`, `k` not a power of 4).
`A(k) = {n ≥ 1 : n ∣ 2^n − k}`. Admissible primes (Lean
`admissibleFourPrimes`, `Phase15HDBridge.lean:39-45` wrappers):

```
P_k = { p prime, p > 2, p ∤ k, ord_p(k) = ord_p(4) },
d_p = ord_p(4),  φ_p = φ(d_p),  N_p = 4^p − k,
a_p ∈ [0, d_p),  4^{a_p} ≡ k (mod p)   (unique; gcd(a_p, d_p) = 1).
```

Lean prime-hit count (`Phase15HDBridge.lean:56-77`):
`bigPrimeDivsFour k p = {q prime : q ∣ N_p, q > p, q ∤ d_p}`,
`ω_p = |bigPrimeDivsFour|`, `nuFour k p = #{q ∈ bigPrimeDivsFour : q ≡ a_p (mod d_p)}`
(this is the brief's `ν_p`), `mainTermFour = ω_p/φ_p`,
`Main(X) = Σ_{p∈P_k, p≤X} mainTermFour`.

For this note, with `M > 1` odd, `gcd(M,p)=1`, `M ∣ N_p`:

| symbol | definition |
|---|---|
| `ν^{sqf}_p` | `#{M squarefree, M ∣ N_p, M ≡ a_p (mod d_p)}` (no sharpness) |
| `ν^{sharp}_p` | same + `CompositeSharp p M` (all `ω(M) ≥ 1`; primes always qualify) |
| `ν^{sharp,comp}_p` | same + `ω(M) ≥ 2` |
| `ν^{Carm,comp}_p` (`ν^comp_p` in the brief) | same with squarefree Korselt `∀r∣M: r−1 ∣ M−1`, `ω(M) ≥ 2` (hence `≥3`, §2) |

Class condition note: for `p ∈ P_k`, `M ≡ a_p (mod d_p) ⟺ p ∣ 4^M − k`
**[PROVED elementary]**: `4^M ≡ 4^{a_p} ≡ k (mod p) ⟺ M ≡ a_p (mod ord_p(4))`
by definition of multiplicative order. Also `p ∤ M` is automatic for all but
finitely many `p`: `p ∣ N_p ⟹ p ∣ 4^p − k ≡ 4 − k (mod p)`, so `p ∣ M ∣ N_p`
forces `p ∣ k−4`, finitely many `p` for fixed `k`. Odd prime divisors
`r ∣ N_p` never divide `k` (else `r ∣ 4^p`, so `r=2`).

### 1.2 The Phase 10/11/13 statements (exact)

`CompositeSharp` (`ProofGen/Erdos479/Phase10ReciprocalNetworks.lean:297-299`):

```lean
def CompositeSharp (p M : ℕ) : Prop :=
  ∀ r e : ℕ, r.Prime → 1 ≤ e → r ^ e ∣ M →
    orderOf (4 : ZMod (r ^ e)) ∣ p * (M - 1)
```

Sharp composite criterion (ibid. :305-309, `two_mul_prime_mul_composite_mem_A_iff`):
for even `k`, prime `p>2`, `M>1` odd, `gcd(p,M)=1`, `p ∣ 4^M − k`,
`M ∣ 4^p − k`:

```
2 * p * M ∈ A k  ↔  CompositeSharp p M.
```

Divisor-spectrum form (`Phase11DivisorSpectrum.lean:180-202`,
`composite_spectrum_mem_A`): if moreover `a < d_p`, `4^a ≡ k (mod p)`
(i.e. `a = a_p`), `M ≡ a [MOD d_p]`, `M ∣ 4^p − k`, and
`CompositeSharp p M`, then `2 * p * M ∈ A k`. (The class condition discharges
`p ∣ 4^M − k` automatically; the proof is exactly this reduction.)

Carmichael sufficient condition
(`Phase13FactorizedTarget.lean:32-63`, `compositeSharp_of_squarefree_carmichael`;
application ibid. :69-78, `carmichael_divisor_mem_A`): if `M` is odd,
squarefree, and `r − 1 ∣ M − 1` for every prime `r ∣ M`, then
`CompositeSharp p M` for every `p`, hence a Carmichael divisor `M` of
`4^p − k` in class `a_p` yields `2*p*M ∈ A k`. Proof there: squarefree forces
`e=1`; `ord_r(4) ∣ r−1 ∣ M−1 ∣ p(M−1)`.

**Minimal condition (answer to Task 2, first half).** Within the `2pM`
family the conditions are *exactly*: even `k`; `p` prime `>2`; `M>1` odd;
`gcd(p,M)=1`; `M ∣ 4^p − k`; `p ∣ 4^M − k` (equivalently
`M ≡ a_p (mod d_p)` for `p ∈ P_k`); and `CompositeSharp p M`. Nothing weaker
works inside this family: by the Phase 10 *iff*, dropping CompositeSharp
loses the membership (given the two divisibilities). Generic squarefree
`M ∣ 4^p − k` in class does **not** satisfy it with probability `~1`;
§3.2/§6 show the opposite (sharp fraction `0/389` coprime composite
squarefree divisors in the census, no class condition imposed).

### 1.3 Sharp = ord-Korselt **[PROVED here]**

**Lemma.** Let `p` be prime, `M > 1` squarefree, and `M ∣ 4^p − k`
(in `ℤ`). Then
`CompositeSharp p M  ⟺  ∀ r ∣ M (r prime): ord_r(k) ∣ M − 1`,
where `ord_r(k) = orderOf (k : ZMod r)`.

*Proof.* Squarefree forces `e=1` in CompositeSharp, so it says
`ord_r(4) ∣ p(M−1)` for all `r ∣ M`. Fix `r ∣ M`; then `4^p ≡ k (mod r)`, so
`ord_r(k) = ord_r(4^p) = e_r / gcd(e_r, p)` with `e_r = ord_r(4)`
(`orderOf_pow'`). For prime `p` and any `T ≥ 0`:
`e_r ∣ pT ⟺ (e_r/gcd(e_r,p)) ∣ T` (write `e_r = p^v m`, `p∤m`: if `v≥1`,
`p^v m ∣ pT ⟺ p^{v−1}m ∣ T`; if `v=0`, `m ∣ pT ⟺ m ∣ T` since `gcd(m,p)=1`;
and `e_r/gcd(e_r,p)` is `p^{v−1}m` resp. `m`). Apply with `T=M−1`. ∎

Remarks. (a) The same argument per prime power gives the general form:
for (not necessarily squarefree) `M ∣ 4^p − k`,
`CompositeSharp p M ⟺ ∀ r^e ‖ M: ord_{r^e}(k) ∣ M − 1` (the quantification
over all `e ≤ v_r(M)` collapses to maximal `e` since orders mod `r^e`
divide orders mod `r^{e'}` for `e ≤ e'`). (b) Since `ord_r(k) ∣ r−1`,
Korselt `r−1 ∣ M−1` implies ord-Korselt, strictly: e.g. `k=2, p=23,
M=4681=31·151` is sharp (`ord_31(2)=5`, `ord_151(2)=15`, both divide
`4680`) but not Korselt (`150 ∤ 4680`) **[COMPUTED, §6 validation]** — the
Phase 10/11 composite-only example. (c) Prime `M=q` is always sharp:
`ord_q(k) ∣ q−1`. (d) For `r ∣ N_p`, splitting by the Phase 11 dichotomy
(F7): if `r ∈ P_k` then `gcd(e_r,p)=1` forced (else `p ∣ α_r` and
`p ∣ e_r` contradict `gcd(α_r,e_r)=1`), so `ord_r(k)=e_r`; if
`r ∉ P_k` ("case ii") then `p ∣ e_r`, `r ≡ 1 (mod p)`, and
`ord_r(k)=e_r/p`. In both cases `ord_r(k)` is the `e'_r` of the brief's
`ord_r(4) ∣ p(M−1)` discussion.

So the hierarchy is: Korselt (`r−1 ∣ M−1`) ⇒ ord-Korselt/sharp
(`ord_r(k) ∣ M−1`) ⇒ (each separately) the two divisibilities. The middle
condition is the exact one; counting only Carmichael `M` (the brief's
`ν^comp_p`) throws away all sharp-but-not-Korselt composites, including
every 2-prime sharp composite (§2).

## 2. Carmichael numbers need ≥3 prime factors **[PROVED]**

Let `M=q1·q2` be squarefree with distinct odd primes `q1≠q2`, Korselt:
`q1−1 ∣ q1q2−1`. Modulo `q1−1`: `q1≡1`, so `q1q2−1 ≡ q2−1`, hence
`q1−1 ∣ q2−1`. Symmetrically `q2−1 ∣ q1−1`. Hence `q1=q2`, contradiction.
∎ (Also `M=q^2` is not squarefree; prime `M` is the `ω=1` case.) So
`ν^{Carm,comp}_p` counts only `ω(M)≥3` (smallest example `561=3·11·17`),
whereas `ν^{sharp,comp}_p` legitimately includes `ω(M)=2` (e.g. `4681`
above).

Size constraint for Korselt: if `Q` is the largest prime factor of a
Korselt `M` and `M=Q·M'`, then `Q−1 ∣ M−1` and `M−1 ≡ M'−1 (mod Q−1)` give
`Q−1 ∣ M'−1`, hence `Q ≤ M'`: **the largest prime factor is at most the
product of the rest**. No such constraint beyond `ord_Q(k) ≤ M−1` (usually
automatic) applies to sharp composites.

## 3. Heuristic sizes

### 3.1 Scales, and two corrections to the brief

[HEURISTIC, calibrated by Phases 27/31/32 μ-model and Phase 18 data; none
of these divergences is proved.] For `p ∈ P_k`:

- `ω_p` (Lean big prime divisors `q>p`, `q∤d_p`): `μ_p-module`
  `μ_p = log(p·log4) − log(log p) ~ log p`. (`μ_p` is Phases 27/31's
  `Σ_{p<q<4^p}1/q` model for a random integer of size `4^p`.)
- Total distinct prime factors `ω(N_p) ~ log log N_p = log(p log4) ~ log p`
  (normal order). Hence `2^{ω(N_p)}` is typically
  `p^{ln 2}` up to `(log p)^{ln 2}` factors — **polynomial in `p`, not
  polylogarithmic**. The brief's "`Σ_p 2^{ω_p}/φ_p ~ (log X)^3` scale
  (`ω_p ~ loglog(4^p)`)" conflates `log log(4^p) = log p` (so
  `2^{ω_p} ~ p^{ln2}`) with `log log p`. Under the typical-value
  independent-residue model the all-squarefree in-class sum is
  `Σ_{adm} 2^{μ_p}/φ_p`: in the dominant `t_p=1` sector (`d_p=(p−1)/2`,
  `φ_p ≍ p`, empirically ~85% of admissible `p`, Phase 32) the term is
  `~p^{ln2−1}(log p)^{−ln2}`, summing to `~X^{1−ln2}/(log X)^{O(1)}` —
  super-polylogarithmic, polynomial-ish. (A Poisson-mgf model
  `E[2^{ω_p}] = e^{μ_p}` gives even larger; both models break down for
  large subsets — correlated residues mod `d_p`, subgroup obstruction
  §4 — so only the qualitative conclusion "all-squarefree in-class count
  is huge compared with `Main`" is robust. It is also irrelevant: §1.2,
  almost all of those `M` fail sharpness.)
- Prime-hit main term: `Main_μ(X) = Σ μ_p/φ_p ~ c_k log X` heuristically
  (Phase 31/32 μ-model fits: `MainMu/log X ∈ [0.61,1.25]` at `X=10^7` for
  `k=36/18/10`). This is the brief's "`Σν_p ~ Main ~ log X`".
- `S(X) = Σ_{p∈P_k,p≤X} 1/φ_p`: empirical scale `~ log log X`
  (Phase 18 base-2 fits vs `log log X`, slopes `0.88–1.00`; Phase 14
  base-4 finite proxy increments comparable to `log log X`; our census
  §6 at `X≤500` is consistent but far too small to fit). **[OPEN]**:
  even divergence of `S(X)` (equivalently a usable lower bound
  `Main(X)→∞`) is unproved — it is half of `HDPrimeHalf`
  (`Phase15HDBridge.lean:102-106`). All `(log log X)` statements below
  inherit this uncertainty; §3.4 notes the alternative `S(X)~log X`
  reading does not change the verdict.

### 3.2 Per-prime sharp/Carmichael divisor counts (no class condition)

Random-model input: for a subset `S` of prime divisors of `N_p`, treated
as random primes `r` with `f_r = ord_r(k)` (resp. `r−1` for Korselt),
`P(M_S sharp) ≈ 1/lcm_{r∈S}(f_r)` (resp. `1/lcm(r−1)`), since sharpness is
`M_S ≡ 1 (mod lcm f_r)` and `M_S` is a unit modulo `lcm f_r` heuristically
equidistributed. Hence

```
E[#sharp divisors] ≈ Π_{r∣N_p}(1 + 1/f_r) − 1 ≤ exp(Σ_{r∣N_p} 1/f_r),
E[#Carm divisors]  ≈ Π_{r∣N_p}(1 + 1/(r−1)) − 1.
```

`Σ_{r∣N_p}1/f_r` is **[HEURISTIC]** `O(1)` on average over `p`: dual
counting (below) gives average `Σ_{r adm} 1/(φ(e_r)·e_r)` over admissible
`r` (since `Prob_p(r∣N_p) ≈ [r∈P_k]/φ(e_r)` and `f_r=e_r` for admissible
`r`), dominated by `r` with small `e_r`; the case-(ii) sector contributes
`o(1)` on average (each fixed `r` with `ord_r(k)=f`, `ord_r(4)=pf` can be a
case-(ii) divisor for only the single prime `p`; fixed-`f` pools
`{r : ord_r(k)=f}` are finite). Excluding the always-sharp primes
(`ω_p ~ log p` of them), the *composite* sharp/Carmichael count per `p`
is `O(1)` on average with a small constant (below), dominated by subsets
of small-`f` (resp. small-`r`) prime divisors — **not** by
`#{subsets} ~ 2^{ω_p}`. The `2^{ω_p}` subsets are overwhelmingly subsets
containing a large prime divisor with large `f_r`, each with sharp
probability `≤ 1/f_r^{max}`.

Dual formulation (Task 1): for fixed squarefree `M`, coprime to `k`,
`M ∣ 4^p − k ⟺ p ≡ α_M (mod e_M)` where `e_M = ord_M(4) = lcm_{r∣M} e_r`
and `α_M` exists iff the CRT system `p ≡ α_r (mod e_r)` is compatible
(prime-wise `k∈⟨4⟩ (mod r)` is **not** sufficient — e.g. §3.5). Then
`#{p≤X, p∈P_k : M∣4^p−k} ≈ π_{P_k}(X)·[compat]/φ(e_M)`
**[HEURISTIC]** (Dirichlet in the AP `mod e_M` times `P_k`-density-in-AP
`≈` its global density; the latter is Artin/Chebotarev-strength, §5).
Averaging over `p` and swapping sums, the no-class composite-sharp mean
is the compat-filtered dual constant

```
C_k^{sharp,comp} = Σ_{M sharp-comp, adm-composed, compat} 1/φ(lcm e_r(M))
                   + (case-(ii) sector, o(1) per-p average),
```

and analogously `C_k^{Carm,comp}` with Korselt instead of sharp. Both sums
are grouped by `L=lcm e_r`: at level `L` only prime divisors with
`e_r ∣ L` can occur, i.e. `r ∣ gcd(Φ_d(4),Φ_d(k))` for some `d∣L`
(admissible `r` with `ord_r(4)=ord_r(k)=d` must divide both cyclotomic
values). The pool sizes `A_d = #{r adm : e_r=d}` are tiny **[COMPUTED]**:
for `d≤60`, `Σ_d A_d = 7,16,9,9` for `k=10,36,−30,6` (`A_d ∈ {0,1,2}`,
exactly one admissible prime for each of a sparse set of `d`; §6). So at
each level `L` there are only `≤2^{Σ_{d∣L}A_d}` candidate subsets,
fraction `~1/L` sharp (`M≡1 mod L`), fraction
`~φ(L)/Πφ(e_r)` CRT-compatible — the level-`L` dual contribution is
`≪ 2^{O(τ(L))}/(L·φ(L))`, summable, dominated by small `L`. This is the
correct replacement for the brief's "`#{triples}·P(Korselt)` with triples
`~ω_p³/6`": most triples of divisors of `N_p` contain a large prime and
have probability `~1/lcm(r−1)` (Korselt) or `~1/lcm(f_r)` (sharp) so small
that their total contribution is negligible next to the small-`e` pool;
and `ω_p³/6` counts triples of the ~`log p` divisors, of which only
`O(1)` have all factors in the small-`e` pool on average.

Small-`e` sector **[COMPUTED]**, `e_r≤60` pools, subsets of size 2–4
satisfying ord-Korselt (`e_r∣M−1`) / Korselt, with dual weights
`1/φ(lcm e_r)` *before* the compat filter:

| `k` | pool `Σ_{d≤60}A_d` | sharp-comp subsets (`e≤60`) | dual weight | Korselt subsets | after compat |
|---|---|---|---|---|---|
| 36 | 16 | `103·307` (size2), `13·61·67` (size3) | `0.0313+0.0125` | none | **0** (both incompatible) |
| 10 | 7 | none | 0 | none | 0 |
| −30 | 9 | `47·277` (size2), `17·23·79` (size3) | `0.0455+0.0021` | none | `0.0021` (triple only) |
| 6 | 9 | none | 0 | none | 0 |

So `C_k^{sharp,comp}` is heuristically `≤~0.05`, plausibly `~0.002–0.04`,
and `C_k^{Carm,comp}` strictly smaller (zero in the `e≤60` sector for all
four tested `k`, before compat). It is also *possible that the full
compat-filtered sum is exactly `0` for some `k`* (no admissible
sharp-compound `M` at any level, the tail being summable-small): the
heuristic expectation of the total weight is `≪1`, so vanishing is not
excluded. **[COMPUTED]** census (§6): among all composite squarefree
divisors (no class condition) in the complete-factorization subset
(25 admissible `p≤500` across `k=6,10,36,−30`), sharp-compound count is
`0` out of `389` coprime composite squarefree divisors (390 counting one
pair divisible by `p` itself, excluded by the coprime hypothesis); prime
divisors (always sharp) account for all sharp divisors found. Positive control `k=2`
(excluded): sharp-compound divisors are found immediately (`4681` at
`p=23`, another at `p=73`), showing the census detects them when present.

### 3.3 Adding the class condition

Given `M ∣ N_p` sharp-compound, `P(M ≡ a_p (mod d_p)) ≈ 1/φ_p`
**[HEURISTIC]** (equidistribution of `M mod d_p` over units; `0` if
`gcd(M,d_p)>1`, a `d_p/φ_p = O(log log d_p)` correction at most). Hence

```
E[ν^{sharp,comp}_p] ≈ C_k^{sharp,comp} / φ_p,
E[ν^{Carm,comp}_p]  ≈ C_k^{Carm,comp}  / φ_p,     C^{Carm} ≪ C^{sharp},
Σ_{p≤X} E[ν^comp_p] ≈ C_k · S(X) ~ C_k · log log X   [HEURISTIC, if C_k>0].
```

In `(log X)^c` terms: **`c=0`** (times a `(log log X)^1` factor), versus
prime hits `~log X` (`c=1`). Composite supply does **not** dominate; it is
suppressed by `≍ C_k/log p` per prime (`C_p/ω_p` with `C_p=O(1)` vs
`ω_p~log p`). Even under the alternative scale `S(X)~log X`, `c=1`: parity
with primes, never dominance. If `C_k=0` (§3.2), the adm-sector composite
supply is identically zero and only the `o(S(X))` case-(ii)/large-level
tail remains — heuristically `≪ log log X`, possibly bounded.

Pigeonhole check (Task 1): existence of an in-class divisor via
`max class count ≥ total/φ_p` needs total `> φ_p`. Sharp-compound total
per `p` is `O(1)` on average (`≪φ_p` for large `p`) — useless. Even the
all-squarefree total `2^{ω_p} ~ p^{ln2}` is `< φ_p ≍ p` in the dominant
`t_p=1` sector for large `p` — also useless there; in small-`d_p` sectors
pigeonhole does force many in-class squarefree `M`, but §3.2 says the
sharp ones among them are `O(1)` regardless.

### 3.4 The CRT-compat filter (dual view, Task 1/3)

For fixed `M`, `#{p : M∣4^p−k}` is governed by `p≡α_M (mod e_M)`, and
`α_M` exists iff `α_r≡α_s (mod gcd(e_r,e_s))` for all pairs. **[COMPUTED]**
examples: `k=36`, `M=103·307` (`e_r=51` both, `α=10` vs `43 (mod 51)`) and
`M=13·61·67` (`e=6,30,33`, `α=5,7,7`) are ord-Korselt but CRT-incompatible,
so they divide **no** `4^p−36` at all, for any integer `p`. The
compat probability for a random level-`L` subset is
`~φ(L)/Π_{r∣M}φ(e_r)`, which is precisely what makes the dual constant
`C_k` in §3.2 small. Per-`p` counting hides this filter (divisors of a
given `N_p` are automatically compatible, with `α_r ≡ p`); any dual
proof must pay it.

## 4. Divisor character sums: what breaks

All-squarefree (no sharpness): with
`Q'_p = {q∣N_p : q odd, (q,d_p)=1}`, `ω'_p=|Q'_p|`, orthogonality gives

```
ν^{sqf}_p = (1/φ_p) Σ_χ χ(a_p)^{-1} Π_{q∈Q'_p} (1+χ(q)),
main   = 2^{ω'_p}/φ_p.
```

This *does* have product form — subset products equidistribute mod `d_p`
iff the characters `Π(1+χ(q))` cancel. Obstructions: the subgroup
`H_p=⟨q mod d_p : q∈Q'_p⟩ ≤ (Z/d_p)^×` may not contain `a_p` (then
`ν^{sqf}_p=0` identically, the Phase 11 H2 obstruction), and divisors
`q≡1 (mod d_p)` contribute factors `2` with no cancellation.

Sharp/Carmichael restriction: `ν^{sharp}_p = (1/φ_p)Σ_χ χ(a_p)^{-1}
Σ_{S sharp} χ(Π_{r∈S}r)`. The inner sum is over subsets satisfying the
*global* condition `lcm_{r∈S}(f_r) ∣ Π_{r∈S}r − 1` — it is not a product
over `r∈S` of local factors, and no Euler-product/Möbius factorisation
over `S` is known (indicators of `L_S ∣ M_S−1` couple the subset size,
its product, and `lcm f_r` simultaneously). The "main term" is
`#{sharp, (M,d_p)=1}/φ_p ~ C_p/φ_p ≪ 1` typically, so when
`ν^{sharp,comp}_p=0` the defect is `-main` (100% relative error);
`Σ_p (ν−main) = o(Σ main)` averaged over `p` is exactly the
equidistribution of sharp-divisor classes mod varying `d_p` — an
HT-AD-type statement (cf. Phase 15/24: for primes,
`ν_p−main_p = (1/φ_p)Σ_{χ≠1}…`, and HT-AD is its averaged `o(Main)`
form), here with main term `C_k S(X)` instead of `Main_μ(X)~log X` and
without the product structure that makes the prime case even statable as
a character sum over a *known* set of primes. The Carmichael restriction
(`lcm(r−1)∣M−1`) is strictly worse in the same way.

## 5. Paley–Zygmund / second moment: verdict

Let `ξ_p = ν^{sharp,comp}_p` (same discussion for `ν^{Carm,comp}`).
Cauchy–Schwarz/Paley–Zygmund: `#{p≤X : ξ_p>0} ≥ (Σξ_p)²/Σξ_p²`.
[HEURISTIC] conditional on the divisor sets, `ξ_p ≈ Poisson(λ_p)`,
`λ_p = C_p/φ_p` with `C_p=#sharp-compound divisors (no class)`, so
`Σξ_p² ≈ Σλ_p + Σλ_p²`. Now `Σλ_p ≈ C_k S(X)` (§3.3) and
`Σλ_p² ≈ C_k² Σ 1/φ_p² = O(1)` heuristically (`Σ_d A_d/φ(d)²` converges;
small-`d_p` contributions are finite per `d` since `#{p:ord_p(4)=d} ≤
ω(Φ_d(4))`), hence `Σξ_p² ~ Σξ_p` and
`#{ξ_p>0} ≳ Σξ_p ~ C_k S(X) → ∞` **if** `C_k>0`, `S(X)→∞`, and both
moment asymptotics hold. The arithmetic is fine; the inputs are the
problem:

1. **First moment** `Σξ_p ~ C_k S(X)` is averaged equidistribution of
   sharp-divisor classes mod `d_p` (the `1/φ_p` factor, averaged over
   `p` with `M∣N_p` correlated to `d_p` through `p`). Unproved; same
   uniformity wall as HT-AD (varying modulus `d_p`, discrete log `a_p`,
   `P_k` with no known density in APs).
2. **Second moment / pairs.** `Σξ_p² = Σ_{M,M'} N(M,M')` with
   `N(M,M')=#{p≤X : M,M' sharp-comp, both ∣N_p, both ≡a_p (mod d_p)}`.
   Both class conditions `⟺ p ∣ gcd(4^M−k, 4^{M'}−k)`, and both
   divisibilities `⟺ p≡α_M (mod e_M)`, `p≡α_{M'} (mod e_{M'})`
   (CRT-compat of the pair required), plus `p∈P_k` with `p` in a fixed
   AP modulo `lcm(e_M,e_{M'})`. Counting this uniformly over pairs
   `(M,M')` with `e_M,e_{M'}` up to `X^{1−ε}` (beyond which AP density
   heuristics fail) is Chebotarev/Dirichlet uniformity in
   `lcm(e_M,e_{M'})` *and* in `d_p`, with `P_k` itself an exact-order
   (Artin-type) condition — strictly more uniformity than HT-AD for
   primes, which needs it only for single prime divisors `q`.
3. **`C_k>0` and `S(X)→∞`** are themselves open (§3.2, §3.1); P–Z gives
   nothing if `Σξ_p` is bounded.

**Verdict: HT-AD-strength** (the first option in the brief's fork).
Composite supply is a *logically weaker target* (`H2^sharp_∞`:
unbounded sharp composite partners exist — implied by prime supply,
Phase 11 Bridge 2.5 corrected, and it does not imply averaged
equidistribution), but every known analytic mechanism to prove even the
weaker target (first/second moments, divisor correlations à la
Paley–Zygmund) requires equidistribution inputs of HT-AD strength,
applied to a thinner, non-multiplicative divisor set with smaller main
term. Divisor correlations do not evade the wall; they multiply it
(pairs `(M,M')` need joint uniformity). No unconditional composite
supply for any `k∈K_remaining` is known — consistently, Phase 11 records
no composite-only sharp example for `k∈K_remaining` at all, and our
census (§6) finds none for `p≤500` (complete subset), while the excluded
case `k=2` has them immediately.

What *would* suffice, in increasing strength: (a) `H2^sharp_∞`
(unbounded existence, weakest, no moments); (b) first moment
`Σ_{p≤X}ξ_p ~ C_k S(X) →∞` + `S(X)→∞` (then infinitude with no second
moment at all — `Σξ_p→∞` alone gives infinitely many `p` with `ξ_p>0`
since each `ξ_p ≤ log_4 N_p` is finite per `p`... more precisely
`#{ξ>0}≥Σξ/max_p ξ_p` is useless, but `Σξ=∞` with `ξ_p` finite-valued
does imply `ξ_p>0` infinitely often: if `ξ_p=0` eventually then
`Σξ_p` is bounded); (c) P–Z with second moment as above. Note (b) is
already HT-AD-strength: it is the averaged class equidistribution for
sharp divisors. There is no known proof of (a) either.

## 6. Computational evidence

Script: `research/phase36/computational/phase36_comp_probe.py`
(standard library only), output `phase36_comp_probe.json`; positive
control `phase36_k2_control.json`. Protocol: admissible `p≤500` for
`k∈{6,10,36,−30}`; exact `N_p=4^p−k`; trial division by all primes
`≤10^6`, Miller–Rabin probable-prime test (first 12 prime bases), bounded
Pollard–Brent (200k steps) on remainders. **Complete subset only** for
divisor counts: 25 of 94 admissible `p` (k=10: 5/19, k=36: 7/37,
k=−30: 6/19, k=6: 7/19) factored completely — a biased subset
(factorable `N_p`), so counts are illustrative evidence, not an unbiased
sample. Sharpness checked as `k^{M−1}≡1 (mod r)` ∀`r∣M`, spot-verified
against the direct `4^{p(M−1)}≡1 (mod r)` form on ≤200 subsets per `p`
(all matched). `S(X)`, `MainMu(X)` are exact over all admissible `p≤X`.

Validations (both reproduce the in-tree examples):

| case | `M∣4^p−k` | in class `a_p (mod d_p)` | sharp | Korselt |
|---|---|---|---|---|
| `k=2, p=23, M=4681=31·151, d_p=11, a_p=6` | yes | yes | **yes** | no (`150∤4680`) |
| `k=10, p=13, M=641·17449, d_p=6, a_p=5` | yes | yes | **no** | no |

Census aggregates over the complete subset (all `p≤500`):

| `k` | complete `p` | `Σν_p` (main) | `Σν^{sqf,comp}` in-class | `Σν^{sharp,comp}` in-class | `Σν^{Carm,comp}` in-class | sharp-comp (no class) | `S(500)` | `MainMu(500)` |
|---|---|---|---|---|---|---|---|---|
| 10 | 5 | 1 (1.22) | 4 | 0 | 0 | 0 | 1.78 | 2.01 |
| 36 | 7 | 3 (3.30) | 9 | 0 | 0 | 0 | 1.76 | 4.71 |
| −30 | 6 | 2 (1.72) | 2 | 0 | 0 | 0 | 1.33 | 3.48 |
| 6 | 7 | 0 (1.72) | 3 | 0 | 0 | 0 | 0.82 | 2.38 |

Headline: **0 sharp-compound divisors at all** (with or without class)
among 389 coprime composite squarefree divisors in the complete subset, while
18 composite squarefree divisors lie in class `a_p` (sharpness, not the
class, is the binding filter at this range) and prime hits occur at the
expected main-term scale. All-sqf main terms `Σ2^{ω'_p}/φ_p` (34.9 total
over the 25 `p`) vs actual in-class sqf counts (25) are the same order —
no evidence against sqf equidistribution, and none for it at this size.
Positive control `k=2` (separate run, `p≤100`): sharp-compound in-class
found at `p=23` (`M=4681`) and `p=73`; `Σν^{sharp,comp}=2`, `Σν^{Carm,comp}=0`
— sharp ⊋ Carmichael already visible there. Cyclotomic pool `A_d`
(`d≤60`, from `gcd(Φ_d(4),Φ_d(k))`): `ΣA_d = 7 (k=10), 16 (k=36), 9 (k=−30),
9 (k=6)`, `A_d∈{0,1,2}`; `51` for `k=2` (denser — `k=2` is the excluded
power-of-2 case). Pool subset/compat analysis is in §3.2/3.4
(**[COMPUTED]** with the same script's cyclotomic routines).

Caveats: `p≤500` is tiny against `log X` scales; the complete subset is
factorability-biased (plausibly toward smaller largest prime factor,
which if anything *favours* finding small-`f` sharp subsets, so the
`0/389` is if anything generous to composite supply); Miller–Rabin is
probable-prime (12 bases) for large cofactors.

## 7. Bottom line

- Exact needed condition (§1): `M∣4^p−k`, `M≡a_p (mod d_p)`,
  `CompositeSharp p M` — equivalently ord-Korselt `ord_r(k)∣M−1`;
  Carmichael/Korselt is sufficient, strictly stronger, and forces
  `ω(M)≥3` while sharp allows `ω(M)=2`.
- Heuristic size (§3): `Σ_{p≤X}ν^comp_p ~ C_k·S(X) ~ (log log X)`
  scale (`c=0`), `C_k` small/possibly zero, versus prime `Main~log X`.
  Correcting the brief: `2^{ω_p}` is polynomially large (not
  `(log X)^3`), but sharpness/Carmichael density `~1/lcm(f_r)` and the
  CRT-compat filter reduce the *relevant* per-`p` count to a small
  constant `C_k`, after which the class factor `1/φ_p` gives `S(X)`.
- Character sums (§4): sharp restriction destroys the product generating
  function; summed defect `o(main)` is HT-AD-strength equidistribution
  with main term `C_k S(X)`.
- Paley–Zygmund (§5): arithmetic works conditional on moments; moments
  need HT-AD-strength equidistribution (plus pair uniformity). **Verdict:
  composite supply `≙` HT-AD-strength, not genuinely weaker.** The
  logical weakening `H2^sharp_∞` exists on paper, but no known proof
  route reaches it below HT-AD strength, and computationally composite
  sharp supply is if anything scarcer than prime supply in the searched
  range for `k∈K_remaining`.

## References (in-tree)

- `ProofGen/Erdos479/Phase10ReciprocalNetworks.lean:297-309,424-431`
  (`CompositeSharp`, iff criterion, `ReciprocalCompositeSupply`).
- `ProofGen/Erdos479/Phase11DivisorSpectrum.lean:180-202`
  (`composite_spectrum_mem_A`); `research/phase11/PHASE11_AVERAGE_SUPPLY.md`
  §§2.2, 3.6-3.7 (H2/H2^sharp, `k=10,p=13` non-sharp example, `k=2`
  composite-only example, dichotomy F7).
- `ProofGen/Erdos479/Phase13FactorizedTarget.lean:32-78`
  (`compositeSharp_of_squarefree_carmichael`, `carmichael_divisor_mem_A`);
  `:413-449` (odd-track analogue).
- `ProofGen/Erdos479/Phase15HDBridge.lean:39-106` (`nuFour`, `mainTermFour`,
  `HDPrimeHalf`); Phase 24/27/31/32 μ-model and `Main~log X` scale
  (`research/phase31/PHASE31_DYADIC_AUDIT.md` §1, §3;
  `research/phase32/PHASE32_TOPBLOCK_AUDIT.md` §2); Phase 18 `S(X)` data
  (`research/phase18/PHASE18_HD_DIVERGENCE_TWO.md`, base-2 analogue).
- Script/output: `research/phase36/computational/phase36_comp_probe.py`,
  `phase36_comp_probe.json`, `phase36_k2_control.json`.
