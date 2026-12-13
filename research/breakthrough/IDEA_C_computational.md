# IDEA_C — Computational / experiment-driven ideas for Erdős 479

**Lens:** computation and the project's own computational record.
**Status of everything below:** evidence and proposals, not proof. New
experiments run for this note are labelled **NEW RUN** with exact scripts in
`research/breakthrough/` (stdlib Python; direct `pow(2,n,n)==k%n` membership
tests; no Lean file was edited). `ProofGen/Conjecture84Rad5Ecc6.lean` was read
and left untouched (per `ProofGen/Erdos479/AGENTS.md:45-48`): it is an
unrelated graph-theory file (induced trees, `rad=5`); the only transferable
item is its bitmask-`decide` enumeration pattern (Idea 11).

Record mined: `erdos-479-research/STATUS.md` (Phases 9–185),
`ProofGen/Erdos479/AGENTS.md`, `research/phase29/computational/verify_power_residue.py`,
`research/phase187/computational/census_pairs.py` + `CENSUS_NOTES.md` (corrected
pair census), `research/phase47/computational/phase47_search.py/.json` (direct
scan), Phases 11–52 probes (spectrum/coherent/adjoin/ECM), Phases 36–37
(composite/sharp), Phases 125/130 (SignedEquid numerics), Phase 75
(`delta_check.py` mirror), `research/wall1_leads/LEADS_STRUCTURAL.md` (L01–L16).

---

## Idea 1 — Δ ≡ 0 family `k = -4t⁴`: the sector route is *provably* dead there; stop trying to prove Δ > 0 in general

**Description.** `DeltaBasePosFour k` (`ProofGen/Erdos479/Phase75Delta.lean:1940`)
asks for some `yB ≥ max(2,|k|)` with `0 < deltaSumOver k (primeSetUpTo yB)`,
where `deltaSumOver` (`:285`) is the alternating subset sum of `arithC`
(`:56`, the `d2arith` density). LEADS_STRUCTURAL L05 (`research/wall1_leads/LEADS_STRUCTURAL.md:181-219`)
conjectures this holds for all `k` (at least all `HrAll k`), on positive
evidence over `2^s3^e5^f` with exponents `≤3` and odd primes `≤53` with
exponents `1,2,3`.

**NEW RUN (refutation).** `research/breakthrough/delta_sweep.py` swept **all
6000 nonzero `k` with `|k| ≤ 3000`**, evaluating the Phase-75 mirror
(`research/phase75/computational/delta_check.py:683`, `delta_factorized`) at
`y0 = max(2,|k|,max R_k)` (sign is constant for `y ≥ y0`: extra primes only
multiply by `0 < L_p < 1`). Cross-checks: factorized = brute-force at `y=10`
(exact `Fraction`) for `k ∈ {6,10,18,30,36,-6,54,108}` and for `k=-324`.
**Exactly five zeros in range: `k ∈ {-4,-64,-324,-1024,-2500} = {-4t⁴ : t=1..5}`**,
and **no negative values anywhere**. `research/breakthrough/delta_zero_check.py`
extends this: for `t=1..10`, `delta(y)=0` for every tested `y ∈ {2,3,5,7,10,20,30,60}`,
`R_k = ∅`, discs `⊆ {1,4,8}`. The next-smallest family is also clean:
`k=-9t⁴` (`-9,-144,-729,-2304`, values `≈0.045–0.048` at their `y0`).

**Why NEW.** L05's evidence base missed `-324 = -2²·3⁴` and `-2500 = -2²·5⁴`
(exponent 4) and all larger fourth powers. Two of the zeros, `-324` and
`-2500`, have `valGcd = 4` (a power of two), hence **HrAll holds** by the
Phase-183 classification (`hrAll_iff_valGcd_eq_pow_two`, cited in
`research/wall1_leads/LEADS_STRUCTURAL.md:72-98`; `Gk=4` in the mirror).
For HrAll `k`, `arithC` agrees with the true `finC` on squarefree pairs
(`Phase75Delta.lean:53-55`), so the SectorSplit δ-clause sum is identically
`0` and **no `δ>0` exists**: the KMN sector route (`sectorSplitHypFour_of_deltaBasePosFour`,
`Phase75Delta.lean:1963`) cannot prove `(A k).Infinite` for `k=-324,-2500,…`
— even though `A(k)` is hit-rich by other shapes (**NEW RUN**:
`composite_seed_sweep.py` at `C≤20000, q≤2·10⁶` finds 25 unique hits for
`k=-324` and 25 for `k=-2500`; `extended_pair_census.py` finds **zero** `2pq`
hits for both at `QMAX=300000` (`E_φ≈1.09, 0.79`), but `k=-5184=-4·6⁴` has two
`2pq` hits `(41,2593),(41,4513)` — Δ=0 blocks the *proof route*, not membership).

**Expected impact.** High. Kills a planned phase (L05), forces an explicit
case split (`sqfInt`/quartic class `-4t⁴` vs rest) in any sector-based master,
and points the `-4t⁴` family at the oddtrack/composite routes (Ideas 2–4),
which empirically supply it.

**Effort:** S (classification experiment) / M (Lean formalization).

**Exact next step.**
1. Experiment (1 hour): sweep `k=-u²` for `u ≤ 2000` and `k=-4t⁴`, `-9t⁴` for
   `t ≤ 50` with `delta_sweep.py`; compute the *limit* `δ∞(k)=delta(y0)·∏_{p>y0}L_p`
   (not just `delta(y0)`) so families at different `y0` are comparable; test the
   classification conjecture "Δ≡0 iff `k=-4t⁴`".
2. Lean statement to attempt: `deltaSumOver (-4*t^4) (primeSetUpTo y) = 0` for
   `2 ≤ y`, by prime-insertion induction (`deltaSumOver_insert_prime`,
   `Phase75Delta.lean` §insert lemmas) reducing to the 4-term `{2}`-sum, using
   that all discs lie in `{1,4,8}` (`R_k=∅`) so `d2arith` is odd-prime invariant.
   Corollary: `¬ DeltaBasePosFour (-4*t^4)`.

---

## Idea 2 — Composite-seed q-major census `n = c·q` (any `c ≤ CMAX`, prime `q ≤ QMAX`): a witness machine that subsumes pairs, triples, and squares

**Description.** For prime `q`, `q | 2^{cq}-k` iff `c ≡ a_q (mod d_q)`, where
`d_q=ord_q(2)`, `a_q=dlog_2(k mod q)` (since `cq ≡ c (mod d_q)`). So for every
prime `q ≤ QMAX`, **every** integer `c ≤ CMAX` in that one residue class is a
candidate, tested directly by `pow(2,cq,cq)==k%(cq)`. No factoring of any
`2^c-k`, no prime-seed restriction, no sharp/in-class packaging. This is the
Phase-187 q-major trick (`research/phase187/computational/census_pairs.py:13-20`)
with the prime cofactor `p` replaced by an arbitrary cofactor `c`.

**NEW RUN.** `research/breakthrough/composite_seed_sweep.py`:
- `k=3, QMAX=10⁷, CMAX=2000`: 3759 candidates, **exactly 1 hit** — the known
  `4700063497 = 893·5263229` (`893=19·47`). At `CMAX=20000, QMAX=2·10⁶`: 0 hits.
  (Direct scan, Phase 47, found none `≤24M`.)
- `k=33, QMAX=2·10⁶, CMAX=20000`: **new-in-repo hit**
  `2463240427 = 11153·220859 = 19·587·220859 ∈ A(33)` (grep finds it only in
  this run's JSON; `k=33` previously had only the prime `31` below `24M`).
- `k=-11,-21, QMAX=10⁷, CMAX=20000` (~44k candidates each): **no nontrivial hit**
  (only `n=13`, resp. `23`). See Idea 7.
- `k=-324,-2500, QMAX=2·10⁶, CMAX=20000`: 25 unique hits each (Idea 1).

**Why NEW.** Phase 187 restricts `c=p` prime (`research/phase187/computational/census_pairs.py:46-50`);
Phase 29 Hunt A restricts to coherent squarefree pools at `k=18`, `E≤200`
(`research/phase29/computational/phase29_pools_selflog.py:4-21`, outcome "none"
at even `E`, max size 3 odd — `research/phase29/PHASE29_MECHANISMS.md:20-64`);
Phase 48/49 adjoin searches start only from Phase-47 seeds and need factoring
or an `L|p-1` filter (Idea 9). Empirically the restriction to prime `c` is
costly: in Phase 47 (`research/breakthrough/mine_witnesses.py`, `shape_counts.py`),
of hits with `n>200000`, the cofactor after removing the largest prime power
has **median 358 and ≤20000 in 97.3% of cases** — i.e. a `CMAX=20000` sweep
covers almost every large hit's natural representation, at `n` up to
`CMAX·QMAX = 2·10¹¹`, vs the direct scan's `2.4·10⁷`.

**Expected impact.** High as an evidence/witness engine: it is the only method
so far that reaches the `k=3` solution scale, and it works uniformly for odd
`k` (where the base-4/`2pq` architecture is 2-adically inapplicable), for
Δ=0 `k` (Idea 1), and for HrAll-false `k` (Idea 6). It also produces the
candidate-level data Ideas 3–5 need.

**Effort:** S to run wider; M to optimize (BSGS dominates: ~90 s/`k` at
`QMAX=10⁷`; Pohlig–Hellman `a_q` as in `phase29_pools_selflog.py` Hunt B, or
batch-gcd primorial sieving per `c`, should cut this ≫10×).

**Exact next step.** Run the sweep for every sparse `k` (Phase-47 hit count
`≤1` nontrivial: `k ∈ {3,33,-11,-21}` plus `k=25` from Idea 7, and the Δ=0
family `-4t⁴`, `t≤6`) at `QMAX=10⁷, CMAX=20000` (~90 s each in current code);
formalize the `k=33` hit by the structured ZMod-factor method used for
`witness_4700063497_mem_A_three` (`ProofGen/Erdos479/LocalObstructions.lean:93`,
per `research/phase187/computational/CENSUS_NOTES.md:85-94`), not by kernel
`decide` on `2^n`.

---

## Idea 3 — “Super-seed” cofactors: fixed `c` with many adjoinable primes `q` (data-mined parametric families)

**Description.** Group known hits by `(k, c)` where `c = n / (largest prime
power)`. 

**NEW RUN (data mining).** `research/breakthrough/cofactor_groups.py` on
`research/phase47/computational/phase47_search.json`: **108 `(k,c)` groups
with ≥2 hits**. Largest: `k=34, c=30 ∈ A(34)` with adjoinable primes
`11,47,107,647` (`n=330,1410,3210,19410`); `k=34, c=330` with `29,383,29599`;
`k=40, c=156` with `107,641,21277`; `k=-19, c=49` with `7,211,1303,284269`;
`k=-26, c=54` with `5,47,56311`. Crucially, **`k=46, c=91 ∉ A(46)`** still has
three adjoinable primes `5237,8753,173357` giving hits — seed membership in
`A(k)` is *sufficient* (Phase-33 adjoin theory) but **not necessary** for
`cq ∈ A(k)`. My composite sweep adds more: `k=-324, c=1700` (×3 large `q`),
`k=-2500, c=884` (×3).

**Why NEW.** Phase 48 tested adjoin *chains* from maximal seeds (longest 3
steps, all stop in bound), and Phase 50 found sequential adjoins from one
`k=-34` triple all fail at step 2 (`erdos-479-research/STATUS.md:660-664`).
Nobody grouped the *existing* witness record by cofactor to find seeds with
multiplicity ≥3, nor used `c ∉ A(k)` seeds systematically (the composite sweep
does this implicitly; grouping its output by `c` makes it explicit).

**Expected impact.** Medium–high. A `c` with many adjoinable `q`'s is a
finite, checkable certificate that the `cq` supply at that `c` is rich; if
super-seeds exist at arbitrarily large `c` with ≥2 adjoinable primes each,
that is a concrete infinitude mechanism *different* from prime-seed
SignedEquid: growth comes from `c` growing through super-seeds, not from
`p ≤ X` primes. It also gives a purely computational discriminator: compare
`max_c #{q ≤ Q : cq ∈ A(k)}` across `k` (sparse vs rich).

**Effort:** M.

**Exact next step.** From `composite_seed_sweep.py` output (rerun at
`QMAX=10⁷, CMAX=20000` for `k=6,10,18,36,-324,34,46`), tabulate
`N_c = #{q : cq ∈ A(k)}` per `(k,c)`; test which arithmetic features of `c`
(number of prime factors, `λ(c)`, the `ord_r(2)` for `r|c`, `gcd` conditions
from Phase-33 adjoin theory) predict `N_c ≥ 3`. Candidate Lean statement:
a multiplicativity lemma "`c·q ∈ A(k)` for all adjoinable `q`" with
*hypotheses only on `c`'s prime factors* (no `c ∈ A(k)` assumption), modelled
on `mem_A_of_compHit` (Phase 36, `erdos-479-research/STATUS.md:750-752`) but
with the direct `cq` congruence verified prime-power by prime-power.

---

## Idea 4 — Multi-prime supply has main term `~ log X`, pair supply only `~ (log log X)²`: quantify it per-`k` and use the margin

**Description.** The live architecture counts prime-seed pairs `2pq`
(SignedEquid/HTAD, Phases 22–41). But the empirical supply is dominated by
multi-prime `n`. **NEW RUN** (`research/breakthrough/shape_counts.py` on
Phase 47, 695 nontrivial hits): `n>3·10⁶` hits (99 total) split as
`2pq`: 15, odd `pqr`: 26, `ω≥4` or prime powers: 37, `pq/2p`: 17,
`2^a·p·q` other: 4, prime: 0 (prime hits satisfy `p | 2-k`, hence bounded).
Even for even `k`, odd `n` accounts for 236/540 nontrivial hits. Meanwhile
the Phase-36 composite-sharp route found **zero** sharp-compound in-class
divisors in its complete subset for `k ∈ {10,36,-30,6}`
(`research/phase36/computational/phase36_comp_probe.json`, `sum_sharpcomp_inclass=0`
throughout; validation `k=10,p=13,M=641·17449`: divides `4^p-k` but sharp =
False), and Phase 37's dual sharp pools gave `C_k^{(600)}=0`
(`research/phase37/PHASE37_NOVELTY_AUDIT.md:21`). So the *packaged* composite
route (sharp + in-class) looks empty while *unpacked* composite hits are the
majority — the packaging, not compositeness, is wrong.
A legacy heuristic already asserts multi-prime densities
`Σ_{n≤X} P(n | 2^n-k) ~ log X` vs `(log log X)²` for pairs
(`erdos-479-research/agent_outputs/phase4/cycle1_groupA_hadjoin.md:62`).

**Why NEW.** The legacy heuristic was never turned into a per-`k` measurable
growth curve, and Phases 36–37 measured the wrong (sharp) quantity.
The composite-seed census (Idea 2) gives a clean observable:
`H_comp(k;C,Q) = #{(c,q): c≤C, q≤Q, cq∈A(k)}` and its prime-only sub-count
`H_pair`, whose ratio and `C`-growth can be fit.

**Expected impact.** High if the `log X` supply is real per-`k`: an analytic
proof through composite moduli has logarithmically more room than the
`loglog`-divergent pair main term (which is why SignedEquid numerics stall at
`E_φ≈2`, Phases 125/130/187 — see Idea 7). It is also the natural route when
the pair route is obstructed (odd `k`, Δ=0 `k`, HrAll-false `k`).

**Effort:** M (experiment) / L (any analytic counterpart).

**Exact next step.** For `k ∈ {6,10,3,-3,-324,54}` compute `H_comp(k;C,Q)`
at `Q=10⁶`, `C ∈ {10²,10³,10⁴,10⁵}` (composite sweep, ~10 s/`k` at `Q=10⁶` in
current code), and fit `H_comp / log C`, `H_comp / (loglog C)²`, and the
pair-only fraction. Report per-`k` whether composite growth already separates
from pair growth at accessible `C`. Do **not** claim an asymptotic from this;
the deliverable is the fitted exponent and the `C` at which `H_comp ≥ 20`
(per-`k` "verdict-quality" threshold that pair counting cannot reach, cf.
Phase-130 Gate G130 requiring main `≥5–10`).

---

## Idea 5 — Pooled sector-stratified discrimination of the main-term denominator (`1/φ(d_p)` vs `1/d_p` vs visibility-corrected)

**Description.** `SignedEquidHypFour` uses `main_p = ω_p/φ(d_p)`. Phase 169
already showed the *averaged* Chebotarev main term was mis-stated
(`X/(ℓ²log X)` vs exact `X/(ℓ(ℓ-1)log X)`, `erdos-479-research/STATUS.md:73`).
At the per-`p` level, the preserved script
`research/phase29/computational/verify_power_residue.py` verifies an algebraic
visibility identity: for admissible `p` with `s=(p-1)/d_p`, `d=d_p`, and prime
`ℓ|d`, `ord_p(4^{(p-1)/ℓ}) = ℓ/gcd(ℓ,s)`. This predicts the conditional hit
probability given `q | 4^p-k` may depend on `gcd(ℓ,s_p)` for `ℓ|d_p` — i.e.
the correct per-`p` weight may be `B(p)/φ(d_p)` for an explicit visibility
factor `B(p) = ∏_{ℓ|d_p} f(ℓ, gcd(ℓ,s_p))`, not `1`.

**NEW RUN (pilot, honestly underpowered).**
`research/breakthrough/sector_stratify.py` at `QMAX=300000` for
`k ∈ {6,10,12,-6,54,-324,108}`: pooled admissible hits 15 vs `ΣE_φ≈11.4`
(ratio 1.31); every `ℓ|s_p` stratum has `E_φ < 0.25` (zero hits, no
information); `d_p>500` strata hold ~90% of `ω_p` but <15% of `E_φ`;
non-admissible (`gcd(a_p,d_p)>1`) candidates (~2500 pooled) give **0 hits**,
confirming the gcd filter is load-bearing. Conclusion: **per-`k` censuses
cannot discriminate the denominator — pooling across `k` is mandatory**,
which no existing census does (Phase 187 pools only the headline ratio:
`H_A=15, E_ord=14.943, E_φ=15.970` at `QMAX=100000`,
`research/phase187/computational/CENSUS_NOTES.md:143-145`).

**Why NEW.** `verify_power_residue.py` checks the identity for
`k∈{10,36,6,18}`, `p≤500`, `ℓ|d` — it never measures hit rates. Phase 169's
correction is at the averaged level `ℓ`, not the conditional per-`p` level
given `q|4^p-k`.

**Expected impact.** Medium–high. If `B(p) ≠ 1` systematically, SignedEquid
as stated has the wrong per-`p` weights and the corrected terminal master
(Phase 171) should use `B(p)/φ(d_p)`; if `B(p)=1` in pooled data at
`E_φ≥20` per stratum, that *supports* the current statement and redirects
effort. Either outcome changes what to prove.

**Effort:** M.

**Exact next step.** Extend `sector_stratify.py` to pool **all even
`|k|≤200`** (excluding `±2^i` controls separately) at `QMAX=10⁶` (~2.5 s/`k`
by the Phase-187 timing in `CENSUS_NOTES.md:246-268`, so ~15 min total with
BSGS shared per `k` only — note `a_q,d_q` depend on `k`, so budget ~1–2 h in
pure Python, or implement Pohlig–Hellman from `phase29_pools_selflog.py`
Hunt B first). Report per-stratum `(ω, ν, E_φ, E_ord)` for strata
`ℓ∈{3,5,7,11} × {ℓ|s, ℓ∤s}`, `a_p=1`, `s_p=1`, `d_p` buckets. **Publish no
claim for any stratum with `E_φ<20`.** Fit the three models by Poisson
log-likelihood.

---

## Idea 6 — HrAll failure is a degree-formula artifact, not a supply obstruction: bypass it

**Description.** The terminal master requires `HrAll k` (Phase 137:
`HrAll k ↔ valGcd k` is a power of two, `erdos-479-research/STATUS.md:231-233`;
Phase 109 excluded `k=108` for this reason). **NEW RUN**
(`research/breakthrough/extended_pair_census.py`, `QMAX=300000`, base-4 pairs):
HrAll-false `k` have normal pair supply —

| k | valGcd | H_A | E_φ | H/E_φ |
|---|--------|-----|-----|-------|
| 54 | 3 | 7 | 2.654 | 2.64 |
| 108 | 3 | 2 | 2.199 | 0.91 |
| 216 | 3 | 1 | 0.900 | 1.11 |
| 250 | 3 | 3 | 4.729 | 0.63 |
| -54 | 3 | 1 | 2.786 | 0.36 |

controls: `k=6` ratio 0.86, `k=10` 0.64, `k=-6` 0.48. Phase 47 agrees:
`k=54` and `k=-54` each have 19 nontrivial hits `≤24M`.

**Why NEW.** The record treats HrAll failure as exclusion from the batch
program (Phases 109–123) without ever measuring whether supply actually
drops. It does not (within these boxes).

**Expected impact.** Medium. If confirmed across `|k|≤300`, the covered set
for any future unconditional/conditional master should be defined by
*supply-side* conditions (Ideas 4–5), with HrAll-false `k` routed through the
odd-`pq` (base-2) or composite tracks instead of KMN `hr`. This also rescues
`k=108,216,250,-54,±2·3^{odd≥3},…` from automatic exclusion.

**Effort:** S (census) / M (architecture).

**Exact next step.** Joint scatter experiment: for all even `k`, `|k|≤300`,
compute (i) `valGcd k` / HrAll status (mirror in `delta_check.Gk_of`,
`research/phase75/computational/delta_check.py:438`), (ii) `H_A, E_φ` at
`QMAX=300000` (`extended_pair_census.py`, ~0.7 s/`k`), (iii) Phase-47 hit
count where available. Test correlation of `H/E_φ` with HrAll status.
Lean-side statement to draft afterwards: an odd-track (`base=2`) analogue of
the finite-side hypotheses for even `k` with HrAll false, reusing
`mem_A_of_sharpCompHit`-style criteria (Phase 37) — or simply record which
HrAll-false `k` the composite route (Idea 2) already supplies.

---

## Idea 7 — Odd-track `pq` sparsity for `k ∈ {3,25,33,-11,-21}`: real obstruction or `loglog` slowness? (with a Poisson health warning)

**Description.** **NEW RUN** (`extended_pair_census.py`, odd `pq` track):
at `QMAX=10⁶`, all odd `k` with `|k|≤49` give `H_A ∈ {0,…,5}` with
`E_φ ∈ [0.5,2.8]`; the **zero-hit set is exactly `{3,25,33,-11,-21}`**.
At `QMAX=10⁷`, `k=-11,-21,3` still have `H_A=0` (`E_φ≈1.75,2.19,1.92`).
Composite sweep (Idea 2) at `C≤20000, q≤10⁷` finds no nontrivial hit for
`-11,-21` at all, and exactly the known triple for `3`; but for `33` it finds
the triple `2463240427`. Controls behave normally (`k=-3`: 5 pq hits,
ratio 2.09; `k=-5`: 4, ratio 2.32; `k=35,-19,9`: ratios ≥1.2).

**Honest caveat (important).** With `E_φ≈1.7` per `k`, `P(0 hits)≈18%` per
`k`, so among 38 odd `k` one *expects* ~7 zero-hit `k` by Poisson variation
alone; 5 observed is not anomalous. The `QMAX=10⁷` zeros are pre-selected
(lower-tail) `k`, so they are not independent evidence either. **The anomaly
is a hypothesis, not a finding.** What *is* established: `pq` hits grow like
`loglog`, so brute force cannot reach verdict quality (`E_φ≥10` would need
astronomical `QMAX`) — the same ceiling that made Phases 125/130
INCONCLUSIVE (`research/phase130/computational/PHASE130_SIGNED_EQUID_EVIDENCE.md:90-94,211-216`).

**Why NEW.** Phase 187 ran odd `pq` only for `k∈{2,3,6,10,12,-2,-6,-10}`
(`census_pairs.py:45`); nobody ran the full odd range `|k|≤49` or separated
"expected zeros" from "structurally zero". A structural obstruction, if real,
would come from small-`ℓ` sector conditions (Idea 5 restricted to base 2):
for odd `k`, a `pq` hit forces `(2k/p)=(2k/q)=1` and, for each `ℓ|d_p`,
compatibility of `a_p mod ℓ` with `q` being a prime divisor of `2^p-k`.

**Expected impact.** Medium. Either outcome matters: (a) a character/sector
obstruction for specific odd `k` would prove the odd `pq` track is the wrong
shape for those `k` and triples/composites are *necessary* (as `k=3` already
suggests); (b) no obstruction + pooled ratios ≈1 would validate spending
analytic effort on the odd track for all odd `k` uniformly.

**Effort:** M.

**Exact next step.** Two-pronged, both cheap:
1. *Pool, don't cherry-pick:* rerun Idea 5's stratified census on the **odd**
   track for all odd `|k|≤99` at `QMAX=10⁶`, and report the full `H_A` vs
   `E_φ` distribution with a Poisson goodness-of-fit. Only `k` whose
   `p`-value survives multiplicity correction get investigated further.
2. *Sector obstruction test:* for `k ∈ {3,25,33,-11,-21}` vs controls
   `{-3,-5,35,-19}`, compute for each admissible `p≤10⁶` the forced residues
   `a_p mod ℓ` for `ℓ∈{3,5,7}` and check whether prime divisors
   `q | 2^p-k` (via q-major candidates) *ever* satisfy the reciprocal
   condition in a given `ℓ`-sector. A sector that is candidate-rich but
   hit-empty across all five sparse `k` (and hit-present in controls) is the
   obstruction signature.

---

## Idea 8 — `t`-band bias: Phase-11-style searches (`q=a_p+t·d_p`, `t≤40`) miss most large hits

**Description.** The spectrum probe searches bands `q=a_p+t·d_p`, `t≤40`
(`research/phase11/computational/phase11_spectrum_probe.py:49-50,242-274`).
**NEW RUN (from Phase-187 hits):** `t=(q-a_p)/d_p` for known `2pq` hits is
often ≫40: `k=6:(211,15667), t=149`; `k=10:(13,641), t=106`;
`k=-2:(311,79903), t≈515`; `k=12:(1259,14387), t=22` (small `t` also occurs).
Phase-29 Hunt B additionally counts self-log hits (`t=0`, `q=a_p` prime) at
`k∈{18,36,6,10}`, `p≤10⁶` (`phase29_pools_selflog.py:23-37`).

**Why NEW.** The `t≤40` cutoff was a search convenience; its cost (fraction
of hits missed) was never measured against the *candidate* `t`-distribution
(which is itself biased: candidates are prime divisors, `t` up to `QMAX/d_p`).

**Expected impact.** Low–medium. If hits are `t`-uniform relative to
candidates, band searches should be abandoned in favour of q-major (already
done in Phase 187 — this would retroactively quantify Phase-11's blindness,
like Phase 187 did for Phases 125/130). If hits *cluster* at small `t`, a
bounded-`t` parametric family (prime values of `a_p+t·d_p` dividing
`4^p-k`) might be attackable by Chebotarev in fixed cyclotomic fields —
a genuinely new angle.

**Effort:** S.

**Exact next step.** Rerun `census_pairs.py` logic with `t` recorded for every
candidate and hit (`k∈{6,10,12,-2,-6}`, `QMAX=10⁶`); compare distributions
(Kolmogorov–Smirnov-style table by `t` buckets `0,1–10,11–40,41–200,>200`,
normalised by `E_φ` per bucket). Also extract Hunt-B self-log counts from
`research/phase29/computational/phase29_pools_selflog.json` if present.

---

## Idea 9 — Revive Phase 48–52 adjoin chains with direct q-major tests (no factoring, no `L|p-1` filter)

**Description.** Phases 48–52 spent heavily on factoring `2^n-k` at stop
points (Pollard/ECM; cofactors up to 9492 bits; exactly 2 qualifying primes
from 360 ECM curves, `erdos-479-research/STATUS.md:649-652`) and on a
per-prime search to `10⁸` at 94 stop points finding 1 continuation
(`:667`). The adjoin filter used there (`L | q-1`-type conditions from
Phase-33 theory, `:675`) is *sufficient* for `n·q ∈ A(k)`; it was never
checked for *necessity* because testing `n·q` directly for all `q` seemed to
require factoring. The composite sweep removes that: precompute
`(a_q,d_q)` once per `k` (~90 s at `QMAX=10⁷`); a prime `q` can adjoin seed
`n₀` only if `n₀ ≡ a_q (mod d_q)` — a single modular reduction per `(n₀,q)` —
then test `n₀·q` directly. All seeds (Phase-47's 695 hits + Phase-49/52 stop
points + Idea-2 hits) can be swept against the same `(a_q,d_q)` table.

**Why NEW.** Direct-test adjoin over many seeds (`c ∉ A(k)` allowed, cf.
Idea 3's `c=91`) with shared q-major precomputation; the Phase-49 search was
stop-point-specific and filter-based.

**Expected impact.** Medium. Either it finds continuations the ECM campaign
missed (new witnesses, longer chains — the raw material any adjoin-based
infinitude proof needs), or it certifies *directly* (not via a sufficient
filter) that stop points are truly terminal in `q≤10⁷`, closing the
adjoin route computationally and redirecting effort to Ideas 2/4.

**Effort:** S (given Idea 2's code) / M (with Pohlig–Hellman speedup).

**Exact next step.** Extract the 94 Phase-49 stop points and the Phase-50/52
triples from `erdos-479-research/STATUS.md:660-670` and the phase49/50/52
reports; for each seed `n₀`, list all `q≤10⁷` with `n₀≡a_q (mod d_q)` and
direct-test `n₀·q`. Specifically retest the `k=-34` triple whose sequential
adjoins all failed at step 2 (`:663`) — direct tests of `n₀·q` for
`n₀ ∉ A(k)` products are not covered by that result.

---

## Idea 10 — Prime-power shapes (`r²q`, `r^e q`): the squarefree sector is blind to a real supply channel

**Description.** Phase 47 contains repeated-factor hits such as
`k=-27`: `7139=11²·59`, `500819=11²·4139`, `5942189=11²·49109`;
`k=-9`: `121=11²`, `432091=11²·3571`; `k=18`: `686=2·7³`, `1715=5·7³`.
Phase 37 already built the lifting machinery (`ord_{r²}(k)` vs `ord_r(k)`,
lift exponent `t`; adm-type prime squares with `t=0`,
`research/phase37/computational/phase37_sharp_probe.py:807-892`) but only
inside the `2pM` sharp packaging, where it found no supply (Idea 4).

**NEW RUN (count).** From `mine_witnesses.py`: 53/695 nontrivial Phase-47
hits have `Ω=3, ω=2` (i.e. a squared prime times a prime) and more with
higher powers — a channel the KMN sector sum (squarefree `m,n` only,
`Phase75Delta.lean:285-288`) structurally cannot see.

**Why NEW.** Nobody cross-tabulated *which* `(k,r)` have `r²q` hits against
the Phase-37 lifting invariant (`t=0` vs `t≥1`). If `r²q` abundance tracks
`t=0` (no lift), that is a predictive, checkable law; if it does not, the
lifting theory is irrelevant to actual supply.

**Expected impact.** Low–medium. Prime-power shapes alone will not prove
infinitude, but they may be the *easiest* shapes for sparse odd `k`
(Idea 7): e.g. test whether `-11,-21` have `r²q` or `r³q` hits in boxes where
`pq` and generic composite sweeps found none beyond the prime itself.

**Effort:** S.

**Exact next step.** From Phase-47 + Idea-2 outputs, list all hits with a
repeated prime factor; for each `(k,r)` compute `ord_r(2)`, `ord_{r²}(2)`,
`ord_{r³}(2)` lift exponents; scatter hit-count vs lift. Then run a targeted
composite sweep restricted to `c=r^e` (`r≤10⁵`, `e=2,3`) for `k=-11,-21,25`
at `QMAX=10⁷`.

---

## Idea 11 — Bitmask-`decide` enumeration for finite Δ checks (proof-engineering transfer from the unrelated Conjecture-84 file; low priority)

**Description.** `ProofGen/Conjecture84Rad5Ecc6.lean:42-62` proves
bitmask/count lemmas by `decide` over all functions `Fin 9 → Bool`
(`bit9_mkMask9_pub`, `count9_mkMask9_pub`). The analogous finite object here
is `deltaSumOver k P` over `P=primeSetUpTo yB`: a sum over `4^{|P|}` states.
Existing per-`k` Δ proofs (Phases 76/140/145/147) hand-build 16-term
`arithC` tables; wall1 L03 proposes generalizing the `{2,3}` lemma to
arbitrary prime sets `P ⊇` prime divisors of `k`.

**Why NEW (weakly).** A generic bitmask formulation could make L03's lemma
apply to *computed* prime sets in one `decide`-checked enumeration — but
kernel `Nat.pow` numeral caps (~`2²¹` bytes, `ProofGen/Erdos479/AGENTS.md`:
Lean pitfalls) and rational-sum size make this dubious beyond tiny `P`, and
Idea 1 shows Δ positivity is *false* in general, so automation would mostly
certify zeros/negatives efficiently. Honest labelling: this is a
proof-engineering pattern transfer, not a mathematical one; the
Conjecture-84 file itself is graph theory and is **not** to be touched.

**Expected impact.** Low. Included for completeness because the file was in
scope; do it only if L03 is attempted anyway.

**Effort:** M. **Exact next step.** Prototype in Python first (mirror already
exists): for `P` = primes `≤13` (`4^6=4096` states), generate the
`d2arith` state table as a `Bool`-mask function and check kernel `decide`
feasibility on one small case (`k=6`) in a scratch Lean file — abandon if
numerals blow up, as the AGENTS pitfalls predict.

---

## Best three

1. **Idea 1 (Δ≡0 family `-4t⁴`).** The only *refutation-grade* new result:
   a named infinite family (including HrAll-true `-324,-2500`) where the
   sector/Δ route provably cannot work. Prevents a wasted phase, forces the
   architecture to split by quartic/square class, and the same hits that
   the sector misses are supplied by Ideas 2–4. Cheapest to formalize
   (`deltaSumOver = 0` by the `{1,4,8}`-disc case analysis).

2. **Idea 2 (composite-seed q-major census).** The highest-leverage *tool*:
   one enumeration subsumes pairs/triples/squares/odd shapes, needs no
   factoring, reaches `n∼10¹¹`, already recovered the `k=3` solution and
   found a new `k=33` hit at `2.46·10⁹`. It generates the data for Ideas
   3–7,9,10 and works exactly where the current architecture is blind
   (odd `k`, Δ=0 `k`, HrAll-false `k`, sparse `k`).

3. **Idea 4 (multi-prime `log X` supply vs pair `(loglog X)²`).**
   The highest-leverage *direction*: Phase-47 shape counts (only 15/99
   large hits are `2pq`) plus Phase-36's zero sharp-compound counts say the
   packaged pair route is counting a minority, slowly-diverging supply.
   Quantifying the composite growth curve per-`k` (Idea 2's output) either
   reveals the extra logarithm that makes an analytic proof feasible, or
   falsifies the legacy heuristic cheaply. Ideas 5–7 are the diagnostics
   that tell you *which* main term to prove once the shape is chosen;
   Idea 3's super-seeds are the most promising finitary mechanism inside
   the composite picture.

---

## Files produced by this run (all under `research/breakthrough/`)

- `mine_witnesses.py`, `shape_counts.py`, `cofactor_groups.py` — Phase-47/187 data mining behind Ideas 3,4,8,10.
- `composite_seed_sweep.py` + `composite_seed_results*.json`, `composite_seed_deep.json`, `composite_delta0.json` — Idea 2/7/3 runs quoted above.
- `extended_pair_census.py` + `extended_pair_results*.json`, `extended_pair_deep_odd.json`, `extended_pair_odd_all49.json`, `extended_pair_delta0.json` — Ideas 1,6,7 runs.
- `delta_sweep.py`, `delta_sweep_results.json`, `delta_zero_check.py` — Idea 1 (`|k|≤3000` sweep; currently the JSON holds the full 6000-row table).
- `sector_stratify.py`, `sector_stratify_results.json` — Idea 5 pilot.
- `read_old_probes.py` — Phase-36/37 summary extraction for Idea 4.

No Lean files were edited; no `lake build` was run (this note makes no
proof claim). All numerical claims above are reproducible from the scripts
listed, with the stated bounds, and are labelled evidence throughout.
