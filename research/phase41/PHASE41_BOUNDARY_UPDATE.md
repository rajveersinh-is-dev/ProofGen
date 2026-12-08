# Phase 41 — Boundary Update: Phases 31–40 (Routes 17–26)

**Survey update (S2).** Appendix to `research/phase30/PHASE30_BOUNDARY_MAP.md`
(routes 1–16, Phases ≤30): ten routes from Phases 31–40 with Lean module,
exact status, obstruction, hypothesis. Erdős 479 remains **OPEN**; every
"complete chain" is conditional on §11. No Lean edited. Names verified by
grep in `ProofGen/Erdos479/*.lean`; evidence in
`research/phaseXX/PHASEXX_FINAL_REPORT.md` + `*_RECURSION_LEDGER.md`
(per-phase `lake build` exit 0, standard axioms, is that phase's record).

Notation: Phase 30 §0.1 stands. Add: dyadic blocks `B_j`; moving split at
`X/4`; index `j_p=(p−1)/d_p`; `ω'_p`, `ν^{all}_p`, `m_p=2^{ω'_p}/φ_p`
(Phase 38). Labels: PROVED-LEAN conditional chain / equivalence,
HEURISTIC-FALSE, COMPUTED-EMPTY in box, BLOCKED, OPEN hypothesis.

| Route | Phase/module | Hypothesis | Status |
|---|---|---|---|
| 17 Dyadic uniformity | 31 `Phase31Dyadic.lean` | `UniDyadicHypFour/Two` | Chain proved; rate HEURISTIC-FALSE |
| 18 Moving-threshold top | 32 `Phase32TopBlock.lean` | `TopBlockHyp*`, `SmallMovingBoundHyp*` | Chain proved; CS HEURISTIC-FALSE |
| 19 Adjoin iteration | 33 `Phase33Adjoin.lean` | `AdjoinableHyp/AboveHyp` | Chain proved; step 1 COMPUTED-EMPTY |
| 20 Top-character Chebotarev | 34 `Phase34TopChar.lean` | `UTCHypFour/Two` | ≡TopBlock PROVED; BLOCKED every θ |
| 21 `t_p=1` regime | 35 `Phase35TopT1.lean` | `UTCHyp1Four/Two` | ≡UTCHyp PROVED; CS dead |
| 22 Carmichael composite | 36 `Phase36Comp.lean` | `CompSupplyHypFour` | Chain proved; COMPUTED-EMPTY 0/6716 |
| 23 Sharp composite | 37 `Phase37Sharp.lean` | `SharpCompSupplyHypFour` | Chain proved; COMPUTED-EMPTY 0/6716 |
| 24 Divisor equidistribution | 38 `Phase38DivEquid.lean` | `DivEquidHypFour` | Hits-only proved; HT-AD-strength OPEN |
| 25 Density ⟹ divergence | 39 `Phase39Density.lean` | `DensityHypFour` | Chain proved; GRH-plausible OPEN |
| 26 `j=2` sector | 40 `Phase40Sector.lean` | `SectorDensityHypFour` | Chain proved; GRH mid-ℓ only OPEN |

## 1. Route 17 — Dyadic uniformity (Phase 31)

| Claim | Lean | Status |
|---|---|---|
| Per-block `o(Main)` free; uniform rate ⟹ HT-AD | `nuSumFour_sub_mainFour_eq_sum_dyadic:80`; `exactOrdHypFour_of_tendsto_mainFour:129`; `UniDyadicHypFour:218`; `HTADFour_of_UniDyadicHyp:231` (`Phase31Dyadic.lean`) | Chain PROVED-LEAN; rate HEURISTIC-FALSE |

**Obstruction.** Split over `≤log₂X+2` blocks and fixed-`d` finiteness
(`p∣4^d−1⇒p≤4^d`, eventually constant) are proved, but `UniDyadicHyp`
(uniform `‖B_j‖·(log₂X+2)≤ε·Main ∀j`) fails in every regime: fixed-`j`
blocks `→C_j≠0` (computed `−1/2,−3/4`) vs `ε·M*`; intermediate/top
blocks fluctuate `Θ(1)` vs `ε·Θ(1)` at `Main≍log X`. Truncated
`max|B_j|/Main_Q=0.145/0.468/0.154` (`k=36/18/10`), `Σ|B_j|/Main_Q≤1.88`
not `→0` (ν frozen artefact). Per-block `o(Main)` plausible.
**Hypothesis `UniDyadicHypFour/Two`: OPEN, strictly stronger than HT-AD.**

## 2. Route 18 — Moving-threshold top block (Phase 32)

| Claim | Lean | Status |
|---|---|---|
| CS handles small part; top+small ⟹ HT-AD | `smallMovingSum*_sq_le`; `SmallMovingBoundHypFour:123`; `TopBlockHypFour:201`; `HTAD*_of_top_small:210` (`Phase32TopBlock.lean`) | Chain PROVED-LEAN; CS HEURISTIC-FALSE |

**Obstruction.** (i) CS misses by `~10⁶`: diagonal `pairs≥ω` gives
`card_small∈[11614,19399]` (`k=36,X=10⁶`), `C_lb=8.48×10⁷` vs
`Main_Q²≈27` (ratio `3.1×10⁶`); rescue needs `Main≥9208` (`1769×`).
Even ideal CS overshoots `84–91×` at `10⁷`. `small=o` plausible via
cancellation, unprovable by CS. (ii) Top forces `t_p=1`
(`d_p=(p−1)/2`): `35–41%` of count, only `2.2–3.7%` μ-mass; heuristically
true (`√MainMu_top/MainMu≈0.04`) but singleton fibres (`e_q>X`), BLOCKED.
Logic: `(small∧top)⟺(HT-AD∧small)⟺(HT-AD∧top)`.
**Hypotheses: `TopBlockHyp*` OPEN/BLOCKED; `SmallMovingBoundHyp*` OPEN,
HEURISTIC-FALSE as CS form.**

## 3. Route 19 — Adjoin iteration (Phase 33)

| Claim | Lean | Status |
|---|---|---|
| Seed + adjoinability ⟹ infinite, no analysis | `AdjoinableHyp:39`; `AdjoinableAboveHyp:44`; `solutionSet_infinite_of_adjoinableHyp:76` (`Phase33Adjoin.lean`) | Chain PROVED-LEAN; step 1 COMPUTED-EMPTY |

**Obstruction.** **Every chain length 0**: `12/12` seeds in `A(k)`,
step 1 at `p≤10⁷` finds 49 prime divisors of `2^n−k`, 25 divide `n`,
47 fail `k^p≡k (mod n)`, only 2 pass (both `p=5=n`, excluded). Exact
criterion `k^p≡k⟺ord_{oddPart n}(k)∣p−1` (50k triples verified);
`D_n=7,287,800` at `(27,174934013)`. Global `AdjoinableHyp` **false**
for `36,6,−3,27`; `AboveHyp` provable only in solved `±2^m` Bang
classes, heuristic-false conditional on infinitude
(`E≈ω(2^n−k)/φ(D_n)→0`). (`k=27` seed-5 premise repaired to
`174934013`.) Interval rescue BLOCKED (error/main `→∞ ∀θ`).
**Hypotheses: global REFUTED (tested k); `AboveHyp` OPEN/heuristic-false.**

## 4. Route 20 — Top-character `UTCHyp` (Phase 34)

| Claim | Lean | Status |
|---|---|---|
| Uniform Chebotarev supplies top block | `TopCharSumFour:84`; `UTCHypFour:116`; `TopBlockHypFour_of_UTCHypFour:126` (`Phase34TopChar.lean`) | Equivalence PROVED-LEAN; route BLOCKED every θ |

**Obstruction.** `t_p=1` + cast identity proved; `UTCHyp⟺TopBlockHyp`
proved, zero weakening. Chebotarev in `L_ℓ=ℚ(ζ_{2ℓ},4^{1/ℓ})`
(degree `ℓ(ℓ−1)`): error/main `≍X^{2θ−1/2}(logX)²` optimistic
(`X^{3θ−1/2}` realistic) at `ℓ=X^θ` — needs `θ<1/4` (`<1/6` realistic),
tail needs `θ>1/2`: **no window**. Top needs `ℓ` to `X/2`: ratio
`≍X^{3/2}`, summed error `≍X^{5/2}≫X/logX` (`≈1.9×10⁹` at `10⁶`).
**Hypothesis `UTCHypFour/Two`: OPEN, proved-equivalent to `TopBlockHyp`.**

## 5. Route 21 — `t_p=1` form `UTCHyp1` (Phase 35)

| Claim | Lean | Status |
|---|---|---|
| `t_p=1`-filtered sum is weaker input | `filter_top_eq_t1Four:35`; `UTCHyp1Four:83`; `UTCHypFour_of_UTCHyp1Four:93`; `UTCHyp1Four_iff_UTCHypFour:174` (`Phase35TopT1.lean`) | Equivalence PROVED-LEAN; CS dead |

**Obstruction.** Filter `{2·ord=p−1∧X<4·ord}` exact (0 mismatches
brute-force) but `UTCHyp1⟺UTCHyp⟺TopBlockHyp` proved — no weakening.
Top CS: `√(N_top·Σpairs_top)/Main_Q=1443/1514/1518` (`k=36/18/10`
corner), growing, `≥6` at `X=10³`; rescue needs
`Main_true≥7513/2250/2871` (`~10³×`). Kills strategy, not hypothesis.
Chebotarev still BLOCKED at `θ=1` (`θ<1/6` vs `θ>1/2`).
**Hypothesis `UTCHyp1Four/Two`: OPEN, proved-equivalent.**

## 6. Route 22 — Carmichael composite supply (Phase 36)

| Claim | Lean | Status |
|---|---|---|
| Composite Korselt hits supply `A k` | `mem_A_of_compHit`; `CompSupplyHypFour:62`; `solutionSet_infinite_of_CompSupplyHypFour:67` (`Phase36Comp.lean`) | Chain PROVED-LEAN; COMPUTED-EMPTY |

**Obstruction.** `ν^comp_Q≡0` (`X≤10⁶,Q≤10⁷`, `k=36/18/10/6`): **0/6716**
squarefree subsets Carmichael (1113 size `≥3`; 6 mod-only vs `≈7.5`
heuristic) — Korselt `r−1∣M−1` binding (size-2 impossible; novelty is
`|supp M|≥3`). `0` new `p` beyond 5 prime hits. Heuristic
`Σν^comp~C_kS(X)~loglogX≪Main~logX`; probe `p≤500`: `0/389`
sharp-compound. Paley–Zygmund = HT-AD-strength moments.
**Hypothesis `CompSupplyHypFour`: OPEN (divisor-equidistribution strength).**

## 7. Route 23 — Sharp composite supply (Phase 37)

| Claim | Lean | Status |
|---|---|---|
| Exact ord-Korselt filter allows hits Carmichael missed | `SharpCompSupplyHypFour:68`; `sharpCompSupplyHypFour_of_compSupplyHypFour:73`; `solutionSet_infinite_of_SharpCompSupplyHypFour:82` (`Phase37Sharp.lean`) | Chain PROVED-LEAN; COMPUTED-EMPTY |

**Obstruction.** Relaxation exact (`CompositeSharp⟺ord_{r^e}(k)∣M−1`;
`Carmichael⊆sharp` proved) yet **0/6716** satisfy even sharpness in
same box (6 mod-only, 0 new `p`) — bottleneck upstream of mod filter.
Dual pools `f≤600`: `C_k^{(600)}=0 ∀k` (all sharp subsets
CRT-incompatible); random-compat `C₃₆~10⁻²`, `C₁₈,C₆~10⁻³`,
`C₁₀≪10⁻³` possibly 0; expected `≲0.03` by `10⁶`. (Small-box hits
exist outside box, e.g. `k=34,p=5,M=33` — box-relative only.)
**Hypothesis `SharpCompSupplyHypFour`: OPEN, HT-AD-strength (M1),
strictly weaker than `CompSupplyHypFour`.**

## 8. Route 24 — Divisor equidistribution (Phase 38)

| Claim | Lean | Status |
|---|---|---|
| Divisor hits i.o. via signed equidistribution | `DivEquidHypFour:59`; `tendsto_divMainFour_of_eventually_omega:98`; `…_of_tendsto_sumInvPrime:216`; `exists_gt_of_DivEquid:184` (`Phase38DivEquid.lean`) | Derivation PROVED-LEAN (hits only) |

**Obstruction.** `divMain→∞` from `Σ1/p` **alone** proved
(`2^{ω'}≥1`); `DivEquidHyp⇒ν^{all}_p>0` i.o. proved — but yields **no
`A(k)` element** (hits `M=1`/even/non-sharp; sharp fraction
`≈C_k/2^{ω'}→0`; census `p≤500`: `Σν^{all}=39`, 8 values `>0` sharp 0).
Theory (`PHASE38_DIVEQUID_THEORY.md`): exact
`ν^{all}=2^{ω'}/φ+φ⁻¹Σ_{χ≠1}χ(a⁻¹)∏(1+χ(q))`; **RMS²≈m_p not
m_p+m_p²**; `ω'~log p⇒Σm_p` polynomial (`≫(logX)³`). No applicable
theorem (sieve/BV/GRH/Chebotarev/Erdős–Kac structurally inapplicable —
modulus tied to `p`). Census `Σν/ΣE=0.833` pooled.
**Hypothesis `DivEquidHypFour`: OPEN, HT-AD-strength, independent.**

## 9. Route 25 — Density ⟹ divergence (Phase 39)

| Claim | Lean | Status |
|---|---|---|
| Positive lower density ⟹ `Σ1/p=∞`, no AP uniformity | `DensityHypFour:33`; `tendsto_sumInvPrimeFour_of_DensityHyp:113` (`Phase39Density.lean`) | Chain PROVED-LEAN; hypothesis OPEN |

**Obstruction.** Blocks `R>16/c` + PNT bounds proved. Hypothesis is
GRH-strength: **fixed-`d` sectors finite** (`p∣Φ_d(4)`, `δ_{k,d}=0∀d`)
— mass lives at bounded **index** `j=(p−1)/d` (`j=2`:75–89%). Hooley
fixed-index + GRH-Chebotarev plausible; unconditional tail OPEN.
`δ̂_k=0.455/0.216/0.228/0.228/0.228` vs empirical
`0.398/0.195/0.218/0.222/0.216` (`10⁶`, stable `±0.0027`); witness
`c=1/10`. **Hypothesis `DensityHypFour`: OPEN (GRH-conditional plausible).**

## 10. Route 26 — `j=2` sector density (Phase 40)

| Claim | Lean | Status |
|---|---|---|
| Sector density ⟹ Density ⟹ divergence | `sectorTwoFour:36`; `SectorDensityHypFour:48`; `DensityHypFour_of_SectorDensityHypFour:70`; `tendsto_sumInvPrimeFour_of_SectorDensityHypFour:78` (`Phase40Sector.lean`) | Chain PROVED-LEAN; GRH mid-ℓ only |

**Obstruction.** Model `δ̂_{k,2}=0.340/0.147/0.188/0.198/0.184` matches
empirical `≤0.3%`; exact census to `10⁷` ratio `≥0.147`. **GRH needed
at one step**: `ℓ≤y₀` + `ℓ>√X logX` unconditional; intermediate
`y₀<ℓ≲√X logX` needs averaged `≪π(X)/ℓ²` Chebotarev for `K_ℓ`
(deg `≍ℓ³`) to `ℓ≍√X` (BT only `≪π/ℓ`; LO only `ℓ≤(logX)^c`).
Double Möbius required (single sum overcounts; `k=36,p=5`).
Mathlib Chebotarev **absent** (0 hits v4.36.0).
**Hypothesis `SectorDensityHypFour`: OPEN, strictly stronger a priori.**

## 11. Updated frontier + closing summary table

Phases 31–40 proved no open input; newly dead strategies: uniform
dyadic rate, CS (small/top), uniform Chebotarev every θ, global
adjoinability. §17.2 divergence now encapsulated by `DensityHyp`/
`SectorDensityHyp` (proved derivations, GRH-open hypotheses). HT-AD
gained proved-equivalent refinements only. Composite/sharp/divisor
channels landed at HT-AD-strength (routes 22–24).

| Hypothesis | Buys (proved) | Status / relation |
|---|---|---|
| `AbcConjecture`/`AbcPow10` (`Phase20AbcBridge:41`; `Phase19ABC:40`) | Eventual `ω₄≥1` only | Independent OPEN; `AbcPow10` is consumed form |
| `Σ_{P_k}1/p→∞` (shape, both tracks) | `+ω≥1⇒Main→∞` | OPEN Chebotarev-strength; independent |
| `DensityHypFour` (`Phase39Density:33`) | `⇒Σ1/p→∞`; `⇒divMain→∞` | OPEN GRH-plausible; encapsulates row above |
| `SectorDensityHypFour` (`Phase40Sector:48`) | `⇒Density` (same c) `⇒Σ1/p` | OPEN; GRH mid-ℓ only; strictly stronger a priori |
| Eventual `ω₂≥1` (shape) | `+`divergence`⇒Main₂→∞` | OPEN general k; proved only Bang `±2^m` (solved) |
| `HTAD*≡AvgChar≡MVHyp≡QSHyp` | `+Main→∞⇒Infinite` (weakest rung) | OPEN; **proved-equivalent** (Lean ↔) |
| `TopBlockHyp*`+`SmallMovingBoundHyp*` (`Phase32:201,123`) | Jointly `⇒HT-AD` | OPEN; jointly ≡ (paper logic); CS form false |
| `UTCHyp*≡UTCHyp1*` (`Phase34:116`; `Phase35:83`) | `⇒TopBlockHyp` | OPEN; **proved-equivalent** to TopBlock/each other |
| `UniDyadicHyp*` (`Phase31:218`) | `⇒HT-AD` | OPEN heuristic-false; strictly stronger |
| `BMRespHyp(M≥3)` (`Phase28:42`) | `⇒HT-AD` | OPEN generic-(k,M) only; strictly stronger; M=1≡HT-AD |
| `DivEquidHypFour` (`Phase38:59`) | `⇒`divisor hits i.o., **not** Infinite | OPEN HT-AD-strength; **independent** |
| `SharpCompSupplyHypFour` (`Phase37:68`) | `⇒Infinite` directly | OPEN; 0/6716, `C_k=0`; implied by Comp row |
| `CompSupplyHypFour` (`Phase36:62`) | `⇒Sharp⇒Infinite` | OPEN; 0/6716 Korselt; strictly stronger than Sharp |

**Equivalent vs independent:** proved `↔`: HT-AD class, `BMResp(1)`,
`UTCHyp1↔UTCHyp↔TopBlock` (mod small-part conjunct). Proved `⇒` only:
`UniDyadic⇒HT-AD`, `BMResp(≥2)⇒HT-AD`, `Sector⇒Density⇒Σ1/p`,
`Comp⇒Sharp`, `abc⇒AbcPow10⇒ω₄≥1`. Independent: abc, divergence/
density/sector, eventual `ω₂`, HT-AD class, `DivEquidHyp`,
`SharpCompSupplyHyp`. Each chain still needs divergence +
cancellation/supply + non-smoothness; no row discharges another.

## Appendix. Provenance

| Phase | Durable content |
|---|---|
| 31 | Partition+per-d proved; uniform rate false (§1) |
| 32 | Moving split proved; CS dead 3.1×10⁶, top blocked (§2) |
| 33 | Adjoin proved; chains 0, `k^p` obstruction (§3) |
| 34 | `UTCHyp≡TopBlock`; Chebotarev no-window (§4) |
| 35 | `UTCHyp1≡UTCHyp`; top CS 1443/1514/1518 (§5) |
| 36 | Composite proved; 0/6716 Korselt (§6) |
| 37 | Sharp proved; 0/6716, `C_k^{(600)}=0` (§7) |
| 38 | `divMain` from `Σ1/p`; `RMS²≈m_p`, no theorem (§8) |
| 39 | `Density⇒Σ1/p` (`R>16/c`); fixed-d finite (§9) |
| 40 | `Sector⇒Density`; GRH mid-ℓ, no Mathlib Chebotarev (§10) |

**Not proved here:** Erdős 479 any k; any §11 hypothesis; falsity
for actual data of `UniDyadicHyp`/`TopBlockHyp`/`DivEquidHyp`/
`AboveHyp`/composite supply beyond boxes; any `↔` among independent
rows; `A(k)` infinitude from unsharp divisor hits.
