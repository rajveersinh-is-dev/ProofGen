# Phase 37 — Self-Recursion Ledger

Labels: [PROVED-LEAN | OPEN].

## Step R1 — Sharp relaxation formalization

[PROVED-LEAN] sharpCompHitDivsFour (CompositeSharp filter, no Squarefree),
mem_A_of_sharpCompHit via composite_spectrum_mem_A, subset Carmichael⊆sharp
via compositeSharp_of_squarefree_carmichael, infinitude chain.
Exact criterion (S2 Phase 36): squarefree sharp ⟺ ord-Korselt ord_r(k)∣M−1;
2-prime sharp allowed (Carmichael impossible for 2 primes).

## Step R2 — Sharp census (S1, pending)

ν^sharp counts incl. 2-prime M vs Carmichael-zero baseline; integrated on landing.

## Step R3 — Sharp theory (S2, pending)

Equivalence proof details, heuristic density C_k, Paley–Zygmund status.

## Step R4 — Red team (S3, pending)

Formalization audit (decidability, edge cases).

## Step R5 — Formalization red team (S3)

[CONFIRMED] Plan matches committed file verbatim; scratch replica +
in-place compile exit 0, standard axioms. Traps documented: Classical
decidability load-bearing (file-local), filter conjunct order shifts,
CompositeSharp p 1 vacuous (excluded by 1<M), k=4^p edge ∅ compiled.
Terminology: primes are sharp — "composite" overstates; new content is
|supp M|≥2. Independent small census: 7 sharp-only hits (e.g. k=34,p=5,
M=33) among 59 sharp hits, all verified.

## Step R6 — Sharp census (S1)

[COMPUTED truncated] ν^sharp,comp ≡ 0 in box (X≤10⁶,Q≤10⁷): 0/6716 subsets
sharp (bottleneck upstream of mod filter); Carmichael→sharp relaxation
changed nothing at matched truncation. S3's small-box sharp-only hits
(k=34,p=5,M=33) are outside the census k-set/box (small p, tiny moduli).

## Step R7 — Sharp theory (S2)

Prime-power equivalence [PROVED paper]: sharp ⟺ ord_{r^e}(k)∣M−1 ∀r^e‖M;
e≥2 needs no-lifting (counterexample k=34,p=5,M=9). Dual pools f≤600:
C_k^{(600)}=0 all target k (CRT-incompatible); random-compat
C₃₆~10⁻², C₁₈,C₆~10⁻³, C₁₀≪10⁻³ possibly 0. Paley–Zygmund moments =
HT-AD-strength. Sharp supply blocked heuristically at all feasible X.

## Fixpoint

Sharp (exact) composite filter formalized with complete chain; hypothesis
open at divisor-equidistribution strength. No G1–G4 milestone claimed.
