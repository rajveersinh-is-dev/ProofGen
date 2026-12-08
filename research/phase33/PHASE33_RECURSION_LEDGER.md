# Phase 33 — Self-Recursion Ledger

Labels: [PROVED-LEAN | COMPUTED | CONDITIONAL | OPEN].

## Step R1 — Adjoin iteration formalization

[PROVED-LEAN] Iteration steps + infinitude from one seed + adjoinability
(global and eventual forms, both via adjoin_prime_of_dvd). The k^p≡k (mod n)
condition is the entire content; nested-order criterion (Phase 15) is a
sufficient packaging of it.

## Step R2 — Chain computation (S1)

[COMPUTED] 12/12 seeds verified in A(k); **every chain length 0** at step 1:
49 prime divisors ≤10⁷ of values 2^n−k across seeds; 25 divide n;
47 fail k^p≡k (mod n); only 2 pass congruence (p=5=n cases, excluded).
All p∤n divisors fail congruence. Adjoin iteration cannot take its first
step from any known seed within searched range.

## Step R3 — Theory audit (S2)

Exact criterion `k^p≡k ⟺ ord_{oddPart n}(k)|p−1` (CRT formula verified
50k triples); nested-order strictly stronger. Obstructions:
(S) support-closed (2^n−k all prime factors |n; e.g. (27,5): 2^5−27=5);
(O) order-blocked (D_n huge, e.g. 7,287,800 at (27,174934013) — explains
S1 universal failure). Global AdjoinableHyp FALSE for 36,6,−3,27.
AboveHyp provable only ±2^m Bang classes (solved k anyway); for
36/6/−3/27 open beyond dead witnesses, heuristic-false conditional on
infinitude (E≈ω(2^n−k)/φ(D_n)→0). k=27 corollary repaired (B=5 false).

## Step R4 — Interval character-sum red team (S3)

[BLOCKED by effective-Chebotarev uniformity] Per-(d,q) fibres expected
size ≪1 (0/1); per-(d,a,q) subsectors divide fixed gcd(Φ_d(4),4^a−k)
(finite per (d,a)). GRH-Chebotarev error ≪√X·(logΔ+n_L logX), n_L≳φ(d),
vs sector main terms ≪1: error/main→∞ for every θ>0. INT-CHEB signed
hypothesis = HT-AD restated (5th repackaging). Lean bookkeeping pieces
scratch-confirmed, no analytic content.

## Fixpoint

Outside-HD′ adjoin mechanism formalized and computationally refuted at
step 1 for all known seeds. No G1–G4 milestone claimed.
