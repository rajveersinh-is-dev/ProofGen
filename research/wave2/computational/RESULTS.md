# Wave2 computational results (COMPUTATION lens)

EVIDENCE ONLY. Nothing here proves a Lean statement or any case of Erd?s 479.
All scripts and JSON outputs are in this directory; every number is reproducible
with the command listed. No Lean file was edited and no lake build was run.

## 1. Erdos 479 census extension to N = 2e8 (VERIFIED FACT, recomputed)

Script: `census_extend.py` (based on research/wave1/census_allk.py)
Command: `uv run --no-project python research/wave2/computational/census_extend.py`
Exit 0, runtime 253.3 s. Bounds: all n <= 2e8 scanned exhaustively, all
|k| <= 1e5, exact integer arithmetic. Output `census_allk_n2e8.json`.

- Checkpoints n = 1e6, 1e7, 1e8 reproduce the wave1 census exactly
  (total hit records and max count), so the code path is validated.
- Total hit records 39,102,344 at 2e8 (21,982,958 at 1e8, 5,240,340 at 1e7).
- Mean hits per k 195.5; excluding the 18 positive powers 2^i: 17.594,
  versus log X = 19.114 (ratio 0.920; was 0.949 at 1e7, 0.926 at 1e8).
- Max count 11,081,750 at k = 2 (5,763,520 at 1e8).
- #{k : H(k) >= 1000} = 16 at 2e8, exactly 2^1..2^16 (the 40x gap persists).
- k = 3 has still only n = 1 up to 2e8; k = 1 only n = 1; k = 33 only {1, 31};
  k = -1 has 133 hits; k = 6 has {1, 2, 10669, 6611474}; k = 10 has 6 hits.
- No k in the window shows a qualitatively different shape at 2e8 vs 1e8.

## 2. PPowHyp219 census for |k| <= 1000, p <= 5000 (EVIDENCE)

Script: `ppow_census_wave2.py`
Command: `uv run --no-project python research/wave2/computational/ppow_census_wave2.py`
Exit 0. Bounds: all primes p <= 5000 (668 odd primes), |k| <= 1000.
Output `ppow_census_wave2.json`.

- Exact method: remove every prime factor q <= p from |4^p - k| by residue
  sieving; leftover 1 <=> maxPrimeFac <= p (FAIL), leftover > 1 <=> a prime
  factor > p exists (PASS). No factoring is needed.
- 122 k have a fail, 127 fails total, ALL at p in {3, 5, 7}
  (59 at 3, 57 at 5, 11 at 7). No admissible p >= 11 fails.
- Extends the Phase 229 sympy census from |k| <= 90 to |k| <= 1000 with the
  same max fail p = 7.
- Validation: for |k| <= 90 the fail sets agree with Phase 229 except k = 64,
  where 4^3 = 64: Phase 229 records p = 3 as a fail via maxPrimeFac 0 = 0,
  while PPowHyp219's divisor form holds vacuously at 4^p - k = 0; recorded
  under "zeros" here.
- The proved families k = 0, +-2^i, +-4^a show no fail at p >= 11; many k
  outside those families also pass on the whole tested range.

## 3. Kummer orbit statistics, exact (EVIDENCE)

Script: `kummer_orbit_wave2.py`
Command: `uv run --no-project python research/wave2/computational/kummer_orbit_wave2.py`
Exit 0. Bounds: X <= 3e5, l prime <= 23, a in {4, 6}, E = empty exception set.
Output `kummer_orbit_wave2.json`. Model z_p = zeta_{2l}^{dlog_{g0(p)}(a)}
satisfying the three defining properties of powResidueVal169.

- Twist invariance: 720 exact tests over every unit u mod 2l, 0 failures
  for chiSq221, orbitPearson235 and its normalisation; Parseval identity
  and within-orbit nonnegativity also clean.
- Labelled chiSq/N grows with N at fixed l: l = 3, a = 4: 151.8, 370.7,
  1097.3, 2978.5 for N = 611, 1610, 4784, 12970; a = 6: 3.74, 10.0, 22.9,
  57.2. So labelled chiSq = Theta(N^2).
- Normalised orbit Pearson is O(1) in X for a = 6 (e.g. l = 3: 0.002 -> 0.000;
  l = 13: 0.054 -> 0.000), while for a = 4 it is exactly ~1 per prime
  (orbitNorm = N + O(1)) because 4 is a square: all mass sits on mu_l, so the
  order-2 and order-2l orbits are empty against nonzero expectation. The
  DISC_3 "orbit aggregate stays O(1)" claim is therefore true for a = 6 on
  mu_{2l}, and needs the mu_l orbit picture for a = 4.
- The unnormalised orbitPearson235 (Phase 235 Tier B object) grows linearly in
  N for every tested family (a = 6, l = 3: 195 -> 2545): without division by the
  expectation it is Theta(N) even under randomness. Only the normalised
  aggregate is O(1). The within-orbit part carries essentially all growth.

## 4. eta lower-bound screen on 3/4 < |t| < 2 (HEURISTIC)

Script: `eta_band_screen.py`
Command: `uv run --with mpmath python research/wave2/computational/eta_band_screen.py`
Exit 0. Bounds: sigma in [1/2, 1], t in [3/4, 2], cells 1/16 x 1/32, 3x3 interior
samples per cell, mpmath.iv at 40 dps, alternating series K = 256 with tail
(K+1)^(-sigma) folded in. Output `eta_band_screen.json`.
NOT a Lean certificate: mpmath.iv is not formally verified and ln(i+1) are
rounded constants.

- Every sampled cell has |eta| >= 0.5887 (global min at sigma = 1/2,
  t in [0.906, 0.938]); on sigma >= 3/4 the min is 0.6746.
- So every box in the band is a comfortable positive; the currently certified
  bounds (1/10 in Phase 218D, 1/250 in Phase 232) are far from tight.
