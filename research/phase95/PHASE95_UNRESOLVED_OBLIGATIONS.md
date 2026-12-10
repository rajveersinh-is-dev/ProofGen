# Phase 95 — Unresolved Obligations

## 1. Primary obligation

For every fixed `k ∈ K_remaining`, `(A k).Infinite`. **OPEN.**
Conditional capstones: k∈{−6,6,10,18,30,36} under
UBAveragedHypFour + abc + HTADFour; UBAveragedHypFour now
reduced to UniformPrimeIdealUpperHypFour + ExceptionBoundHypFour.
G1–G4 not achieved unconditionally.

## 2. Exact missing statements (after Phase 95)

- `ExceptionBoundHypFour k` (Phase 96 target):
  |E4_ℓ|+|Ek_ℓ| ≤ C(1+log ℓ) for E4/Ek = primeFactors of
  2ℓ·|Norm conductor|·|discr| (·|k|) — route: ramified primes
  in M4/Mk ⊆ {2,ℓ}∪divisors of k·conductor norms via
  differentIdeal ≤ derivative bound (tower discr formula);
  conductor prime divisors likewise few. NOTE: discr-based E4
  as defined may overcount — discharging needs prime-divisor
  control of discr M4/Mk, not size bounds on discr.
- `UniformPrimeIdealUpperHypFour k`: π_{M4_ℓ/Mk_ℓ}(X) ≤ C·X/log X
  uniform ℓ≤√X log X (effective Chebotarev, GRH-strength range).
- `AbcConjecture`; `HTADFour k`.

## 3. Recorded defects / housekeeping

1. Phase 95 to be committed (follow-up to Phase 93 `57cfebc`).
2. `PHASE11_SELFLOG_DESCENT.md` §5 König's-lemma step still open.
3. README "556 audited declarations" stale metric (real: 2018).
