# Phase 11 computational results: self-log pairs and the divisor spectrum

## What was run

```
python research/phase11/computational/phase11_spectrum_probe.py
```

- Working directory: repository root (`C:\Users\davea\OneDrive\Desktop\ProofGen`)
- Exit status: **0** (all stored hits passed exact validation)
- Runtime: ~0.75 s (CPython 3.15, standard library only)
- Search bound: **odd primes p <= 5000** (no reduction was needed), band parameter t = 1..40
- Even-k track (base 4, n = 2pq): k in {-30, -6, 10, 18, 36, 50, -26}
- Odd-k track (base 2, n = pq): k in {3, 5, 7, 9, 11, 21, 25, 49, -3, -7, -11}
- Full machine-readable output: `research/phase11/computational/phase11_spectrum_results.json`

The probe is deterministic: prime sieve, Miller-Rabin `is_prime`, trial-division
factorization of p-1, multiplicative order `ord_p(base)`, and baby-step giant-step
discrete log (with the self-check `base^a == target (mod p)`). Every candidate
witness is re-validated exactly with `pow(2, n, n) == k % n`; the script exits
nonzero if any stored hit fails (none did).

## Method

For an odd prime p with p ∤ k, let b = 4 (k even) or 2 (k odd), d = ord_p(b),
and a = dlog_b(k mod p) (exists iff k mod p lies in <b>). Only admissible
pairs with gcd(a, d) = 1 are kept.

- **Self-log hit**: q = a itself is prime, a > 2, and a | b^p - k; witness n = 2pa (k even) or pa (k odd).
- **Band hit**: q = a + t·d for some t in 1..40 is an odd prime q ≠ p with q | b^p - k; witness n = 2pq (k even) or pq (k odd).

Justification: modulo p, Fermat reduces 2^n to b^q ≡ b^a ≡ k (mod p); modulo q,
2^n = (2^p)^q ≡ 2^p (mod q), which is exactly q | b^p - k. All results are
re-checked by exact modular exponentiation, not just by this argument.

Two edge cases are excluded by the lemma's hypotheses and documented in the code:
q = p (n would contain p², which CRT mod p and q does not cover) and q = 2
(n = 4p, where the 2-adic part is not covered; e.g. k = 10, p = 3, q = 2 satisfies
q | 4^p - k but 12 ∤ 2^12 - 10).

## Per-k statistics

`p_tested` = odd primes p <= 5000 with p ∤ k; `a_exists` = k mod p in <b>;
`admiss` = gcd(a, d) = 1; `selflog`/`band` = hit records.

| track | k | p_tested | a_exists | admiss | selflog | band | t distribution |
|-------|---|----------|----------|--------|---------|------|----------------|
| even | -30 | 666 | 226 | 142 | 2 | 2 | t=4:1, t=7:1 |
| even | -6 | 667 | 232 | 146 | 1 | 0 | — |
| even | 10 | 667 | 234 | 150 | 1 | 0 | — |
| even | 18 | 667 | 187 | 132 | 0 | 2 | t=1:1, t=5:1 |
| even | 36 | 667 | 446 | 270 | 2 | 2 | t=9:1, t=15:1 |
| even | 50 | 667 | 186 | 135 | 0 | 0 | — |
| even | -26 | 667 | 225 | 134 | 0 | 4 | t=1:2, t=3:1, t=5:1 |
| odd | 3 | 667 | 380 | 189 | 0 | 0 | — |
| odd | 5 | 667 | 383 | 193 | 1 | 1 | t=23:1 |
| odd | 7 | 667 | 384 | 175 | 1 | 1 | t=15:1 |
| odd | 9 | 667 | 491 | 154 | 0 | 0 | — |
| odd | 11 | 667 | 386 | 179 | 1 | 1 | t=8:1 |
| odd | 21 | 666 | 392 | 182 | 0 | 2 | t=8:1, t=9:1 |
| odd | 25 | 667 | 499 | 147 | 0 | 0 | — |
| odd | 49 | 667 | 502 | 139 | 0 | 2 | t=1:1, t=3:1 |
| odd | -3 | 667 | 370 | 197 | 4 | 3 | t=22:1, t=29:1, t=39:1 |
| odd | -7 | 667 | 378 | 173 | 1 | 1 | t=2:1 |
| odd | -11 | 667 | 384 | 178 | 0 | 0 | — |

Totals: 35 hit records (14 self-log, 21 band), all validated; 19 distinct
(k, n) witnesses. No hits were found for k = 50, 3, 9, 25, -11 within this bound.

## Full list of validated witnesses

All 35 records; each satisfies `n | 2^n - k` exactly. Duplicate n values are the
expected reciprocal pairs (p, q) and (q, p).

| k | n | n factored | p | d | a | t | q | source | validated |
|---|------|------------|---|---|---|----|---|--------|-----------|
| -30 | 3634 | 2·23·79 | 23 | 11 | 2 | 7 | 79 | band | yes |
| -30 | 3634 | 2·23·79 | 79 | 39 | 23 | 0 | 23 | selflog | yes |
| -30 | 28282 | 2·79·179 | 79 | 39 | 23 | 4 | 179 | band | yes |
| -30 | 28282 | 2·79·179 | 179 | 89 | 79 | 0 | 79 | selflog | yes |
| -6 | 1030 | 2·5·103 | 103 | 51 | 5 | 0 | 5 | selflog | yes |
| 10 | 16666 | 2·13·641 | 641 | 32 | 13 | 0 | 13 | selflog | yes |
| 18 | 52334 | 2·137·191 | 137 | 34 | 21 | 5 | 191 | band | yes |
| 18 | 52334 | 2·137·191 | 191 | 95 | 42 | 1 | 137 | band | yes |
| 36 | 1738 | 2·11·79 | 11 | 5 | 4 | 15 | 79 | band | yes |
| 36 | 1738 | 2·11·79 | 79 | 39 | 11 | 0 | 11 | selflog | yes |
| 36 | 21338 | 2·47·227 | 47 | 23 | 20 | 9 | 227 | band | yes |
| 36 | 21338 | 2·47·227 | 227 | 113 | 47 | 0 | 47 | selflog | yes |
| -26 | 30 | 2·3·5 | 3 | 1 | 0 | 5 | 5 | band | yes |
| -26 | 30 | 2·3·5 | 5 | 2 | 1 | 1 | 3 | band | yes |
| -26 | 70 | 2·5·7 | 5 | 2 | 1 | 3 | 7 | band | yes |
| -26 | 70 | 2·5·7 | 7 | 3 | 2 | 1 | 5 | band | yes |
| 5 | 19147 | 41·467 | 41 | 20 | 7 | 23 | 467 | band | yes |
| 5 | 19147 | 41·467 | 467 | 466 | 41 | 0 | 41 | selflog | yes |
| 7 | 1727 | 11·157 | 11 | 10 | 7 | 15 | 157 | band | yes |
| 7 | 1727 | 11·157 | 157 | 52 | 11 | 0 | 11 | selflog | yes |
| 11 | 262279 | 353·743 | 353 | 88 | 39 | 8 | 743 | band | yes |
| 11 | 262279 | 353·743 | 743 | 371 | 353 | 0 | 353 | selflog | yes |
| 21 | 3175999 | 1069·2971 | 1069 | 356 | 123 | 8 | 2971 | band | yes |
| 21 | 3175999 | 1069·2971 | 2971 | 110 | 79 | 9 | 1069 | band | yes |
| 49 | 943 | 23·41 | 23 | 11 | 8 | 3 | 41 | band | yes |
| 49 | 943 | 23·41 | 41 | 20 | 3 | 1 | 23 | band | yes |
| -3 | 3223 | 11·293 | 11 | 10 | 3 | 29 | 293 | band | yes |
| -3 | 3223 | 11·293 | 293 | 292 | 11 | 0 | 11 | selflog | yes |
| -3 | 62911 | 53·1187 | 53 | 52 | 43 | 22 | 1187 | band | yes |
| -3 | 62911 | 53·1187 | 1187 | 1186 | 53 | 0 | 53 | selflog | yes |
| -3 | 395819 | 101·3919 | 101 | 100 | 19 | 39 | 3919 | band | yes |
| -3 | 395819 | 101·3919 | 3919 | 1959 | 101 | 0 | 101 | selflog | yes |
| -3 | 917 | 7·131 | 131 | 130 | 7 | 0 | 7 | selflog | yes |
| -7 | 15 | 3·5 | 3 | 2 | 1 | 2 | 5 | band | yes |
| -7 | 15 | 3·5 | 5 | 4 | 3 | 0 | 3 | selflog | yes |

## Observations

- **Reciprocal self-log pairs dominate.** Most witnesses appear twice for the
  same n: once as a band hit (p, q) and once as a self-log hit at p = q with
  a = old p. Examples: k = -30 with 23 ↔ 79 and 79 ↔ 179; k = -3 with
  11 ↔ 293, 53 ↔ 1187, 101 ↔ 3919; k = 21 with 1069 ↔ 2971.
- Three self-log hits are unpaired inside the band window: k = -6 (n = 1030,
  a = 5), k = 10 (n = 16666, a = 13), k = -3 (n = 917, a = 7). Their reciprocal
  partners do exist but sit at t = 51, 106 and 43 respectively, beyond the
  t <= 40 search limit (checked separately).
- The largest witness found is n = 3175999 = 1069·2971 for k = 21, found in
  both directions (t = 8 and t = 9).
- No witness with q = 2 survived when the degenerate case is handled correctly;
  see the edge-case note above.

## Extended checks (`p ≤ 50,000` and `p ≤ 150,000`)

The same probe functions were re-run with the bound raised (no code change; the
documented default remains `5,000`):

- `p ≤ 50,000` (`phase11_spectrum_results_50k.json`): **39 hit records (16 self-log,
  23 band), 0 failures**.
- `p ≤ 150,000` (`phase11_spectrum_results_150k.json`): **42 hit records (19 self-log,
  23 band), 0 failures**.

New self-log hits beyond the `5,000` bound:

| `k` | `p` | `a` | `n = 2pa` (even) / `pa` (odd) |
|---|---|---|---|
| 49 | 11087 | 97 | 1075439 |
| −3 | 5531 | 59 | 326329 |
| 9 | 131063 | 17 | 2228071 |
| 9 | 70663 | 239 | 16888457 |
| 11 | 90313 | 4231 | 382114303 |

Both `k = 9` witnesses that Phase 9 found by other means (`2228071` and
`16888457`) are self-log pairs, another consistency check between independent
searches.

## Scope: what is and is not proven

This is a **finite computational search only** (p <= 5000, t <= 40). It proves
nothing about the infinitude of A(k) and does not resolve Erdős Problem 479.
What it does establish, exactly and by machine check, is that each listed n
satisfies n | 2^n - k, i.e. n ∈ A(k) for the stated k. The absence of hits for
some k (50, 3, 9, 25, -11) is only an absence within this finite window and is
not evidence of anything. No .lean file was changed; no kernel-checked Lean
proof was produced by this probe.
