# Phase 13 — Signed reciprocal pairs (S2)

Subagent S2 (Signed-Pair Computationalist). A(k) = {n ≥ 1 : n | 2^n − k}.

## Definition and exact criterion

Fix c ∈ {3, 5, 6, 7, 11} and signs s, t ∈ {+1, −1}. A **signed pair** is a pair
of distinct odd primes (p, q), B < p, such that

    q | 2^p − s·c        and        p | 2^q − t·c.

The sign pattern is (s, t). Every divisibility claim in the output is checked
exactly with `pow`; no huge number is ever fully factored.

For a signed pair, `p ∤ c` and `q ∤ c` automatically (if q | c then
q | 2^p, impossible for odd q; same for p). Hence, modulo q,

    2^(pq) = (2^p)^q ≡ (s·c)^q ≡ s·c   (since q is odd and q ∤ c),

and similarly 2^(pq) ≡ t·c (mod p). Therefore

    pq ∈ A(c)    ⟺ q | c(s−1) and p | c(t−1),
    pq ∈ A(c²)   ⟺ q | c(c−s) and p | c(c−t).

For s = t = +1 the A(c) condition is automatic. For any other sign pattern, or
for A(c²), one of the primes must divide one of the fixed small integers
c, c±1 ≤ 12, so only pairs with a prime ≤ 12 can qualify. The script still tests
every pair exactly with `pow(2, p*q, p*q)`; the equivalences above are the
reason for the counts below.

## Command and result

```
python research/phase13/computational/phase13_signed_pairs.py
```

**Exit code: 0.** Runtime 41.3 s. Output:
`research/phase13/computational/phase13_signed_pairs.json`.

## Budget (finite, explicit)

| parameter | value |
|---|---|
| c values | 3, 5, 6, 7, 11 |
| sign patterns | (s, t) ∈ {+1, −1}² |
| base primes p | odd primes 3 ≤ p ≤ 5000 (668 primes) |
| lower bound B | 0 (`B < p` holds for every odd p) |
| trial division | every prime q ≤ 10^7 in an admissible class |
| Pollard–Brent rho | work 2.1·10^9 ≈ iterations·bits², ≤ 2 recursive splits per (p, c, s), 7 deterministic seeds |
| Miller–Rabin | bases 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37 below 3.3·10^24; bases 2, 3 above |

Because a signed pair needs 2^q ≡ t·c (mod p), q must lie in a residue class
mod d = ord_p(2) that is a discrete log of +c or −c. The script precomputes
those classes and trial divides only primes in them. This is a sound pruning
(finite exhaustive within its classes), not a heuristic: primes outside the
classes cannot produce a signed pair. For small p (2^p + 11 < 10^14) the
integers are factored exactly instead.

## Results

37 signed pairs. 0 of them satisfy pq ∈ A(c²); 6 satisfy pq ∈ A(c) (exactly
the (+, +) pairs, as forced by the criterion above).

| c | sign (s,t) | pairs | pq ∈ A(c²) | pq ∈ A(c) | smallest | largest |
|---|---|---|---|---|---|---|
| 3 | s=+1,t=−1 | 2 | 0 | 0 | (5, 29) | (97, 1624171) |
| 3 | s=−1,t=+1 | 2 | 0 | 0 | (5, 7) | (29, 8069) |
| 3 | s=−1,t=−1 | 5 | 0 | 0 | (7, 131) | (101, 3919) |
| 5 | s=+1,t=+1 | 1 | 0 | 1 | (41, 467) | (41, 467) |
| 5 | s=+1,t=−1 | 1 | 0 | 0 | (37, 1877) | (37, 1877) |
| 5 | s=−1,t=+1 | 1 | 0 | 0 | (3, 13) | (3, 13) |
| 5 | s=−1,t=−1 | 5 | 0 | 0 | (7, 19) | (1237, 1967411) |
| 6 | s=+1,t=+1 | 1 | 0 | 1 | (47, 227) | (47, 227) |
| 6 | s=−1,t=+1 | 1 | 0 | 0 | (11, 79) | (11, 79) |
| 6 | s=−1,t=−1 | 1 | 0 | 0 | (67, 44210291368986343) | (67, 44210291368986343) |
| 7 | s=+1,t=+1 | 2 | 0 | 2 | (11, 157) | (101, 150865885180390288782707909) |
| 7 | s=+1,t=−1 | 1 | 0 | 0 | (13, 1637) | (13, 1637) |
| 7 | s=−1,t=+1 | 4 | 0 | 0 | (5, 13) | (101, 378509) |
| 7 | s=−1,t=−1 | 1 | 0 | 0 | (3, 5) | (3, 5) |
| 11 | s=+1,t=+1 | 2 | 0 | 2 | (353, 743) | (4231, 90313) |
| 11 | s=+1,t=−1 | 3 | 0 | 0 | (23, 2309) | (43, 90823) |
| 11 | s=−1,t=+1 | 4 | 0 | 0 | (3, 19) | (59, 243857) |

Totals by c: c=3 → 9, c=5 → 8, c=6 → 3, c=7 → 8, c=11 → 9.
Totals by sign pattern: (+,+) → 6, (+,−) → 7, (−,+) → 12, (−,−) → 12.
"Smallest/largest" are by the product p·q; all pairs are in the JSON.

The largest recorded q is
150865885180390288782707909 (87 bits, c = 7, p = 101, s = t = +1), a probable
prime above the deterministic Miller–Rabin bound. The largest q that is a
*proven* prime is 44210291368986343 (c = 6, p = 67, s = t = −1). Only two pairs
have q > 10^7; the other 35 have q ≤ 10^7 and are exhaustive for their classes.

## Validation

* Every recorded pair was re-checked independently: q | 2^p − s·c,
  p | 2^q − t·c, both primes pass Miller–Rabin, and the A(c)/A(c²) flags were
  recomputed from `pow(2, p*q, p*q)`. All 37 pass.
* The residue-class pruning was cross-checked at p ≤ 300 against an unfiltered
  brute-force trial division by *every* prime ≤ 10^7: the two pair sets agree
  exactly (32 pairs with q ≤ 10^7, after the cross-check exposed and we fixed
  a parity slip in the class enumeration for even d).

## Parametric pattern test

**No parametric pattern is supported by the data.** The only repetition is
p = 59 occurring with two partners for c = 11, s = −1, t = +1: (59, 373) and
(59, 243857). No 3-term arithmetic progression occurs among the p-values or
the q-values of any sign pattern, and no pair repeats across a regular
difference pattern.

Structurally this is expected: once q is fixed, p must be a prime divisor of
the fixed integer 2^q − t·c (finitely many), and once p is fixed, q must be a
prime divisor of the fixed integer 2^p − s·c (finitely many). So no genuinely
infinite parametric family can exist for fixed c and fixed sign pattern; the
infinite Lean families (e.g. `crt_prime_pair_gap_family_signed_mem_A`) vary the
modulus k = 2 + σ·p^e with the exponent, which is a different object. Any
repetition here is a finite coincidence, and the data show only one.

## Most interesting pair

**(67, 44210291368986343) with c = 6, s = t = −1.** It is the largest pair
whose q is a *proven* prime (q < 3.3·10^24, deterministic Miller–Rabin):
q | 2^67 + 6 and 67 | 2^q + 6. The even-c case is also the only one where q = 2
can divide the host integer; q = 2 is excluded by the odd-prime definition.
The larger (101, 150865885180390288782707909) with c = 7, s = t = +1 is more
spectacular but q is only a probable prime.

## Scope note (finite search only)

This is a finite computational probe: p ≤ 5000, trial division ≤ 10^7, bounded
rho. It makes no claim about all p, all q, or the ∀B supply statement. 5522
cofactors were left unsplit by the bounded rho, so signed pairs whose q is
hidden inside a composite cofactor beyond the budget may be missing; q > 10^7
entries are not exhaustive. q-values above 3.3·10^24 are probable primes
(Miller–Rabin bases 2, 3 in the script; bases 2–37 were also checked by hand
for the two large q and all passed). No Lean statement was changed and
`lake build` was not run.
