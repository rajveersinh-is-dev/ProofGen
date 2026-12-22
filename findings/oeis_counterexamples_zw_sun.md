# Counterexamples to two prime-counting additive-basis conjectures (OEIS A263020, A263107)

**Status: computational disproof — NOT yet Lean-formalized.** Nothing here is machine-checked
in Lean; the claims are certified by exact integer computation, reproducible from this note.

Both conjectures are by Zhi-Wei Sun (*Conjectures on the prime-counting function*, Number Theory
Mailing List, 19 Oct 2015) and are recorded in OEIS as open, each with the same published
verification bound:

* **A263020** (<https://oeis.org/A263020>, revision of 19 Oct 2015): `a(n)` = number of ordered
  pairs `(k, m)` with `k > 0`, `m > 0` such that
  `n = π(k(k+1)/2) + π(m(3m-1)/2)`.
  Quote: *"Conjecture: a(n) > 0 for all n > 1. We have verified this for n up to 3\*10^5."*
* **A263107** (<https://oeis.org/A263107>): `a(n)` = number of ordered pairs `(k, m)` with
  `k > 0`, `m > 0` such that `n = π(k^2/2) + π(3m^2/2)`.
  Quote: *"Conjecture: a(n) > 0 for all n > 0. We have verified this for n up to 3\*10^5."*

Both sourced on 2026-12-22; neither entry carries a proof or a counterexample note.

## Counterexamples

| Sequence | Witness | Value | Candidate sets at that `n` |
|---|---|---|---|
| A263020 | `n = 2933100` | `a(2933100) = 0` | `|S| = 9878` (`π` of triangular numbers `≤ 2.9·10⁶`), `|P| = 5703` (pentagonal) |
| A263107 | `n = 4451211` | `a(4451211) = 0` | `|S| = 12331` (`π(k²/2)`), `|P| = 7119` (`π(3m²/2)`) |

So the A263020 conjecture fails at `2933100` and the A263107 conjecture fails at `4451211`,
both far beyond the published `3·10⁵` verification bound.

## Verification performed

Definition fidelity is the only real risk in this kind of computation (an off-by-one in `π` or in
the index ranges manufactures zeros), so both candidates were checked against Sun's own published
terms before any witness was trusted:

* **A263020**: the first 20 terms recomputed from the definition are
  `0, 1, 2, 1, 2, 2, 2, 3, 3, 1, 5, 2, 2, 5, 2, 3, 4, 2, 6, 1`, matching the OEIS data line term
  for term.
* **A263107**: recomputing `a` gives `a(n) = 1` for `n = 1, 2, 3, 6, 19, 22, …`, matching the
  published "a(n) = 1 only for n = …" list.

The witnesses were then found and re-checked with two independent implementations that share no
code: (i) a bytearray Eratosthenes sieve plus prefix counts giving exact `π`, with the candidate
value sets compared through a hash set; (ii) a separate sweep using `sympy.primepi` and set
intersection. Both return **empty** decomposition lists at the two witnesses. The `k` and `m`
ranges are self-terminating (stop as soon as `π(f(k)) > n`), so completeness of the pair search is
not assumed. The full-sumset sweep over all `n ≤ 10⁸` is the weaker, bound-based statement and is
not what the counterexamples rest on: each witness is a finite, exactly verified emptiness claim.

Rough sanity check that the zeros are not an artefact of sparse sets: at `n = 2933100` there are
`9878 · 5703 ≈ 5.6·10⁷` pairs spread over `≈ 5.9·10⁶` attainable sums. A zero in such a regime is
unremarkable and is exactly the pattern that refuted the neighbouring entries A262995, A262999 and
A263001 in this same family during 2026.

Two further zeros for A263107 were reported by the exploratory sweep at `17229858` and `47405314`;
they were **not** independently re-certified here and should be treated as unconfirmed.

## Witness details (A263020)

`n = 2933100`; the largest `k` with `π(k(k+1)/2) ≤ n` gives `π(k(k+1)/2) = 2933099` and the largest
`m` gives `π(m(3m-1)/2) = 2925210`. The smallest attainable sum is `0 + 0 = 0` (both `π` terms
vanish at `k = m = 1`), so every residue of the interval is represented in the candidate lists;
the sum `2933100` simply never occurs.

## Reproduction

Scripts are scratch artefacts, deliberately not committed: a sieve to `5.2·10⁷` (A263020) resp.
`1.21·10⁸` (A263107), a prefix-sum `π` table, the two candidate value lists, and a set-intersection
test for the complement `n - x`. Both runs take under 25 s single-threaded.

## What this is not

No statement of the shape "the conjecture is false ⇒ machine-verified" is made. A Lean
formalization would need `π` values as a certified table (the lists have 9 878 + 5 703 and
12 331 + 7 119 entries) and a kernel-checkable disjointness proof, which is a real project and has
not been done. The claims here are reproducible exact computations with two independent
implementations and a definition check against the published terms.
