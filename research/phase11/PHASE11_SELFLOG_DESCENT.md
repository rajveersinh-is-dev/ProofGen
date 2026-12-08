# Phase 11 — Self-Log Reciprocal Pairs and the Divisor Spectrum

**Status:** Partial progress. Erdős Problem 479 remains **OPEN** on
`K_remaining = ℤ \ ({0, -1, 1} ∪ {±2^i : i ≥ 1})`.
No new fixed `k` is solved in this note. What is new is an exact, kernel-checked
reduction structure around the *self-log* case of the prime-supply bottleneck,
plus a reproducible finite search that unifies many previously scattered witnesses.

---

## 1. Definitions

For a fixed `k : ℤ` and an odd prime `p ∤ k`:

- `d_p = orderOf (4 : ZMod p)` (the order of `4` modulo `p`).
- `p` is **admissible** (`p ∈ P_k = admissibleFourPrimes k`) when
  `orderOf (k : ZMod p) = orderOf (4 : ZMod p)`, i.e. `k ∈ ⟨4⟩ ⊆ (ZMod p)ˣ`.
- For admissible `p`, the **discrete log** `a_p` is the unique
  `a < d_p` with `4 ^ a ≡ k (mod p)`. Admissibility is equivalent to
  `gcd(a_p, d_p) = 1`.

A **reciprocal pair** is a pair of distinct odd primes `p, q` with
`p ∣ 4 ^ q - k` and `q ∣ 4 ^ p - k`. A pair gives `2 * p * q ∈ A k` for even
`k` (`reciprocalTwo_mem_A`) and `p * q ∈ A k` for odd `k`
(`trackF_pair_mem_A`, the base-2 analogue).

A **self-log pair** is a reciprocal pair with `q = a_p`: the partner *is* the
discrete log.

## 2. The self-log mechanism (why it is automatic)

If `a_p` is prime and `a_p ∣ 4 ^ p - k`, then:

- `p ∣ 4 ^ (a_p) - k` holds by definition of `a_p`;
- `a_p ∣ 4 ^ p - k` holds by hypothesis;
- `a_p < d_p ≤ p - 1 < p`, so the primes are distinct.

Hence the pair is reciprocal with no further prime-supply search beyond checking
`a_p ∣ 4 ^ p - k`. This is a strictly smaller demand than the general supply
problem, where one must find a prime divisor of `4 ^ p - k` in the class
`a_p (mod d_p)` by luck.

The same statement for base `2` gives the odd-`k` version `p * a_p ∈ A k`.

## 3. What is formalized in Lean 4

Module: `ProofGen/Erdos479/Phase11DivisorSpectrum.lean`
(imported by `Main.lean` and audited in `AxiomAudit.lean`).

| Declaration | Content |
|---|---|
| `selfLog_two_mul_mem_A` | even `k`, `p > 2` prime, `a > 2` prime, `a < p`, `4^a ≡ k (mod p)`, `a ∣ 4^p - k` ⟹ `2 * p * a ∈ A k` |
| `selfLog_mem_A` | base-2 analogue: `p`, `a` primes, `a < p`, `2^a ≡ k (mod p)`, `a ∣ 2^p - k` ⟹ `p * a ∈ A k` |
| `prime_dvd_four_pow_sub_mem_admissibleFourPrimes` | if `p ∈ P_k` and `2 < q < p` is prime with `q ∣ 4^p - k`, then `q ∈ P_k` |
| `SelfLogSupply` | supply hypothesis: for every `B`, a self-log pair with `p > B` |
| `selfLogSupply_implies_infinite` | even `k ≠ 0`: `SelfLogSupply k` ⟹ `(solutionSet k).Infinite` |
| `composite_spectrum_mem_A` | divisor-spectrum criterion: `M ∣ 4^p - k`, `M ≡ a_p (mod d_p)`, `CompositeSharp p M` ⟹ `2 * p * M ∈ A k` |
| `selfLog_witness_neg_thirty` | `3634 ∈ A (-30)` |
| `selfLog_witness_thirty_six` | `1738 ∈ A 36` |
| `selfLog_witness_neg_seven` | `15 ∈ A (-7)` |
| `selfLog_witness_seven` | `1727 ∈ A 7` |

The admissibility theorem says every partner of a reciprocal pair (with the
smaller prime) is again admissible: the pair graph stays inside `P_k`.

`composite_spectrum_mem_A` is the composite extension: it discharges the
`p ∣ 4^M - k` hypothesis of Phase 10's Theorem C
(`two_mul_prime_mul_composite_mem_A_iff`) from the residue condition alone.

## 4. Computational evidence (`research/phase11/computational/`)

`phase11_spectrum_probe.py` (standard library only, deterministic) enumerates
odd primes `p ≤ 5000`, computes `d_p`, `a_p` by baby-step giant-step, keeps
admissible pairs, and validates every hit exactly by `pow(2, n, n) == k % n`.
Run:

```
python research/phase11/computational/phase11_spectrum_probe.py
```

Result (exit `0`): **35 hit records, all validated, 19 distinct `(k, n)`
witnesses, 14 self-log and 21 band records.**

The search recovers witnesses that the project had found independently in
Phases 5–9, which is a strong consistency check:

| `k` | `n` | `n` factored | origin in earlier phases |
|---|---|---|---|
| 10 | 16666 | 2·13·641 | OEIS witness, Phase 2 |
| −6 | 1030 | 2·5·103 | chain `2 → 10 → 1030`, claim C-035 |
| 5 | 19147 | 41·467 | claim C-050 |
| 11 | 262279 | 353·743 | claim C-050 |
| 21 | 3175999 | 1069·2971 | `gap_twenty_one_second_witness`, Phase 8 |

New witnesses found inside the same window include
`3634, 28282 ∈ A(-30)`, `1738, 21338 ∈ A(36)`, `52334 ∈ A(18)`,
`1727 ∈ A(7)`, `3223, 62911, 395819 ∈ A(-3)`, `943 ∈ A(49)`,
`15 ∈ A(-7)`, and `70 ∈ A(-26)`.
Several appear twice for the same `n` because both directions of the pair are
recorded (`p ↔ q` and `q ↔ p`).

Extended runs at `p ≤ 50,000` and `p ≤ 150,000` (same functions, documented
default unchanged; see `PHASE11_COMPUTATIONAL_RESULTS.md`) add the self-log hits
`1075439 ∈ A(49)`, `326329 ∈ A(-3)`, `2228071, 16888457 ∈ A(9)`, and
`382114303 ∈ A(11)`. The two `k = 9` values are exactly the witnesses Phase 9
found by a different route, a consistency check between independent searches.

## 5. Descent structure and its limits

Since `a_p < d_p ≤ p - 1 < p`, the map `p ↦ a_p` strictly decreases. For a
self-log hit it lands in `P_k` again (admissibility theorem), so hit-chains form
a finite forest: every chain terminates at a prime that is not itself a hit.
Consequences:

- There are no cycles of self-log hits.
- Infinitely many hits would require infinitely many *terminal* values, and
  each terminal carries only finitely many hits above it (they are prime
  divisors of a fixed `4^q - k`).
- This does **not** prove there are infinitely many hits: the supply
  (`SelfLogSupply`) remains an open, average-order statement about prime
  divisors of `4^p - k`.

## 6. Honest scope

- Everything in §3 is kernel-checked: `lake build` exit `0`; every listed
  declaration depends only on `[propext, Classical.choice, Quot.sound]`.
- §4 is a finite computation (`p ≤ 5000`, band `t ≤ 40`) and proves nothing
  about infinitude. Absence of hits for a given `k` in that window is not
  evidence of anything.
- `SelfLogSupply k` is not proved for any `k ∈ K_remaining`; it is a new named
  sufficient hypothesis, not a solution.
- Erdős Problem 479 is unchanged and still open; `Statement.lean` is untouched.

## 7. Next steps

1. Extend the probe to `p ≤ 10^6` and record the growth of self-log hit counts
   per `k` (a heuristic check of the average supply).
2. Search for self-log hits with bounded `a_p` across many `k`, in the spirit of
   Lemma U's endpoint bounds.
3. Formalize the descent forest (requires a noncomputable discrete-log
   function) and the exact equivalence
   `SelfLogSupply k ↔ (unbounded p with a_p ∈ prime divisors of 4^p - k)`.
4. Attack `SelfLogSupply` by average-order equidistribution methods (see the
   Phase 10 prime-supply and compensation notes under `research/phase10/`).
