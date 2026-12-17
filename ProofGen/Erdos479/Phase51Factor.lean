module

public import ProofGen.Erdos479.PrimeAdjoining

/-!
# Erdős Problem 479: Phase 51 — Complete Factorizations of `2^n − k` at Adjoin Stop Points

ECM factoring (Phase 51) of the composite cofactors left by Phase 49
extraction completed the prime factorization of `2^n − k` at four
stop points. The identities below are kernel-verified by `norm_num`.
Consequences (checked numerically in the Phase 51 reports): at
`n=207, k=98` every prime factor of `2^207 − 98` is now known, and
none other than the already-used `27196313` satisfies the adjoin
conditions — the `k=98` adjoin chain provably terminates at `207`
(within the adjoin-prime framework). The other identities record the
complete factorizations from which the Phase 50 qualifying primes
were drawn.
-/

@[expose] public section

namespace ProofGen.Erdos479

/-- Complete factorization of `2^207 − 98` (Phase 51 ECM completion):
every prime factor is now explicit, so no further adjoin prime
exists from the seed `207 ∈ A 98` beyond `27196313` (used in
Phase 49) and `23 ∣ 207`. -/
theorem two_pow_207_sub_98_factorization :
    2 ^ 207 - 98 =
      2 * 9 * 5 * 23 * 547 * 12437 * 27196313 * 3038145631 *
        28968335287404809 * 6102301193748581293 := by
  norm_num

/-- Complete factorization of `2^150 + 26` (Phase 50 Pollard):
the large prime is the qualifying adjoin prime used in Phase 50. -/
theorem two_pow_150_add_26_factorization :
    2 ^ 150 + 26 =
      2 * 9 * 25 * 3171661539346577513462857709887766969739437 := by
  norm_num

set_option exponentiation.threshold 1000 in
/-- Complete factorization of `2^261 + 10` (Phase 50 Pollard):
the large prime is the qualifying adjoin prime used in Phase 50. -/
theorem two_pow_261_add_10_factorization :
    2 ^ 261 + 10 =
      2 * 9 * 29 *
        7098365623743521558533087203597726151924596761112065228472495571366322123521 := by
  norm_num

set_option exponentiation.threshold 1000 in
/-- Complete factorization of `2^273 + 34` (Phase 50 Pollard):
the three large primes are the qualifying adjoin primes used in
Phase 50 (each singly; sequential adjoins fail). -/
theorem two_pow_273_add_34_factorization :
    2 ^ 273 + 34 =
      2 * 3 * 7 * 13 * 5748074953 * 33438778613 *
        144618330954496612509108069285391155574732420854132676810229 := by
  norm_num

end ProofGen.Erdos479
