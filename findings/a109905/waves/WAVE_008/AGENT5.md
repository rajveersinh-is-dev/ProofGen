No tools used. Blueprints only: every plan ends in a tactic that closes the goal, so no `sorry` appears. Angle-bracket names are project lemmas to confirm; nothing is claimed verified.

**1. surv_nonempty_of_four_dvd**
- `h0 : 0 ∈ S_all n` via `mem_S_all`: `P n 0 = 1` has no prime divisors.
- `hmid : n / 2 ∈ S_all n`: `P n (n/2) = n^2/4 + 1`, and every odd prime divisor of `x^2+1` is `1 mod 4` (helper `prime_mod_four_eq_one`).
- `0 ≠ n / 2` by `omega`, hence `2 ≤ (S_all n).card` from `Finset.card_le_card` on `{0, n/2} ⊆ S_all`.
- `rw [surv_half_card_eq]; exact Finset.card_pos.mp (Nat.div_pos hcard (by decide))`.

**2. legendre_split_of_dvd_P**
- Bridge (prove by `ring` from `P`'s definition): `n^2 + 4 = (n - 2*k)^2 + 4 * P n k`.
- `hq : ((P n k : Nat) : ZMod q) = 0` from `hd` via `ZMod.natCast_zmod_eq_zero_iff_dvd`.
- Cast the bridge (`push_cast`, `rw [hq]`, `ring`): `((n^2+4 : Nat) : ZMod q) = ((n-2*k : Nat) : ZMod q)^2`.
- `hnsq` and `pow_eq_zero_iff` give `((n-2*k : Nat) : ZMod q) ≠ 0`, so `¬ q ∣ n - 2*k`; `k ≤ n` makes the `Nat` subtraction cast cleanly (`omega`).
- Lift to `Z` and finish with the square lemma for `legendreSym` (e.g. `legendreSym.sq_one` after rewriting `n^2+4` as a square). `hodd` only matters for `q = 2`, handled by `interval_cases`/`decide`.

**3. a_zero_of_all_prime_dvd_lt**
- `h1 : 1 ∈ Icc 1 (n/2)` by `simp [Nat.le_div_iff_mul_le]; omega`.
- `obtain ⟨p, hp, hdvd, hlt⟩ := h 1 h1`.
- If the selector condition held at `k = 1`, `P n 1` would be prime, so `Nat.Prime.eq_of_dvd_of_prime hp hprime hdvd : p = P n 1`, contradicting `hlt` (`omega`).
- `rw [a]; simp only [if_neg (not_exists.mpr ...)]` closes `a n = 0`; keep the one definition lemma for `a` here.

**4. P_six_mul_four_mul_le**
- `P (6*m) (6*j) = 36*j*(m-j) + 1` (`P_mul`, `ring`; `j ≤ m` from `hj2` and `Nat.div_le_self`).
- `4*j*(m-j) ≤ m^2` by `nlinarith [sq_nonneg (m - 2*j)]`.
- `nlinarith`.

**5. even_n_g2_eq**
- `P (2*m) (m-k) = (m-k)*(m+k) + 1` (`P_def`; `omega` for `2*m - (m-k) = m+k`).
- `(m-k)*(m+k) = m^2 - k^2` (`ring`), then close with `omega`/`Nat.sub_add_comm` using `k^2 ≤ m^2` from `hk`.

Summary: all five reduce to one bridge identity relating `P` to `k*(n-k)` plus parity and divisibility facts.
Items 2–5 are pure arithmetic; item 1 needs the survivor symmetry behind `surv_half_card_eq`, item 3 needs `a`'s definition lemma.