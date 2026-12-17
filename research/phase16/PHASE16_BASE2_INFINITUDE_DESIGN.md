# Phase 16 — Base-2 Infinitude Design: Porting `admissibleFourPrimes_infinite` to `admissibleTwoPrimes`

**Scope.** Design only; no Lean was edited for this document.
**Source proof.** `ProofGen/Erdos479/Phase9PrimePairConstruction.lean`:
helpers `four_pow_sub_dvd_of_congr_neg_one` (lines 45–80),
`four_pow_sub_not_dvd_succ` (lines 82–106),
`admissibleFourPrimes_infinite` (lines 111–380),
`admissibleFourPrimes_infinite_iff` (lines 383–461).
**Target definition (already exists).** `ProofGen/Erdos479/Phase15OddSupply.lean:112–114`:

```lean
def admissibleTwoPrimes (k : ℤ) : Set ℕ :=
  { p : ℕ | p.Prime ∧ 2 < p ∧ ¬ (p : ℤ) ∣ k ∧
      orderOf (k : ZMod p) = orderOf (2 : ZMod p) }
```

**Target statements to add in a new module importing `Phase15OddSupply`:**

```lean
theorem admissibleTwoPrimes_infinite {k : ℤ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) :
    (admissibleTwoPrimes k).Infinite

theorem admissibleTwoPrimes_infinite_iff (k : ℤ) :
    (admissibleTwoPrimes k).Infinite ↔ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1
```

**Verdict.** The port is mathematically sound with no obstruction. Most steps are
mechanical after the substitutions `4 ↦ 2`, `1 - 4k ↦ c := 1 - 2k`, and
`4^q - k ↦ 2^q - k`. Six steps are **not** mechanical (flagged ⚠ F1–F6 below):
the `|c| ≥ 7` bound, the `2q` exponent slack in Part 1 / Part 3 (`p = 2`),
the strict size inequality for `D + |k| < 2^q`, the Part 4 nonzero margin,
the `¬ p ∣ k` lemma (base-4 lemma cannot be reused), and both converse cases
`k = 1` and `k = -1` (the exceptional prime changes `5 ↦ 3`, and `k = 1` becomes empty).

---

## 1. Exact helper statements for base 2

Place these immediately before `admissibleTwoPrimes_infinite`, mirroring
Phase 9 lines 43–106. Keep them `private`.

### 1.1 Helper 1 (divisibility transfer)

```lean
private lemma two_pow_sub_dvd_of_congr_neg_one {k : ℤ} {q r e : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hq_div : r ^ e * (r - 1) ∣ q + 1)
    (he_dvd : ((r ^ e : ℕ) : ℤ) ∣ 1 - 2 * k) :
    ((r ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ q - k
```

Proof adaptation, line-by-line against lines 49–80:

- `hcop2r : Nat.Coprime 2 (r ^ (e + 1))` — replaces `Nat.Coprime 4 (r ^ (e + 1))`.
  ⚠ **Simpler, not identical:** delete the base-4 steps
  (`simpa [show (4 : ℕ) = 2 ^ 2 …] using h2r.pow_left 2`). Directly:
  `h2r : Nat.Coprime 2 r` from `Nat.prime_two.coprime_iff_not_dvd` and `hr2`
  (as in lines 51–52), then `h2r.pow_right (e + 1)`.
- Euler step unchanged in form: `Nat.ModEq.pow_totient hcop2r`,
  `Nat.totient_prime_pow hr (1 ≤ e + 1)`, giving
  `2 ^ (r ^ e * (r - 1)) ≡ 1 [MOD r ^ (e + 1)]`, cast to
  `(2 : ℤ) ^ (r ^ e * (r - 1)) ≡ 1 [ZMOD ((r ^ (e + 1) : ℕ) : ℤ)]`.
- `h2q1 : ((r ^ (e + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (q + 1) - 1` from
  `heulZ.pow t` with `⟨t, ht⟩ := hq_div`, `rw [one_pow, ← pow_mul, ← ht]` — identical.
- `hre_dvd : ((r ^ e : ℕ) : ℤ) ∣ (2 : ℤ) ^ (q + 1) - 1` by descending
  `r ^ e ∣ r ^ (e + 1)` — identical.
- Key identity (replaces line 68–70, multiplication by **2**, not 4):
  `2 * ((2 : ℤ) ^ q - k) = ((2 : ℤ) ^ (q + 1) - 1) + (1 - 2 * k)`,
  proved by `rw [pow_succ']; ring`.
- Cancellation: `IsCoprime ((r ^ e : ℕ) : ℤ) 2` replaces
  `IsCoprime ((r ^ e : ℕ) : ℤ) 4` (lines 73–79). ⚠ Delete the
  `2 ^ 2 = 4` / `pow_right 2` argument; instead
  `Nat.Coprime.pow_left e (coprime r 2)` where `Nat.Coprime r 2` is the
  `.symm` of `Nat.Coprime 2 r`. Finish with
  `hcop_re2.dvd_of_dvd_mul_left h2mul`. This whole step gets *easier*.

### 1.2 Helper 2 (non-divisibility at the next power)

```lean
private lemma two_pow_sub_not_dvd_succ {k : ℤ} {q r e : ℕ}
    (hr : r.Prime) (hr2 : r ≠ 2) (hq_div : r ^ e * (r - 1) ∣ q + 1)
    (he_not : ¬ ((r ^ (e + 1) : ℕ) : ℤ) ∣ 1 - 2 * k) :
    ¬ ((r ^ (e + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ q - k
```

Proof adaptation against lines 87–106: Euler block identical to §1.1
(`hcop2r`, `h2q1`). Then
`h2mul : ((r ^ (e + 1) : ℕ) : ℤ) ∣ 2 * ((2 : ℤ) ^ q - k)` by
`dvd_mul_of_dvd_right hdvd 2`, and the identity (replaces line 103–105)
`1 - 2 * k = 2 * ((2 : ℤ) ^ q - k) - ((2 : ℤ) ^ (q + 1) - 1)` by
`rw [pow_succ']; ring`, closing with `he_not (heq ▸ dvd_sub h2mul h2q1)`.
Fully mechanical modulo `4 ↦ 2`.

### 1.3 ⚠ Auxiliary lemma `¬ p ∣ k` — a genuine new lemma (F5)

Part 5 of the base-4 proof calls
`not_dvd_k_of_dvd_four_pow_sub` (`Phase9ReciprocalOrders.lean:194–204`).
That lemma is stated for base 4 and **cannot be applied** to `(2 : ℤ) ^ q - k`.
Add the base-2 analogue (public, mirroring the naming):

```lean
theorem not_dvd_k_of_dvd_two_pow_sub {k : ℤ} {r x : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (hdvd : (r : ℤ) ∣ (2 : ℤ) ^ x - k) : ¬ (r : ℤ) ∣ k
```

Proof (either ℤ-route or the `ZMod` route already used inline in
`Phase15OddSupply.lean:167–171`):

- ℤ-route: if `(r : ℤ) ∣ k` then `(r : ℤ) ∣ (2 : ℤ) ^ x` by `dvd_add hdvd hrk`;
  cast to `r ∣ 2 ^ x` in ℕ; `hr.dvd_of_dvd_pow` gives `r ∣ 2`; conclude
  `r = 2` by `(Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp`, contradicting `hr2`.
- `ZMod`-route: `(2 : ZMod r) ^ x = (k : ZMod r) = 0` contradicts
  `pow_ne_zero x (two ≠ 0 in ZMod r)`. ⚠ Note `phase15_two_ne_zero_zmod`
  (Phase15 lines 44–48) is `private` to its module; do not assume it is
  importable from the new file — reprove the one-liner inline
  (see §3 Part 5) or state this lemma in the same file as the proof.
  The base-4 proof of the analogue used `4 ^ x = 2 ^ (2 * x)`; that rewrite disappears.

---

## 2. Setup: `c`, `a`, `B1`, `M`, and the modified `Q0`

Base-4 lines 114–133 become:

```lean
let c : ℤ := 1 - 2 * k
have hc_ne0 : c ≠ 0 := by omega
have hc_odd : c.natAbs % 2 = 1 := by dsimp [c]; omega   -- verify omega handles natAbs parity; fallback: Odd (1 - 2*k) via ⟨-k, by ring⟩
let a : ℕ := k.natAbs.factorization 2
let B1 : ℕ := max B (max c.natAbs 2)
let S : Finset ℕ := (Finset.Icc 3 B1).filter Nat.Prime
let M : ℕ := ∏ r ∈ S, r ^ (c.natAbs.factorization r + 1) * (r - 1)
```

⚠ **F1 — `hc_ge7` is FALSE for base 2; replace by `3 ≤ c.natAbs`.**
Base 4 used `7 ≤ (1 - 4k).natAbs` (lines 119–121), valid because
`k ∉ {-1,0,1}` forces `k ≥ 2` (`|c| ≥ 7`) or `k ≤ -2` (`|c| ≥ 9`).
For `c = 1 - 2k`: `k = 2` gives `c = -3`, so `|c| = 3 < 7` — a concrete
counterexample to copying `hc_ge7`; `k = -2` gives `c = 5`.
Correct replacement, proved by the same `dsimp [c]; omega` with
`hk0, hk1, hkm1` in context:

```lean
have hc_ge3 : 3 ≤ c.natAbs := by dsimp [c]; omega
```

(`k ≥ 2 ⇒ |c| = 2k - 1 ≥ 3`; `k ≤ -2 ⇒ |c| = 1 - 2k ≥ 5`.)
Remark: `hc_ge7` appears to be used only qualitatively downstream
(oddness gives `r ≠ 2` for `r ∣ c`; `B1 ≥ c.natAbs` gives `r ≤ B1`),
so weakening `7 ↦ 3` should not break any later `omega`, but the
statement must be changed or the proof will not compile. No other use
of `c ≡ 1 [ZMOD 4]` exists in the base-4 proof — only oddness of `c`
is ever used (Part 2 `hr2`, and `Nat.Coprime (2 ^ a) c.natAbs`), so
`c ≡ 1 [ZMOD 2]` suffices.

`B1`, `S`, `M`, `hM_pos`, `hB1_ge3`, `hcop_neg1`, the Dirichlet call
`Nat.forall_exists_prime_gt_and_zmodEq Q0 hM_pos.ne' hcop_neg1`, and
`hM_dvd_q1 : M ∣ q + 1` are **unchanged** (lines 123–145), with `2` in
place of `4` only inside the definition of `c` feeding `M`.

### Modified `Q0` (base-4 line 133–134)

```lean
let Q0 : ℕ := max (2 ^ a * c.natAbs + k.natAbs)
  (max ((2 - k - (2 ^ a : ℤ) * (c.natAbs : ℤ)).natAbs) (max a B1))
```

- First component `2 ^ a * c.natAbs + k.natAbs`: **unchanged** — it is
  `D + k.natAbs` in both bases (see Part 2/3 size argument).
- Second component: `4 - k - …` becomes `2 - k - …` (forced by Fermat in
  Part 4: `2 ^ q ≡ 2 [ZMOD q]`, replacing `4 ^ q ≡ 4`). Keep the cast shape
  `(2 ^ a : ℤ) * (c.natAbs : ℤ)` exactly, so that `dsimp [Q0] at hqQ0; omega`
  in Part 4 still matches `hq_le` syntactically after `dsimp [D]`.
- Third component `max a B1`: **unchanged and now load-bearing for the
  2-adic step** — it yields `hq_gt_a : a < q`, from which both
  `a ≤ q` (Part 1) and `a + 1 ≤ q` (Part 3) follow. Do not weaken it.

Derived facts `hq_gt_B1`, `hq_gt_a`, `hq_gt_2` (lines 138–140): unchanged.

---

## 3. Step-by-step adaptation map for `admissibleTwoPrimes_infinite`

Proof skeleton (`Set.infinite_of_forall_exists_gt`): given `B`, choose the
Dirichlet prime `q > Q0` with `q ≡ -1 [MOD M]`, force
`D := 2 ^ a * c.natAbs ∣ 2 ^ q - k` with quotient `Nq > 1`, show every prime
divisor of `Nq` exceeds `B1`, show `Nq ≢ 1 [MOD q]`, extract
`p ∣ Nq` with `p ≢ 1 [MOD q]`, and conclude
`orderOf (k : ZMod p) = orderOf (2 : ZMod p)` with `B < p`.

### Part 1 — exact `2 ^ a` divisibility (base-4 lines 146–158) ⚠ F2

```lean
have h2a_dvd_k : ((2 ^ a : ℕ) : ℤ) ∣ k := Int.natCast_dvd.mpr (Nat.ordProj_dvd k.natAbs 2)
have h2a_dvd_2q : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ q :=
  Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega : a ≤ q))  -- a < q from hq_gt_a
have h2a_dvd_diff : ((2 ^ a : ℕ) : ℤ) ∣ (2 : ℤ) ^ q - k := dvd_sub h2a_dvd_2q h2a_dvd_k
```

⚠ **Change:** base 4 used `a ≤ 2 * q` (from `a < q`) and the rewrite
`4 ^ q = 2 ^ (2 * q)`. Base 2 has **half the exponent slack**: the needed
inequality is `a ≤ q`, still a direct consequence of `hq_gt_a : a < q`
(`omega` closes it), but there is no longer a factor-2 cushion. The
`show (4 : ℤ) = 2 ^ 2` / `← pow_mul` steps are deleted.

### Part 2 — `c.natAbs ∣ 2 ^ q - k`, then `D ∣ 2 ^ q - k` (lines 159–211)

Mechanical. `hc_prod`, the Finset induction `hprod_dvd`, and the coprimality
of distinct prime powers are base-independent. Inside the induction step:

- `hr2 : r ≠ 2` from `r ∣ c.natAbs` and `hc_odd` (`omega` on `% 2 = 1`) — unchanged.
- `hr_le_B1` from `r ≤ c.natAbs ≤ B1` — unchanged (`B1` def unchanged).
- `hq_div : r ^ (… + 1) * (r - 1) ∣ q + 1` via `Finset.dvd_prod_of_mem` and
  `hM_dvd_q1` — unchanged.
- Apply `two_pow_sub_dvd_of_congr_neg_one hr_pr hr2 (… weaker exponent …) hre_dvd_c`
  where the exponent-weakening `(mul_dvd_mul_right (Nat.pow_dvd_pow r (Nat.le_succ _)) (r - 1)).trans hq_div`
  is identical, and `hre_dvd_c : ((r ^ c.natAbs.factorization r : ℕ) : ℤ) ∣ c`
  via `Nat.ordProj_dvd` — unchanged because `c` is still `1 - 2 * k` after `dsimp [c]`.

Combination into `D`: `hcop_2ac : Nat.Coprime (2 ^ a) c.natAbs` by
`Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by omega` (uses `hc_odd`)
— unchanged. `hD_dvd_diff : (D : ℤ) ∣ (2 : ℤ) ^ q - k` by
`(Nat.isCoprime_iff_coprime.mpr hcop_2ac).mul_dvd h2a_dvd_diff hc_dvd_diff` — unchanged.

### Size step — `Nq > 1` (lines 212–229) ⚠ F3

Base 4 proved `(D : ℤ) + |k| < (4 : ℤ) ^ q` through the chain
`hq_gt_D : D + k.natAbs < q`, `Nat.lt_pow_self : q < 2 ^ q`,
`2 ^ q ≤ 4 ^ q`, and `q + 1 ≤ 4 ^ q`.
Base 2 needs only:

```lean
have h2q_gt : (D : ℤ) + |k| < (2 : ℤ) ^ q := by
  have hq_gt_D : D + k.natAbs < q := by dsimp [Q0] at hqQ0; omega
  have h2q_lt : q < 2 ^ q := Nat.lt_pow_self (by decide : 1 < 2)
  rw [Int.abs_eq_natAbs k]            -- |k| = (k.natAbs : ℤ)
  exact_mod_cast hq_gt_D.trans h2q_lt  -- D + |k| < q < 2 ^ q in ℕ, cast up
```

⚠ Delete `h2q_le_4q` and `hq_le_4q`; the `omega` that closed `q + 1 ≤ 4 ^ q`
from `q < 2 ^ q ≤ 4 ^ q` is replaced by a direct `Nat.lt` transitivity then cast.
Then `hdiff_gt : (D : ℤ) < (2 : ℤ) ^ q - k` from `k ≤ |k|` (`le_abs_self`) —
unchanged. `⟨NqZ, hNq_eq⟩`, `hNq_posZ : 1 < NqZ` (by `nlinarith`; `D ≥ |c| ≥ 3`
now via `hc_ge3` instead of `hc_ge7`, still `> 1`), `Nq`, `hNq_formula :
(D : ℤ) * (Nq : ℤ) = (2 : ℤ) ^ q - k` — unchanged modulo numeral.

### Part 3 — every prime `p ∣ Nq` satisfies `B1 < p` (lines 230–285) ⚠ F2 (the `p = 2` case)

Odd-prime case (`p ∈ S`, lines 259–285): mechanical.
`hpe_not : ¬ ((p ^ (… + 1) : ℕ) : ℤ) ∣ 1 - 2 * k` (note `1 - 2 * k`, from `c`)
via `Nat.Prime.pow_dvd_iff_le_factorization hp (Int.natAbs_ne_zero.mpr hc_ne0)`;
`hq_div'`, `two_pow_sub_not_dvd_succ hp hp2 hq_div' hpe_not`,
`hpe_D`, `mul_dvd_mul hpe_D hp_Nq` giving
`p ^ (… + 1) ∣ 2 ^ q - k` — all identical after renaming.

⚠ **`p = 2` case (lines 236–258) — tightest inequality in the port.**
Base 4: from `2 ∣ Nq` get `2 ^ (a + 1) ∣ 4 ^ q - k`, then use
`a + 1 ≤ 2 * q` to get `2 ^ (a + 1) ∣ 4 ^ q = 2 ^ (2 * q)`, hence
`2 ^ (a + 1) ∣ k`, contradicting `v₂(k) = a` via
`Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (… hk0)`.
Base 2: the middle step becomes `a + 1 ≤ q`, which follows from
`hq_gt_a : a < q` by `omega` — **with equality allowed** (`a + 1 = q` is
fine because `Nat.pow_dvd_pow` is non-strict: `2 ^ q ∣ 2 ^ q`). The rest:

```lean
have h2a1_dvd_diff : ((2 ^ (a + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ q - k := by
  rw [← hNq_formula, pow_succ]; push_cast
  exact mul_dvd_mul h2a_D h2_dvd_Nq          -- 2^a ∣ D, 2 ∣ Nq
have h2a1_dvd_2q : ((2 ^ (a + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ q :=
  Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 (by omega : a + 1 ≤ q))
have h2a1_dvd_k : ((2 ^ (a + 1) : ℕ) : ℤ) ∣ k := by
  have : k = (2 : ℤ) ^ q - ((2 : ℤ) ^ q - k) := by ring
  rw [this]; exact dvd_sub h2a1_dvd_2q h2a1_dvd_diff
-- then: 2^(a+1) ∣ k.natAbs ⇒ a + 1 ≤ a (factorization), contradiction by omega
```

Delete the base-4 `h4 : (4 : ℤ) ^ q = ((2 ^ (2 * q) : ℕ) : ℤ)` cast block.
⚠ Implementation warning: this is the step where a careless copy leaves
`a + 1 ≤ 2 * q` goals or a spurious `2 * q` exponent in `Nat.pow_dvd_pow 2 _`
targeting `(2 : ℤ) ^ q`, which type-checks against the wrong power and fails.
The `< q` (not `≤ q`) in `hq_gt_a` is exactly what is needed; do not
"strengthen" `Nat.pow_dvd_pow` to a strict version.

### Part 4 — `Nq ≢ 1 [MOD q]` (lines 286–318) ⚠ F4 (nonzero margin)

Congruence part: replace `h4q_mod : (4 : ℤ) ^ q ≡ 4 [ZMOD (q : ℤ)]` by

```lean
have h2q_mod : (2 : ℤ) ^ q ≡ 2 [ZMOD (q : ℤ)] := by
  have : Fact q.Prime := ⟨hq_prime⟩
  rw [← ZMod.intCast_eq_intCast_iff]; push_cast
  exact ZMod.pow_card (2 : ZMod q)
```

Then `hlhs`, `hrhs : (2 : ℤ) ^ q - k ≡ 2 - k [ZMOD (q : ℤ)]`,
`hcong : (2 - k : ℤ) ≡ (D : ℤ) [ZMOD (q : ℤ)]`,
`hqdvd : (q : ℤ) ∣ 2 - k - (D : ℤ) :=
Int.modEq_iff_dvd.mp hcong.symm` — mechanical.

⚠ **Nonzero argument (lines 301–312) — constants halve and the margin
shrinks to 1.** Goal: `hnonzero : (2 - k - (D : ℤ)) ≠ 0`, with
`h2a_ge1 : 1 ≤ 2 ^ a` and `hD_ge_c : (c.natAbs : ℤ) ≤ (D : ℤ)` (both by the
same `Nat.one_le_pow` / `nlinarith` after `dsimp [D]`). Case split is the same
(`le_or_gt 2 k`), but the `hc_abs` values and resulting bounds change:

| case | base 4 `hc_abs`, bound on `4 - k - D` | base 2 `hc_abs`, bound on `2 - k - D` |
|---|---|---|
| `k ≥ 2` | `|c| = 4k - 1`; `≤ 5 - 5k ≤ -5` | `|c| = 2k - 1`; `≤ 3 - 3k ≤ -3` |
| `k ≤ -2` | `|c| = 1 - 4k`; `≤ 3 + 3k ≤ -3` | `|c| = 1 - 2k`; `≤ 1 + k ≤ -1` |

In Lean bodies: `hc_abs : (c.natAbs : ℤ) = 2 * k - 1` (resp. `1 - 2 * k`) by
`dsimp [c]; omega`, then `omega` closes `≠ 0` from `hD_ge_c`, `hc_abs`, and the
case hypothesis. ⚠ The `k ≤ -2` branch is **sharp**: at the excluded value
`k = -1` the bound is `1 + k = 0` and indeed `2 - (-1) - D = 2 + 1 - 3 = 0`
(`c = 3`, `a = 0`, `D = 3`), so Part 4 genuinely fails for `k = -1` —
consistent with finiteness there. Likewise `k = 1` gives `0`. The proof must
therefore keep both `hk1`/`hkm1` in scope for these `omega` calls (they are,
as hypotheses of the theorem); no strengthening of `Q0` is needed.

Remainder unchanged: `hq_le : q ≤ (2 - k - (2 ^ a : ℤ) * (c.natAbs : ℤ)).natAbs`
via `Nat.le_of_dvd (Int.natAbs_pos.mpr hnonzero) (Int.natCast_dvd.mp …)`,
`hq_gt_diff : (… ).natAbs < q` from `dsimp [Q0] at hqQ0; omega`, contradiction.

Part 4b (`hex_prime_not_mod1`, lines 319–342): product-of-prime-powers
argument over `Nq.primeFactors`; base-independent — copy verbatim.

### Part 5 — order equality (lines 343–380) ⚠ F5/F6

- `hp_gt_B1`, `hp_gt_B`, `hp_gt_2`, `hp2` — unchanged.
- `hp_dvd_diff : (p : ℤ) ∣ (2 : ℤ) ^ q - k` via `p ∣ Nq ∣ 2 ^ q - k` — unchanged
  except the `⟨D, by rw [mul_comm, hNq_formula]⟩` witness for `Nq ∣ …`.
- `hpk : ¬ (p : ℤ) ∣ k := not_dvd_k_of_dvd_two_pow_sub hp hp2 hp_dvd_diff` —
  ⚠ new lemma from §1.3; the base-4 name/statement does not apply.
- `hnot_q_dvd_p1 : ¬ q ∣ p - 1` from `hp_not_mod1` — unchanged
  (ℕ-subtraction safe since `1 ≤ p`).
- ⚠ **`(2 : ZMod p) ≠ 0` is now primitive; delete the base-4 square trick.**
  Base 4 (lines 364–369) proved `(4 : ZMod p) ≠ 0` from `(2 : ZMod p) ≠ 0` via
  `4 = 2 ^ 2` and `pow_ne_zero 2`. Base 2 inverts this: prove directly

  ```lean
  have h2ne0 : (2 : ZMod p) ≠ 0 := fun hz =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)))
  ```

  (same one-liner as Phase15 lines 44–48; reprove inline, cf. §1.3 warning).
- `hord_dvd_p1 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2ne0`
  (with `Fact p.Prime` in scope) — direct analogue of line 370.
- `hnot_q_dvd_ord`, `hcop_ord_q : Nat.Coprime (orderOf (2 : ZMod p)) q` —
  unchanged (`hq_prime.coprime_iff_not_dvd` gives `Coprime q …`, `.symm`).
- `h2q_eq_k : (2 : ZMod p) ^ q = (k : ZMod p)` from `hp_dvd_diff` by the
  `ZMod.intCast_zmod_eq_zero_iff_dvd` cast — unchanged.
- Conclusion (line 378–380):

  ```lean
  have hord_eq : orderOf (k : ZMod p) = orderOf (2 : ZMod p) := by
    rw [← h2q_eq_k, orderOf_pow' (2 : ZMod p) hq_prime.ne_zero, hcop_ord_q, Nat.div_one]
  exact ⟨p, ⟨hp, hp_gt_2, hpk, hord_eq⟩, hp_gt_B⟩
  ```

  Note the target membership is in `admissibleTwoPrimes k`, whose order
  equation is `orderOf k = orderOf 2` — same orientation as base 4.

---

## 4. Converse: `k = 0, 1, -1` are finite (complete proof)

Forward direction of `admissibleTwoPrimes_infinite_iff`. In each case derive
a finite superset (or emptiness) contradicting `hinf : (admissibleTwoPrimes k).Infinite`.

### 4.1 `k = 0`: `admissibleTwoPrimes 0 = ∅` — mechanical

```lean
have hemp : admissibleTwoPrimes 0 = ∅ := by ext p; simp [admissibleTwoPrimes]
rw [hemp] at hinf; exact hinf Set.finite_empty
```

(`¬ (p : ℤ) ∣ (0 : ℤ)` in the defining predicate is false by `dvd_zero`; `simp`
closes it, exactly as base-4 lines 389–393.)

### 4.2 ⚠ `k = 1`: `admissibleTwoPrimes 1 = ∅` (not `{3}`) — F6

Base 4 (lines 395–408) got `⊆ {3}` from `ord_p(4) = 1 ⇒ 4 ≡ 1 ⇒ p ∣ 3 ⇒ p = 3`.
For base 2 the analogue is degenerate: `ord_p(2) = 1 ⇒ p ∣ 1`, impossible.
In fact `admissibleTwoPrimes 1 = ∅` (note `p = 3` is **not** admissible:
`ord_3(2) = 2 ≠ 1`). Proof:

```lean
have hsub : admissibleTwoPrimes 1 ⊆ ∅ := by
  intro p ⟨hp, hp2, _, hord⟩
  have h1 : orderOf ((1 : ℤ) : ZMod p) = 1 := by simp
  rw [h1] at hord                                   -- hord : 1 = orderOf (2 : ZMod p)
  have h2eq1 : (2 : ZMod p) = 1 := by
    have h := pow_orderOf_eq_one (2 : ZMod p)
    rwa [← hord, pow_one] at h
  have hp_dvd1 : p ∣ 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hsub0 : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h2eq1
    norm_num at hsub0                               -- ⚠ cast normal form: 2 - 1 = 1 in ZMod p
    exact hsub0                                     -- fallback: simpa using hsub0
  have hp1 : p = 1 := Nat.dvd_one.mp hp_dvd1
  omega                                             -- contradicts hp.two_le; closes via False.elim
exact hinf (Set.finite_empty.subset hsub)
```

⚠ Do **not** copy the `p ∣ 3` / `Nat.prime_dvd_prime_iff_eq hp Nat.prime_three`
steps: `(2 : ZMod p) - 1 = 0` yields `p ∣ 1`, and there is no prime `1` to
conclude `p = 1` as a *prime* equality — the contradiction with `hp.two_le`
(or `hp.ne_one`) is the finish. (Keeping the template `⊆ {3}` also works by
`exfalso`, but `⊆ ∅` is the true statement and cleaner.)
Cast-normal-form risk: `norm_num at hsub0` must turn `(2 : ZMod p) - 1 = 0`
into `((1 : ℕ) : ZMod p) = 0`; if the simp normal forms mismatch, use
`simpa using hsub0` or `exact_mod_cast hsub0` as fallback (same issue as §4.3).

### 4.3 `k = -1`: `admissibleTwoPrimes (-1) = {3}` — F6 (exceptional prime `5 ↦ 3`)

Completeness for the iff needs only `⊆ {3}`; equality is verified at the end.

**Subset.** Let `p ∈ admissibleTwoPrimes (-1)`, so `p` prime, `2 < p`,
`¬ (p : ℤ) ∣ -1`, and `orderOf ((-1 : ℤ) : ZMod p) = orderOf (2 : ZMod p)`.

1. `hneg1_ne1 : ((-1 : ℤ) : ZMod p) ≠ 1` — copy base-4 lines 413–423 verbatim
   (base-independent): if `-1 = 1` in `ZMod p` then `(2 : ZMod p) = 0`, so
   `p ∣ 2`, so `p = 2`, contradicting `2 < p`.
2. `hneg1_sq : ((-1 : ℤ) : ZMod p) ^ 2 = 1 := by norm_num` — unchanged.
3. `hord_neg1 : orderOf ((-1 : ℤ) : ZMod p) = 2` — copy base-4 lines 425–438
   verbatim (base-independent): `dvd_antisymm` from `orderOf_dvd_iff_pow_eq_one.mpr hneg1_sq`,
   positivity via `Ne.isUnit`/`orderOf_pos`, and `≠ 1` from step 1 via
   `pow_orderOf_eq_one` + `pow_one`.
4. Rewrite `hord_neg1` in the hypothesis: `2 = orderOf (2 : ZMod p)`. Hence

   ```lean
   have h2_2 : (2 : ZMod p) ^ 2 = 1 := by
     have h := pow_orderOf_eq_one (2 : ZMod p)
     rwa [← hord] at h        -- hord : 2 = orderOf (2 : ZMod p) after step 3 rewrite
   ```

5. ⚠ **Deduction changes from `p ∣ 15` to `p ∣ 3`, and the elimination branch
   disappears.** Base 4: `4 ^ 2 ≡ 1 ⇒ p ∣ 15 ⇒ p = 3 ∨ p = 5`, then eliminate
   `p = 3` because `ord_3(4) = 1 ≠ 2` (lines 456–457). Base 2:
   `2 ^ 2 ≡ 1 [ZMOD p] ⇒ ((3 : ℕ) : ZMod p) = 0 ⇒ p ∣ 3`, and primality gives
   `p = 3` immediately:

   ```lean
   have h3 : p ∣ 3 := by
     rw [← ZMod.natCast_eq_zero_iff]
     have hsub0 : (2 : ZMod p) ^ 2 - 1 = 0 := sub_eq_zero.mpr h2_2
     norm_num at hsub0        -- ⚠ cast normal form: (2:ZMod p)^2 - 1 = ((3:ℕ):ZMod p); fallback simpa/exact_mod_cast
     exact hsub0
   exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3   -- p = 3, i.e. p ∈ {3}
   ```

   There is no `rcases hp.dvd_mul`, no `p = 5` case, and no computation of
   `orderOf (4 : ZMod 3)`. Intuition: base 4's exceptional prime is `5`
   because `4 ≡ -1 [MOD 5]`; base 2's is `3` because `2 ≡ -1 [MOD 3]`.
   (Symmetrically, `3` fails base 4 since `ord_3(4) = 1`, and `5` fails base 2
   since `ord_5(2) = 4 ≠ 2`.)

   Finish: `exact hinf ((Set.finite_singleton 3).subset hsub)`.

**Membership (for equality `= {3}`).** Show `3 ∈ admissibleTwoPrimes (-1)`:

- `Nat.prime_three`, `2 < 3` by `decide`/`norm_num`.
- `¬ (3 : ℤ) ∣ -1` by `decide` (Int divisibility is decidable) or `norm_num`.
- Orders: `((-1 : ℤ) : ZMod 3) = (2 : ZMod 3)` by `decide`, and
  `orderOf (2 : ZMod 3) = 2` by the concrete version of step 3:
  `(2 : ZMod 3) ^ 2 = 1` and `(2 : ZMod 3) ≠ 1` both by `decide`, then
  `Nat.dvd_antisymm (orderOf_dvd_iff_pow_eq_one.mpr …)` with positivity from
  `(2 : ZMod 3) ≠ 0` (`Ne.isUnit`/`orderOf_pos` pattern) and `≠ 1` exclusion.
  ⚠ Do not use `native_decide` (kernel verification required); `decide` on
  `ZMod 3` equalities is fine, but `orderOf` itself is not computed by `decide` —
  use the `dvd_antisymm` route above. Hence
  `orderOf ((-1 : ℤ) : ZMod 3) = 2 = orderOf (2 : ZMod 3)`.

Therefore `admissibleTwoPrimes (-1) = {3}` exactly (subset + membership).

### 4.4 Assembly

```lean
theorem admissibleTwoPrimes_infinite_iff (k : ℤ) :
    (admissibleTwoPrimes k).Infinite ↔ k ≠ 0 ∧ k ≠ 1 ∧ k ≠ -1 := by
  constructor
  · intro hinf; exact ⟨fun h => by subst h; …, fun h => by subst h; …, fun h => by subst h; …⟩
  · rintro ⟨hk0, hk1, hkm1⟩; exact admissibleTwoPrimes_infinite hk0 hk1 hkm1
```

---

## 5. Flag register — every step that does NOT mechanically port

| Flag | Location | Base-4 → Base-2 change | Severity |
|---|---|---|---|
| F1 | Setup (`hc_ge7`) | `7 ≤ |1-4k|` is false: `k=2 ⇒ |1-2k|=3`. Use `hc_ge3 : 3 ≤ c.natAbs`. | Compile-breaking if copied |
| F2 | Part 1 & Part 3 `p=2` | Exponent slack `2q ↦ q`: need `a ≤ q` and `a + 1 ≤ q` from `a < q` (equality allowed via non-strict `Nat.pow_dvd_pow`). Delete all `4^q = 2^(2q)` rewrites. | **Riskiest** (see §6) |
| F3 | Size step | `q < 2^q ≤ 4^q`, `q+1 ≤ 4^q` chain collapses to `D + \|k\| < q < 2^q` then cast. | Easy, but copy-paste fails |
| F4 | Part 4 nonzero | Bounds `5-5k / 3+3k ≤ -5/-3` become `3-3k / 1+k ≤ -3/-1`; second branch sharp at excluded `k=-1` (value `0`). Also `Q0` second component `4-k-… ↦ 2-k-…`. | Tight margin 1 |
| F5 | Part 5 `hpk`; `(2:ZMod p)≠0` | `not_dvd_k_of_dvd_four_pow_sub` inapplicable: prove `not_dvd_k_of_dvd_two_pow_sub` (§1.3). `(4:ZMod p)≠0` via `2^2` trick inverts to direct `(2:ZMod p)≠0`. Phase15's private helper may not be importable — reprove inline. | New lemma required |
| F6 | Converse `k=1`, `k=-1` | `k=1`: `p∣3⇒p=3` becomes `p∣1⇒` contradiction; set is `∅` not `{3}`. `k=-1`: `p∣15`, `p∈{3,5}` minus `3` becomes `p∣3`, `p=3` directly; exceptional prime `5 ↦ 3`; no elimination branch. Numeral cast normal forms (`2-1=1`, `2^2-1=3` in `ZMod p`) need `norm_num`/`simpa` care. | False statements if copied |

Mechanical (copy with `4 ↦ 2`, `1-4k ↦ 1-2k`, lemma renames only):
Euler/totient blocks in both helpers; Dirichlet setup and `M ∣ q+1`;
Part 2 Finset induction and `D` combination; odd-prime case of Part 3;
Part 4b product ≡ 1 extraction; `hnot_q_dvd_p1`, coprimality of orders,
`orderOf_pow'` finish; converse `k=0`; `hneg1_ne1`, `hneg1_sq`, `hord_neg1`
verbatim. Helper 1's coprimality cancellation is strictly simpler for base 2
(`IsCoprime · 2` vs `IsCoprime · 4`, no `2^2` packaging).

## 6. Riskiest step

**Part 3, `p = 2` case (F2).** It is the only place where the proof's
inequality budget is spent down to equality: base 4 had
`a + 1 ≤ 2q` with a full factor of 2 to spare, while base 2 needs
`a + 1 ≤ q`, which holds only because `Q0` contains the component `a`
giving `hq_gt_a : a < q`, and only because `Nat.pow_dvd_pow` permits
`a + 1 = q`. A copied `2 * q` exponent, a weakened `a ≤ q` component in
`Q0`, or a strict `<` divisibility lemma silently breaks the contradiction
`2^(a+1) ∣ k` vs `v₂(k) = a`. (Runner-up: Part 4 nonzero, F4, margin exactly
`1` at `k = -2`, and genuinely false at the excluded `k = -1`.)

Boundary sanity checks (mental arithmetic, `D = 2^a·|c|`, Part 4 value `2-k-D`):
`k=2`: `c=-3, a=1, D=6`, value `-6`; `k=-2`: `c=5, a=1, D=10`, value `-6`;
`k=-3`: `c=7, a=0, D=7`, value `-2` (bound `1+k` attained);
`k=3`: `c=-5, a=0, D=5`, value `-6`. All nonzero as required, with `k=-3`
confirming the `1+k` bound is attained but still `< 0`.
