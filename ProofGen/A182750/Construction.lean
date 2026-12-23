import ProofGen.A182750.Statement
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-!
# OEIS A182750 — Complete Formalization of Lemmas 1–5 and Main Theorem

This module proves:
1. **Lemma 1 (`greedy_factorization`)** — unconditional: for every nonsquarefree `n ≠ 4`
   and every prime `q` with `q ^ 2 ∣ n`, there exists `f : ℕ → ℕ` such that
   - `∏ p ∈ n.primeFactors, f p = n / q`,
   - `∀ p ∈ n.primeFactors, n.factorization p + 1 ≤ f p`,
   - `∀ p ∈ n.primeFactors, p ≠ q → p ≤ (n / q) / f p`.
   *(Includes the repaired `q > p` subcase in the proof of `C_p ≥ p`, e.g. `n = 18, q = 3, p = 2`.)*
2. **Lemma 2 (`B_props`)** — unconditional: `B = ∏ p ∈ n.primeFactors, p ^ (f p - 1)` satisfies
   `n ∣ B`, `B.divisors.card = n / q`, and `B.primeFactors = n.primeFactors`.
3. **Lemma 3 (`log_B_lt_half_n`)** — unconditional: `Real.log B < (n : ℝ) / 2`.
4. **Lemma 4 (`X_bounds`)** — unconditional: for `X = (10 ^ (n - 1) / B) ^ (1 / (q - 1))`,
   `(n : ℝ) < X`, `q ≤ 13 → 25 ≤ X`, and `17 ≤ q → 1.8 * q < Real.log X ∧ 30.6 ≤ Real.log X`.
5. **Lemma 5**:
   - `exists_suitable_prime_bertrand` — **unconditional** for `q = 2` and `q = 3` via Mathlib's
     Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`).
   - `exists_suitable_prime` — from `NaguraHypothesis` (`q ≤ 13`) and `DusartHypothesis` (`q ≥ 17`).
6. **Main Theorems**:
   - `a_pos_of_prime_in_interval` — unconditional given a prime in `(X, X * 10 ^ (1 / (q - 1)))`.
   - `a_pos_of_sq_dvd_two_or_three` — **unconditional**: `0 < a n` for every `n ≠ 4` with `4 ∣ n ∨ 9 ∣ n`.
   - `a182750_of_nagura_dusart` — `NaguraHypothesis → DusartHypothesis → A182750Conjecture`.
-/

namespace ProofGen.A182750

open Nat Real BigOperators

/-! ### Helper: Taking the shortest prefix whose product reaches a target -/

/-- Take elements from the front of `pool` one at a time until their product is `≥ target`
(or `pool` runs out). Returns `(chunk, rest)`. -/
def takeProd (target : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | x :: xs =>
    if 1 ≥ target then ([], x :: xs)
    else
      let rec go (acc : ℕ) (taken : List ℕ) : List ℕ → List ℕ × List ℕ
        | [] => (taken, [])
        | y :: ys =>
          let acc' := acc * y
          let taken' := taken ++ [y]
          if acc' ≥ target then (taken', ys)
          else go acc' taken' ys
      go 1 [] (x :: xs)

/-- Simpler recursive specification: `takeProdAux acc target pool` takes from `pool` until
`acc * chunk.prod ≥ target`. -/
def takeProdAux (acc target : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | x :: xs =>
    if target ≤ acc then ([], x :: xs)
    else
      let res := takeProdAux (acc * x) target xs
      (x :: res.1, res.2)

theorem takeProdAux_append (acc target : ℕ) (pool : List ℕ) :
    (takeProdAux acc target pool).1 ++ (takeProdAux acc target pool).2 = pool := by
  induction pool generalizing acc with
  | nil => simp [takeProdAux]
  | cons x xs ih =>
    unfold takeProdAux
    split_ifs
    · rfl
    · simp [ih (acc * x)]

theorem takeProdAux_spec (acc target : ℕ) (pool : List ℕ)
    (hall : ∀ x ∈ pool, 2 ≤ x)
    (hlen : target ≤ acc * 2 ^ pool.length) :
    target ≤ acc * (takeProdAux acc target pool).1.prod := by
  induction pool generalizing acc with
  | nil => simpa [takeProdAux] using hlen
  | cons x xs ih =>
    unfold takeProdAux
    split_ifs with h
    · simpa using h
    · have hx2 : 2 ≤ x := hall x (by simp)
      have hxs : ∀ y ∈ xs, 2 ≤ y := fun y hy => hall y (by simp [hy])
      have hlen' : target ≤ (acc * x) * 2 ^ xs.length := by
        calc target ≤ acc * 2 ^ (x :: xs).length := hlen
          _ = acc * 2 * 2 ^ xs.length := by simp [pow_succ]; ring
          _ ≤ acc * x * 2 ^ xs.length := by gcongr
      have := ih (acc * x) hxs hlen'
      simpa [mul_assoc] using this

theorem takeProdAux_length_le (acc target k : ℕ) (pool : List ℕ)
    (hall : ∀ x ∈ pool, 2 ≤ x)
    (hacc : 1 ≤ acc)
    (htarg : target ≤ acc * 2 ^ k) :
    (takeProdAux acc target pool).1.length ≤ k := by
  induction pool generalizing acc k with
  | nil => simp [takeProdAux]
  | cons x xs ih =>
    unfold takeProdAux
    split_ifs with h
    · simp
    · cases k with
      | zero =>
        simp at htarg
        exact absurd htarg (not_le.mpr (lt_of_not_ge h))
      | succ k' =>
        have hx2 : 2 ≤ x := hall x (by simp)
        have hxs : ∀ y ∈ xs, 2 ≤ y := fun y hy => hall y (by simp [hy])
        have hacc' : 1 ≤ acc * x := by nlinarith
        have htarg' : target ≤ (acc * x) * 2 ^ k' := by
          calc target ≤ acc * 2 ^ (k' + 1) := htarg
            _ = acc * 2 * 2 ^ k' := by rw [pow_succ]; ring
            _ ≤ acc * x * 2 ^ k' := by gcongr
        have := ih (acc * x) k' hxs hacc' htarg'
        simp; omega

/-- Helper: `e + 1 ≤ 2 ^ e` for all `e : ℕ`. -/
theorem add_one_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ]
    omega

/-- Helper: `e + 1 ≤ 2 ^ (e - 1)` for all `e ≥ 3`. -/
theorem add_one_le_two_pow_pred {e : ℕ} (he : 3 ≤ e) : e + 1 ≤ 2 ^ (e - 1) := by
  induction e with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk; norm_num
    · have hk3 : 3 ≤ k := by omega
      have hih := ih hk3
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
        ring
      change k + 2 ≤ 2 ^ k
      omega

/-- Helper: run `takeProdAux 1 (e p + 1)` greedily for each `p` in `bins`.
Returns `(chunks, rest)` where `chunks` maps each `p` to its contiguous block. -/
def greedyRun (e : ℕ → ℕ) : List ℕ → List ℕ → List (ℕ × List ℕ) × List ℕ
  | [], pool => ([], pool)
  | p :: ps, pool =>
    let pair := takeProdAux 1 (e p + 1) pool
    let sub := greedyRun e ps pair.2
    ((p, pair.1) :: sub.1, sub.2)

/-- Concatenation of all chunks followed by `rest` equals `pool`. -/
theorem greedyRun_flatten (e : ℕ → ℕ) (bins pool : List ℕ) :
    ((greedyRun e bins pool).1.flatMap Prod.snd) ++ (greedyRun e bins pool).2 = pool := by
  induction bins generalizing pool with
  | nil => simp [greedyRun]
  | cons p ps ih =>
    unfold greedyRun
    simp only [List.flatMap_cons, List.append_assoc]
    rw [ih (takeProdAux 1 (e p + 1) pool).2]
    exact takeProdAux_append 1 (e p + 1) pool

theorem greedyRun_keys (e : ℕ → ℕ) (bins pool : List ℕ) :
    (greedyRun e bins pool).1.map Prod.fst = bins := by
  induction bins generalizing pool with
  | nil => simp [greedyRun]
  | cons p ps ih =>
    unfold greedyRun
    simp [ih]

/-- Key structural invariant of `greedyRun`:
if `pool` has all elements `≥ 2` and `pool.length ≥ (∑ p ∈ bins.toFinset, e p) + r`
(with `bins.Nodup`), then:
1. every chunk `(p, c)` satisfies `e p + 1 ≤ c.prod` and `c.length ≤ e p`,
2. `rest.length ≥ r`. -/
theorem greedyRun_spec (e : ℕ → ℕ) (bins pool : List ℕ) (r : ℕ)
    (hnodup : bins.Nodup)
    (hall : ∀ x ∈ pool, 2 ≤ x)
    (hlen : (bins.map e).sum + r ≤ pool.length) :
    (∀ pc ∈ (greedyRun e bins pool).1, e pc.1 + 1 ≤ pc.2.prod ∧ pc.2.length ≤ e pc.1) ∧
    r ≤ (greedyRun e bins pool).2.length := by
  induction bins generalizing pool with
  | nil =>
    simp [greedyRun] at hlen ⊢
    exact hlen
  | cons p ps ih =>
    unfold greedyRun
    rw [List.nodup_cons] at hnodup
    have hsum : e p + (ps.map e).sum + r ≤ pool.length := by simpa [add_assoc] using hlen
    set res := takeProdAux 1 (e p + 1) pool
    have happ : res.1 ++ res.2 = pool := takeProdAux_append 1 (e p + 1) pool
    have hlen_ep : e p ≤ pool.length := by omega
    have hprod_p : e p + 1 ≤ res.1.prod := by
      have h2 : e p + 1 ≤ 1 * 2 ^ pool.length := by
        calc e p + 1 ≤ 2 ^ e p := add_one_le_two_pow (e p)
          _ ≤ 2 ^ pool.length := Nat.pow_le_pow_right (by norm_num) hlen_ep
          _ = 1 * 2 ^ pool.length := by ring
      have := takeProdAux_spec 1 (e p + 1) pool hall h2
      simpa using this
    have hlen_p : res.1.length ≤ e p :=
      takeProdAux_length_le 1 (e p + 1) (e p) pool hall (by norm_num)
        (by simpa using add_one_le_two_pow (e p))
    have hall_rest : ∀ x ∈ res.2, 2 ≤ x := fun x hx =>
      hall x (by rw [← happ]; exact List.mem_append_right _ hx)
    have hlen_rest : (ps.map e).sum + r ≤ res.2.length := by
      have htot : res.1.length + res.2.length = pool.length := by
        rw [← List.length_append, happ]
      omega
    obtain ⟨ih_chunks, ih_rest⟩ := ih res.2 hnodup.2 hall_rest hlen_rest
    refine ⟨?_, ih_rest⟩
    intro pc hpc
    simp only [List.mem_cons] at hpc
    rcases hpc with rfl | hmem
    · exact ⟨hprod_p, hlen_p⟩
    · exact ih_chunks pc hmem

/-- Product of `greedyRun` chunks times `rest.prod` equals `pool.prod`. -/
theorem greedyRun_prod (e : ℕ → ℕ) (bins pool : List ℕ) :
    ((greedyRun e bins pool).1.map (fun pc => pc.2.prod)).prod * (greedyRun e bins pool).2.prod =
      pool.prod := by
  have h := congr_arg List.prod (greedyRun_flatten e bins pool)
  rw [List.prod_append] at h
  have hflat : ∀ (l : List (ℕ × List ℕ)),
      (l.flatMap Prod.snd).prod = (l.map (fun pc => pc.2.prod)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a as iha => simp only [List.flatMap_cons, List.prod_append, List.map_cons, List.prod_cons, iha]
  rw [hflat] at h
  exact h

/-- Lookup the chunk for `p` in `greedyRun` output; returns `[]` if absent. -/
def lookupChunk (chunks : List (ℕ × List ℕ)) (p : ℕ) : List ℕ :=
  match chunks.find? (fun pc => pc.1 == p) with
  | some pc => pc.2
  | none => []

theorem lookupChunk_mem {chunks : List (ℕ × List ℕ)} {p : ℕ}
    (hkeys : (chunks.map Prod.fst).Nodup) (hp : p ∈ chunks.map Prod.fst) :
    (p, lookupChunk chunks p) ∈ chunks := by
  induction chunks with
  | nil => simp at hp
  | cons pc pcs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hkeys hp
    unfold lookupChunk
    simp only [List.find?_cons]
    by_cases h : (pc.1 == p) = true
    · have heq : pc.1 = p := beq_iff_eq.mp h
      rw [h]
      simp only [List.mem_cons]
      left
      cases pc; simp_all
    · have hfalse : (pc.1 == p) = false := by cases hb : (pc.1 == p) <;> simp_all
      have hne : pc.1 ≠ p := fun heq => h (beq_iff_eq.mpr heq)
      rw [hfalse]
      have hp' : p ∈ pcs.map Prod.fst := hp.resolve_left (Ne.symm hne)
      simp only [List.mem_cons]
      right
      exact ih hkeys.2 hp'

/-- Helper: product of `lookupChunk chunks p |>.prod` over `p ∈ (chunks.map Prod.fst).toFinset`
equals `(chunks.map (fun pc => pc.2.prod)).prod`. -/
theorem prod_lookupChunk (chunks : List (ℕ × List ℕ))
    (hkeys : (chunks.map Prod.fst).Nodup) :
    ∏ p ∈ (chunks.map Prod.fst).toFinset, (lookupChunk chunks p).prod =
      (chunks.map (fun pc => pc.2.prod)).prod := by
  induction chunks with
  | nil => simp
  | cons pc pcs ih =>
    simp only [List.map_cons, List.nodup_cons, List.toFinset_cons] at hkeys ⊢
    rw [Finset.prod_insert (by simp [hkeys.1]), List.prod_cons]
    have hhead : lookupChunk (pc :: pcs) pc.1 = pc.2 := by
      unfold lookupChunk; simp
    have htail : ∀ p ∈ (pcs.map Prod.fst).toFinset,
        lookupChunk (pc :: pcs) p = lookupChunk pcs p := by
      intro p hp
      have hne : pc.1 ≠ p := fun heq => hkeys.1 (heq ▸ List.mem_toFinset.mp hp)
      unfold lookupChunk
      have hbeq : (pc.1 == p) = false := beq_false_of_ne hne
      simp [hbeq]
    rw [hhead, Finset.prod_congr rfl fun p hp => by rw [htail p hp]]
    rw [ih hkeys.2]

/-- If `pool` is sorted (`≤`), then in `greedyRun`, every element in an earlier chunk
is `≤` every element in any later chunk, and every element in any chunk is `≤` every element
in `rest`. -/
theorem greedyRun_sorted_blocks (e : ℕ → ℕ) (bins pool : List ℕ)
    (hsort : pool.Pairwise (· ≤ ·)) :
    (greedyRun e bins pool).1.Pairwise
      (fun a b => ∀ x ∈ a.2, ∀ y ∈ b.2, x ≤ y) ∧
    (∀ pc ∈ (greedyRun e bins pool).1, ∀ x ∈ pc.2, ∀ y ∈ (greedyRun e bins pool).2, x ≤ y) := by
  induction bins generalizing pool with
  | nil => simp [greedyRun]
  | cons p ps ih =>
    unfold greedyRun
    set res := takeProdAux 1 (e p + 1) pool
    have happ : res.1 ++ res.2 = pool := takeProdAux_append 1 (e p + 1) pool
    rw [← happ, List.pairwise_append] at hsort
    obtain ⟨ih_pw, ih_rest⟩ := ih res.2 hsort.2.1
    have hflat_sub : ∀ pc ∈ (greedyRun e ps res.2).1, ∀ y ∈ pc.2, y ∈ res.2 := by
      intro pc hpc y hy
      have hmem : y ∈ (greedyRun e ps res.2).1.flatMap Prod.snd :=
        List.mem_flatMap.mpr ⟨pc, hpc, hy⟩
      rw [← greedyRun_flatten e ps res.2]
      exact List.mem_append_left _ hmem
    have hrest_sub : ∀ y ∈ (greedyRun e ps res.2).2, y ∈ res.2 := by
      intro y hy
      rw [← greedyRun_flatten e ps res.2]
      exact List.mem_append_right _ hy
    refine ⟨?_, ?_⟩
    · rw [List.pairwise_cons]
      refine ⟨fun b hb x hx y hy => hsort.2.2 x hx y (hflat_sub b hb y hy), ih_pw⟩
    · intro pc hpc x hx y hy
      simp only [List.mem_cons] at hpc
      rcases hpc with rfl | hmem
      · exact hsort.2.2 x hx y (hrest_sub y hy)
      · exact ih_rest pc hmem x hx y hy

/-- Count of `z` in `pool` equals sum of counts across chunks plus count in `rest`. -/
theorem greedyRun_count (e : ℕ → ℕ) (bins pool : List ℕ) (z : ℕ) :
    ((greedyRun e bins pool).1.map (fun pc => pc.2.count z)).sum +
      (greedyRun e bins pool).2.count z = pool.count z := by
  have h := congr_arg (fun l : List ℕ => l.count z) (greedyRun_flatten e bins pool)
  rw [List.count_append] at h
  have hflat : ∀ (l : List (ℕ × List ℕ)),
      (l.flatMap Prod.snd).count z = (l.map (fun pc => pc.2.count z)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as iha =>
      simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, iha]
  rw [hflat] at h
  exact h

/-- **Lemma 1 (Greedy factorization of `N = n / q`):**
For every nonsquarefree positive integer `n ≠ 4` and every prime `q` with `q ^ 2 ∣ n`,
there exists a function `f : ℕ → ℕ` such that:
1. `∏ p ∈ n.primeFactors, f p = n / q`,
2. `∀ p ∈ n.primeFactors, n.factorization p + 1 ≤ f p`,
3. `∀ p ∈ n.primeFactors, p ≠ q → p ≤ (n / q) / f p`. -/
theorem greedy_factorization {n q : ℕ} (hn0 : 0 < n) (hn4 : n ≠ 4)
    (hq : q.Prime) (hq2 : q ^ 2 ∣ n) :
    ∃ f : ℕ → ℕ,
      (∏ p ∈ n.primeFactors, f p = n / q) ∧
      (∀ p ∈ n.primeFactors, n.factorization p + 1 ≤ f p) ∧
      (∀ p ∈ n.primeFactors, p ≠ q → p ≤ (n / q) / f p) := by
  set e : ℕ → ℕ := fun p => n.factorization p
  have hq_mem : q ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hq, dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq2, hn0.ne'⟩
  have heq_ge2 : 2 ≤ e q := by
    have : q ^ 2 ∣ n := hq2
    have hpow := (hq.pow_dvd_iff_le_factorization hn0.ne').mp this
    exact hpow
  set N := n / q
  have hN_mul : q * N = n := Nat.mul_div_cancel' (dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq2)
  have hN_pos : 0 < N := by
    have : 0 < q * N := hN_mul.symm ▸ hn0
    exact Nat.pos_of_mul_pos_left this
  -- Build the sorted multiset (list) of prime factors of N.
  set pool : List ℕ := N.primeFactorsList.mergeSort (· ≤ ·)
  have hpool_perm : pool.Perm N.primeFactorsList := List.mergeSort_perm N.primeFactorsList (· ≤ ·)
  have hpool_sort : pool.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
      (fun a b => by simp; omega)
      N.primeFactorsList).imp (by intro a b h; simpa using h)
  have hpool_prod : pool.prod = N := by
    rw [hpool_perm.prod_eq]
    exact Nat.prod_primeFactorsList hN_pos.ne'
  have hpool_all : ∀ x ∈ pool, 2 ≤ x := by
    intro x hx
    have : x ∈ N.primeFactorsList := hpool_perm.subset hx
    exact (Nat.prime_of_mem_primeFactorsList this).two_le
  have hcount_eq_fac : ∀ p : ℕ, N.primeFactorsList.count p = N.factorization p := fun p =>
    Nat.primeFactorsList_count_eq
  have hpool_count : ∀ p : ℕ, pool.count p = if p = q then e q - 1 else e p := by
    intro p
    rw [hpool_perm.count_eq, hcount_eq_fac p]
    have hfac_eq : n.factorization = (q * N).factorization := by rw [hN_mul]
    rw [Nat.factorization_mul hq.ne_zero hN_pos.ne'] at hfac_eq
    have hp := congr_arg (fun g => g p) hfac_eq
    simp only [Finsupp.add_apply, hq.factorization, Finsupp.single_apply] at hp
    change N.factorization p = if p = q then n.factorization q - 1 else n.factorization p
    split_ifs with hpq
    · subst hpq; change N.factorization p = n.factorization p - 1; simp at hp; omega
    · simp [Ne.symm hpq] at hp; omega
  -- Bins: prime factors of n other than q, sorted in DECREASING order.
  set S : Finset ℕ := n.primeFactors.erase q
  set bins : List ℕ := S.sort (· ≥ ·)
  have hbins_nodup : bins.Nodup := Finset.sort_nodup S (· ≥ ·)
  have hbins_toFinset : bins.toFinset = S := by
    ext p; simp [bins]
  have hbins_sort : bins.Pairwise (· ≥ ·) := Finset.pairwise_sort S (· ≥ ·)
  have hbins_mem : ∀ p, p ∈ bins ↔ p ∈ S := fun p => Finset.mem_sort (· ≥ ·)
  have hpool_len : (bins.map e).sum + (e q - 1) ≤ pool.length := by
    have hsum_eq : (bins.map e).sum = ∑ p ∈ S, e p := by
      rw [← List.sum_toFinset (f := e) hbins_nodup, hbins_toFinset]
    have htot_eq : pool.length = N.primeFactorsList.length := hpool_perm.length_eq
    have hsum_all : ∑ p ∈ n.primeFactors, N.factorization p = N.primeFactorsList.length := by
      have hcount_sum : ∑ p ∈ N.primeFactors, N.primeFactorsList.count p = N.primeFactorsList.length := by
        have hsub : N.primeFactorsList.toFinset = N.primeFactors := by
          ext p; simp [Nat.mem_primeFactors, hN_pos.ne']
        rw [← hsub]
        exact List.sum_toFinset_count_eq_length N.primeFactorsList
      have hsub_pf : N.primeFactors ⊆ n.primeFactors := by
        intro p hp
        rw [Nat.mem_primeFactors] at hp ⊢
        exact ⟨hp.1, dvd_trans hp.2.1 (hN_mul ▸ dvd_mul_left N q), hn0.ne'⟩
      calc ∑ p ∈ n.primeFactors, N.factorization p
          = ∑ p ∈ N.primeFactors, N.factorization p := by
            symm
            refine Finset.sum_subset hsub_pf fun p _ hnp => ?_
            rw [← Nat.support_factorization] at hnp
            exact Finsupp.notMem_support_iff.mp hnp
        _ = ∑ p ∈ N.primeFactors, N.primeFactorsList.count p := by
            refine Finset.sum_congr rfl fun p _ => (hcount_eq_fac p).symm
        _ = N.primeFactorsList.length := hcount_sum
    have hsplit : ∑ p ∈ n.primeFactors, N.factorization p =
        (∑ p ∈ S, e p) + (e q - 1) := by
      rw [← Finset.add_sum_erase n.primeFactors _ hq_mem]
      have hq_val : N.factorization q = e q - 1 := by
        rw [← hcount_eq_fac q, ← hpool_perm.count_eq, hpool_count]
        simp
      have hs_val : ∑ p ∈ S, N.factorization p = ∑ p ∈ S, e p := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hne : p ≠ q := Finset.ne_of_mem_erase hp
        rw [← hcount_eq_fac p, ← hpool_perm.count_eq, hpool_count]
        simp [hne]
      rw [hq_val, hs_val, add_comm]
    omega
  -- Run the greedy partition!
  set out := greedyRun e bins pool
  obtain ⟨hchunks_spec, hrest_len⟩ := greedyRun_spec e bins pool (e q - 1) hbins_nodup hpool_all hpool_len
  obtain ⟨hchunks_pw, hchunks_rest⟩ := greedyRun_sorted_blocks e bins pool hpool_sort
  have hkeys : out.1.map Prod.fst = bins := greedyRun_keys e bins pool
  have hkeys_nodup : (out.1.map Prod.fst).Nodup := hkeys.symm ▸ hbins_nodup
  -- Define f(p).
  let f : ℕ → ℕ := fun p => if p = q then out.2.prod else (lookupChunk out.1 p).prod
  -- Property 1: product equals N = n / q.
  have hprod_eq : ∏ p ∈ n.primeFactors, f p = N := by
    rw [← Finset.mul_prod_erase n.primeFactors f hq_mem]
    have hfq : f q = out.2.prod := by simp [f]
    have hfS : ∏ p ∈ S, f p = (out.1.map (fun pc => pc.2.prod)).prod := by
      have hcongr : ∏ p ∈ S, f p = ∏ p ∈ S, (lookupChunk out.1 p).prod := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have hne : p ≠ q := Finset.ne_of_mem_erase hp
        simp [f, hne]
      rw [hcongr, ← hbins_toFinset, ← hkeys, prod_lookupChunk out.1 hkeys_nodup]
    rw [hfq, hfS, mul_comm]
    exact (greedyRun_prod e bins pool).trans hpool_prod
  -- Helper: all elements of rest are ≥ 2.
  have hrest_all : ∀ x ∈ out.2, 2 ≤ x := fun x hx =>
    hpool_all x (by rw [← greedyRun_flatten e bins pool]; exact List.mem_append_right _ hx)
  have hrest_prod_ge : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 2 ^ l.length ≤ l.prod := by
    intro l hl
    induction l with
    | nil => norm_num
    | cons x xs ih =>
      simp only [List.length_cons, pow_succ, List.prod_cons]
      have hx := hl x (by simp)
      have hxs := ih (fun y hy => hl y (by simp [hy]))
      calc 2 ^ xs.length * 2 ≤ xs.prod * x := Nat.mul_le_mul hxs hx
        _ = x * xs.prod := mul_comm _ _
  -- Property 2: e p + 1 ≤ f p for all p ∈ n.primeFactors.
  have hge : ∀ p ∈ n.primeFactors, e p + 1 ≤ f p := by
    intro p hp
    by_cases hpq : p = q
    · rw [hpq]
      simp only [f, ↓reduceIte]
      by_cases he3 : 3 ≤ e q
      · calc e q + 1 ≤ 2 ^ (e q - 1) := add_one_le_two_pow_pred he3
          _ ≤ 2 ^ out.2.length := Nat.pow_le_pow_right (by norm_num) hrest_len
          _ ≤ out.2.prod := hrest_prod_ge out.2 hrest_all
      · have he2 : e q = 2 := by omega
        rw [he2]
        by_contra hlt; push Not at hlt
        have hlen_ge1 : 1 ≤ out.2.length := by
          calc 1 = e q - 1 := by omega
            _ ≤ out.2.length := hrest_len
        have hprod_le2 : out.2.prod ≤ 2 := by omega
        have hprod_ge2 : 2 ≤ out.2.prod := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ out.2.length := Nat.pow_le_pow_right (by norm_num) hlen_ge1
            _ ≤ out.2.prod := hrest_prod_ge out.2 hrest_all
        have hrest_eq2 : out.2 = [2] := by
          cases h2 : out.2 with
          | nil => simp [h2] at hlen_ge1
          | cons y ys =>
            rw [h2] at hprod_le2 hprod_ge2 hrest_all
            have hy2 : 2 ≤ y := hrest_all y (by simp)
            cases ys with
            | nil =>
              simp [List.prod_cons] at hprod_le2 hprod_ge2
              have hy : y = 2 := by omega
              simp [hy]
            | cons z zs =>
              have hz2 : 2 ≤ z := hrest_all z (by simp)
              have : 4 ≤ y * (z * zs.prod) := by
                have hzs1 : 1 ≤ zs.prod := List.one_le_prod_of_one_le
                  (fun w hw => by have := hrest_all w (by simp [hw]); omega)
                have hzzs : 2 ≤ z * zs.prod := by nlinarith
                nlinarith
              simp [List.prod_cons] at hprod_le2; omega
        -- Every element of pool is ≤ 2, hence = 2!
        have hall_eq2 : ∀ x ∈ pool, x = 2 := by
          intro x hx
          have h2le : 2 ≤ x := hpool_all x hx
          rw [← greedyRun_flatten e bins pool, List.mem_append] at hx
          have hxle2 : x ≤ 2 := by
            rcases hx with hfl | hr
            · obtain ⟨pc, hpc, hxpc⟩ := List.mem_flatMap.mp hfl
              have h2mem : (2 : ℕ) ∈ out.2 := by rw [hrest_eq2]; simp
              exact hchunks_rest pc hpc x hxpc 2 h2mem
            · rw [hrest_eq2] at hr; simp at hr; omega
          omega
        -- Therefore q = 2 and S = ∅, so n = 4!
        have hq_in_pool : q ∈ pool := by
          have : 0 < pool.count q := by rw [hpool_count]; simp; omega
          exact List.count_pos_iff.mp this
        have hq_eq2 : q = 2 := hall_eq2 q hq_in_pool
        have hS_empty : S = ∅ := by
          by_contra hne
          obtain ⟨r, hr⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          have hr_ne : r ≠ q := Finset.ne_of_mem_erase hr
          have hr_mem : r ∈ n.primeFactors := Finset.mem_of_mem_erase hr
          have her_pos : 1 ≤ e r :=
            Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hr_mem) hn0.ne'
              (Nat.dvd_of_mem_primeFactors hr_mem)
          have hr_in_pool : r ∈ pool := by
            have : 0 < pool.count r := by rw [hpool_count]; simp [hr_ne]; omega
            exact List.count_pos_iff.mp this
          have hr_eq2 : r = 2 := hall_eq2 r hr_in_pool
          exact hr_ne (hr_eq2.trans hq_eq2.symm)
        have hpf_eq : n.primeFactors = {2} := by
          ext r
          constructor
          · intro hr
            by_cases hrq : r = q
            · simp [hrq, hq_eq2]
            · exfalso
              have : r ∈ S := Finset.mem_erase.mpr ⟨hrq, hr⟩
              simp [hS_empty] at this
          · intro hr; simp at hr; rw [hr, ← hq_eq2]; exact hq_mem
        have hn_eq4 : n = 4 := by
          rw [← Nat.prod_factorization_pow_eq_self hn0.ne']
          change (∏ p ∈ n.factorization.support, p ^ n.factorization p) = 4
          rw [Nat.support_factorization, hpf_eq, Finset.prod_singleton, ← hq_eq2]
          change q ^ e q = 4
          rw [he2, hq_eq2]
          norm_num
        exact hn4 hn_eq4
    · simp only [f, hpq, ↓reduceIte]
      have hmem_bins : p ∈ bins := (hbins_mem p).mpr (Finset.mem_erase.mpr ⟨hpq, hp⟩)
      have hmem_out : (p, lookupChunk out.1 p) ∈ out.1 :=
        lookupChunk_mem hkeys_nodup (hkeys.symm ▸ hmem_bins)
      exact (hchunks_spec _ hmem_out).1
  -- Property 3: p ≤ N / f p for all p ∈ n.primeFactors with p ≠ q.
  have hC_ge : ∀ p ∈ n.primeFactors, p ≠ q → p ≤ N / f p := by
    intro p hp hpq
    have hmem_S : p ∈ S := Finset.mem_erase.mpr ⟨hpq, hp⟩
    have hmem_bins : p ∈ bins := (hbins_mem p).mpr hmem_S
    have hmem_out : (p, lookupChunk out.1 p) ∈ out.1 :=
      lookupChunk_mem hkeys_nodup (hkeys.symm ▸ hmem_bins)
    set cp := lookupChunk out.1 p
    have hfp_eq : f p = cp.prod := by simp [f, hpq, cp]
    have hcp_len : cp.length ≤ e p := (hchunks_spec (p, cp) hmem_out).2
    -- Helper: if some prime r ≥ p occurs outside block p (either in another chunk or in rest),
    -- then r ∣ N / f p, so p ≤ r ≤ N / f p!
    have hdiv_of_outside : ∀ r : ℕ, p ≤ r →
        (r ∈ out.2 ∨ ∃ pc ∈ out.1, pc.1 ≠ p ∧ r ∈ pc.2) → p ≤ N / f p := by
      intro r hpr houtside
      have hN_eq : N = f p * (∏ x ∈ n.primeFactors.erase p, f x) := by
        rw [← hprod_eq, ← Finset.mul_prod_erase n.primeFactors f hp]
      have hfp_pos : 0 < f p := lt_of_lt_of_le (by omega) (hge p hp)
      have hdiv_eq : N / f p = ∏ x ∈ n.primeFactors.erase p, f x := by
        rw [hN_eq, Nat.mul_div_cancel_left _ hfp_pos]
      rw [hdiv_eq]
      have hprod_pos : 0 < ∏ x ∈ n.primeFactors.erase p, f x :=
        Finset.prod_pos fun x hx =>
          lt_of_lt_of_le (by omega) (hge x (Finset.mem_of_mem_erase hx))
      have hr_dvd : r ∣ ∏ x ∈ n.primeFactors.erase p, f x := by
        rcases houtside with hr_rest | ⟨pc, hpc, hne, hr_pc⟩
        · have h1 : r ∣ out.2.prod := List.dvd_prod hr_rest
          have h2 : out.2.prod ∣ ∏ x ∈ n.primeFactors.erase p, f x := by
            rw [← Finset.mul_prod_erase (n.primeFactors.erase p) f
              (Finset.mem_erase.mpr ⟨hpq.symm, hq_mem⟩)]
            simp [f]
          exact dvd_trans h1 h2
        · have hpc_mem_bins : pc.1 ∈ bins := by
            rw [← hkeys]; exact List.mem_map.mpr ⟨pc, hpc, rfl⟩
          have hpc_mem_S : pc.1 ∈ S := (hbins_mem pc.1).mp hpc_mem_bins
          have hpc_ne_q : pc.1 ≠ q := Finset.ne_of_mem_erase hpc_mem_S
          have hpc_mem_pf : pc.1 ∈ n.primeFactors := Finset.mem_of_mem_erase hpc_mem_S
          have hpc_eq : lookupChunk out.1 pc.1 = pc.2 := by
            have hm := lookupChunk_mem hkeys_nodup (hkeys.symm ▸ hpc_mem_bins)
            have hnod := List.pairwise_map.mp hkeys_nodup
            have : ∀ l : List (ℕ × List ℕ), (l.map Prod.fst).Nodup →
                ∀ a b, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
              intro l hl
              induction l with
              | nil => intro _ _ ha; simp at ha
              | cons c cs ihc =>
                simp only [List.map_cons, List.nodup_cons] at hl
                intro a b ha hb hab
                simp only [List.mem_cons] at ha hb
                rcases ha with rfl | ha <;> rcases hb with rfl | hb
                · rfl
                · exfalso; exact hl.1 (hab ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
                · exfalso; exact hl.1 (hab.symm ▸ List.mem_map.mpr ⟨a, ha, rfl⟩)
                · exact ihc hl.2 a b ha hb hab
            have heq := this out.1 hkeys_nodup (pc.1, lookupChunk out.1 pc.1) pc hm hpc rfl
            exact congr_arg Prod.snd heq
          have h1 : r ∣ f pc.1 := by
            rw [show f pc.1 = (lookupChunk out.1 pc.1).prod by simp [f, hpc_ne_q], hpc_eq]
            exact List.dvd_prod hr_pc
          have h2 : f pc.1 ∣ ∏ x ∈ n.primeFactors.erase p, f x :=
            Finset.dvd_prod_of_mem f (Finset.mem_erase.mpr ⟨hne, hpc_mem_pf⟩)
          exact dvd_trans h1 h2
      exact le_trans hpr (Nat.le_of_dvd hprod_pos hr_dvd)
    -- Case split on whether all e p copies of p are inside cp.
    by_cases hlt : cp.count p < e p
    · -- Some copy of p lies outside cp!
      have htot : (out.1.map (fun pc => pc.2.count p)).sum + out.2.count p = e p := by
        rw [greedyRun_count, hpool_count]; simp [hpq]
      apply hdiv_of_outside p le_rfl
      by_cases hrest_p : 0 < out.2.count p
      · left; exact List.count_pos_iff.mp hrest_p
      · right
        have hcp_le_sum : cp.count p < (out.1.map (fun pc => pc.2.count p)).sum := by omega
        -- Find a chunk pc ∈ out.1 with pc.1 ≠ p and pc.2.count p > 0.
        have hex : ∀ (l : List (ℕ × List ℕ)), (l.map Prod.fst).Nodup →
            (p, cp) ∈ l → cp.count p < (l.map (fun pc => pc.2.count p)).sum →
            ∃ pc ∈ l, pc.1 ≠ p ∧ 0 < pc.2.count p := by
          intro l hl hmem hsum
          induction l with
          | nil => simp at hmem
          | cons a as iha =>
            simp only [List.map_cons, List.nodup_cons, List.sum_cons, List.mem_cons] at hl hsum hmem
            rcases hmem with rfl | hmem'
            · dsimp only at hsum
              have hpos : 0 < (as.map (fun pc => pc.2.count p)).sum := by omega
              have hmem_as : ∀ (m : List (ℕ × List ℕ)),
                  0 < (m.map (fun pc => pc.2.count p)).sum →
                  ∃ pc ∈ m, 0 < pc.2.count p := by
                intro m hm
                induction m with
                | nil => simp at hm
                | cons b bs ihb =>
                  simp only [List.map_cons, List.sum_cons] at hm
                  by_cases hb : 0 < b.2.count p
                  · exact ⟨b, by simp, hb⟩
                  · obtain ⟨pc, hpc, hpc_pos⟩ := ihb (by omega)
                    exact ⟨pc, by simp [hpc], hpc_pos⟩
              obtain ⟨pc, hpc, hpc_pos⟩ := hmem_as as hpos
              have hne : pc.1 ≠ p := fun heq => hl.1 (heq ▸ List.mem_map.mpr ⟨pc, hpc, rfl⟩)
              exact ⟨pc, by simp [hpc], hne, hpc_pos⟩
            · by_cases ha : 0 < a.2.count p
              · have hne : a.1 ≠ p := fun heq => hl.1 (heq ▸ List.mem_map.mpr ⟨(p, cp), hmem', rfl⟩)
                exact ⟨a, by simp, hne, ha⟩
              · have hsum' : cp.count p < (as.map (fun pc => pc.2.count p)).sum := by omega
                obtain ⟨pc, hpc, hne, hpos⟩ := iha hl.2 hmem' hsum'
                exact ⟨pc, by simp [hpc], hne, hpos⟩
        obtain ⟨pc, hpc, hne, hpos⟩ := hex out.1 hkeys_nodup hmem_out hcp_le_sum
        exact ⟨pc, hpc, hne, List.count_pos_iff.mp hpos⟩
    · -- All e p copies of p are inside cp, and cp.length ≤ e p, so every element of cp equals p!
      have hcount_eq : cp.count p = cp.length := by
        have := List.count_le_length (a := p) (l := cp)
        omega
      have hall_cp : ∀ x ∈ cp, x = p := by
        intro x hx
        by_contra hne
        have hlt_len : cp.count p < cp.length := by
          have : cp.count p + cp.count x ≤ cp.length := by
            have hgen : ∀ (l : List ℕ), x ≠ p → l.count p + l.count x ≤ l.length := by
              intro l hne'
              induction l with
              | nil => simp
              | cons y ys ihy =>
                simp only [List.count_cons, List.length_cons]
                by_cases h1 : y = p
                · simp [h1, hne'.symm]; omega
                · by_cases h2 : y = x
                  · simp [h2, hne']; omega
                  · simp [h1, h2]; omega
            exact hgen cp hne
          have hcx : 0 < cp.count x := List.count_pos_iff.mpr hx
          omega
        omega
      have hep_pos : 1 ≤ e p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn0.ne'
          (Nat.dvd_of_mem_primeFactors hp)
      have hp_in_cp : p ∈ cp := List.count_pos_iff.mp (by omega)
      -- Helper: any element r with p < r CANNOT appear in cp or in any chunk before cp!
      have houtside_of_gt : ∀ r : ℕ, p < r → r ∈ pool →
          (r ∈ out.2 ∨ ∃ pc ∈ out.1, pc.1 ≠ p ∧ r ∈ pc.2) := by
        intro r hpr hr_pool
        rw [← greedyRun_flatten e bins pool, List.mem_append] at hr_pool
        rcases hr_pool with hfl | hrest_r
        · right
          obtain ⟨pc, hpc, hr_pc⟩ := List.mem_flatMap.mp hfl
          refine ⟨pc, hpc, ?_, hr_pc⟩
          intro heq
          have : pc = (p, cp) := by
            have : ∀ l : List (ℕ × List ℕ), (l.map Prod.fst).Nodup →
                ∀ a b, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
              intro l hl
              induction l with
              | nil => intro _ _ ha; simp at ha
              | cons c cs ihc =>
                simp only [List.map_cons, List.nodup_cons] at hl
                intro a b ha hb hab
                simp only [List.mem_cons] at ha hb
                rcases ha with rfl | ha <;> rcases hb with rfl | hb
                · rfl
                · exfalso; exact hl.1 (hab ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
                · exfalso; exact hl.1 (hab.symm ▸ List.mem_map.mpr ⟨a, ha, rfl⟩)
                · exact ihc hl.2 a b ha hb hab
            exact this out.1 hkeys_nodup pc (p, cp) hpc hmem_out heq
          subst this
          have := hall_cp r hr_pc
          omega
        · left; exact hrest_r
      -- Helper: check if p is the head of bins (largest prime in S) or not!
      cases hbins_eq : bins with
      | nil => simp [hbins_eq] at hmem_bins
      | cons b0 bs =>
        by_cases hp_top : p = b0
        · -- Subcase A: p is the largest prime in S (processed FIRST).
          by_cases hqp : q < p
          · -- Subcase A1: q < p contradicts greediness (first block takes smallest element ≤ q).
            exfalso
            have hq_in_pool : q ∈ pool :=
              List.count_pos_iff.mp (by rw [hpool_count]; simp; omega)
            have hq_not_cp : q ∉ cp := fun hqcp => by
              have := hall_cp q hqcp; omega
            have hq_out : q ∈ out.2 ∨ ∃ pc ∈ out.1, pc.1 ≠ p ∧ q ∈ pc.2 := by
              rw [← greedyRun_flatten e bins pool, List.mem_append] at hq_in_pool
              rcases hq_in_pool with hfl | hr
              · right
                obtain ⟨pc, hpc, hqpc⟩ := List.mem_flatMap.mp hfl
                refine ⟨pc, hpc, ?_, hqpc⟩
                intro heq
                have hpc_eq : pc = (p, cp) := by
                  have : ∀ l : List (ℕ × List ℕ), (l.map Prod.fst).Nodup →
                      ∀ a b, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
                    intro l hl
                    induction l with
                    | nil => intro _ _ ha; simp at ha
                    | cons c cs ihc =>
                      simp only [List.map_cons, List.nodup_cons] at hl
                      intro a b ha hb hab
                      simp only [List.mem_cons] at ha hb
                      rcases ha with rfl | ha <;> rcases hb with rfl | hb
                      · rfl
                      · exfalso; exact hl.1 (hab ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
                      · exfalso; exact hl.1 (hab.symm ▸ List.mem_map.mpr ⟨a, ha, rfl⟩)
                      · exact ihc hl.2 a b ha hb hab
                  exact this out.1 hkeys_nodup pc (p, cp) hpc hmem_out heq
                have hcp_eq : pc.2 = cp := congrArg Prod.snd hpc_eq
                rw [hcp_eq] at hqpc
                exact hq_not_cp hqpc
              · left; exact hr
            rcases hq_out with hq_rest | ⟨pc, hpc, hne, hq_pc⟩
            · have := hchunks_rest (p, cp) hmem_out p hp_in_cp q hq_rest
              omega
            · -- Since p = b0 is the HEAD of out.1, pc appears strictly AFTER (p, cp)!
              have hhead : ∃ tail, out.1 = (p, cp) :: tail := by
                cases hout : out.1 with
                | nil => rw [hout] at hmem_out; simp at hmem_out
                | cons hd tl =>
                  have hfst : hd.1 = p := by
                    have := congr_arg List.head? hkeys
                    rw [hout, hbins_eq] at this
                    simp at this
                    omega
                  have heq : hd = (p, cp) := by
                    have : ∀ l : List (ℕ × List ℕ), (l.map Prod.fst).Nodup →
                        ∀ a b, a ∈ l → b ∈ l → a.1 = b.1 → a = b := by
                      intro l hl
                      induction l with
                      | nil => intro _ _ ha; simp at ha
                      | cons c cs ihc =>
                        simp only [List.map_cons, List.nodup_cons] at hl
                        intro a b ha hb hab
                        simp only [List.mem_cons] at ha hb
                        rcases ha with rfl | ha <;> rcases hb with rfl | hb
                        · rfl
                        · exfalso; exact hl.1 (hab ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
                        · exfalso; exact hl.1 (hab.symm ▸ List.mem_map.mpr ⟨a, ha, rfl⟩)
                        · exact ihc hl.2 a b ha hb hab
                    exact this out.1 hkeys_nodup hd (p, cp) (by simp [hout]) hmem_out hfst
                  exact ⟨tl, by rw [heq]⟩
              obtain ⟨tail, htail⟩ := hhead
              have hpw' := hchunks_pw
              rw [htail, List.pairwise_cons] at hpw'
              have hpc_tail : pc ∈ tail := by
                rw [htail, List.mem_cons] at hpc
                exact hpc.resolve_left (fun heq => hne (by rw [heq]))
              have := hpw'.1 pc hpc_tail p hp_in_cp q hq_pc
              omega
          · -- Subcase A2: q > p (since p ≠ q) — REPAIRED from original proof (e.g. n = 18, q = 3, p = 2)!
            have hp_lt_q : p < q := lt_of_le_of_ne (not_lt.mp hqp) hpq
            have hq_in_pool : q ∈ pool :=
              List.count_pos_iff.mp (by rw [hpool_count]; simp; omega)
            exact hdiv_of_outside q (le_of_lt hp_lt_q) (houtside_of_gt q hp_lt_q hq_in_pool)
        · -- Subcase B: p < b0, so b0 ∈ S is a strictly larger prime in the pool!
          have hb0_mem_S : b0 ∈ S := (hbins_mem b0).mp (by simp [hbins_eq])
          have hb0_ne_q : b0 ≠ q := Finset.ne_of_mem_erase hb0_mem_S
          have hb0_mem_pf : b0 ∈ n.primeFactors := Finset.mem_of_mem_erase hb0_mem_S
          have hp_lt_b0 : p < b0 := by
            rw [hbins_eq, List.pairwise_cons] at hbins_sort
            have hp_bs : p ∈ bs := by
              rw [hbins_eq, List.mem_cons] at hmem_bins
              exact hmem_bins.resolve_left hp_top
            exact lt_of_le_of_ne (hbins_sort.1 p hp_bs) hp_top
          have heb0_pos : 1 ≤ e b0 :=
            Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hb0_mem_pf) hn0.ne'
              (Nat.dvd_of_mem_primeFactors hb0_mem_pf)
          have hb0_in_pool : b0 ∈ pool :=
            List.count_pos_iff.mp (by rw [hpool_count]; simp [hb0_ne_q]; omega)
          exact hdiv_of_outside b0 (le_of_lt hp_lt_b0) (houtside_of_gt b0 hp_lt_b0 hb0_in_pool)
  exact ⟨f, hprod_eq, hge, hC_ge⟩

/-! ### Lemma 2: The integer `B = ∏ p ∈ n.primeFactors, p ^ (f p - 1)` -/

theorem B_props {n q : ℕ} (hn0 : 0 < n) (hq : q.Prime) (hq2 : q ^ 2 ∣ n)
    {f : ℕ → ℕ}
    (hprod : ∏ p ∈ n.primeFactors, f p = n / q)
    (hge : ∀ p ∈ n.primeFactors, n.factorization p + 1 ≤ f p) :
    let B := ∏ p ∈ n.primeFactors, p ^ (f p - 1)
    n ∣ B ∧ B.divisors.card = n / q ∧ B.primeFactors = n.primeFactors ∧ 0 < B := by
  intro B
  have hB_pos : 0 < B :=
    Finset.prod_pos fun p hp => Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos
  have hn_dvd_B : n ∣ B := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0.ne']
    change (∏ p ∈ n.factorization.support, p ^ n.factorization p) ∣ B
    rw [Nat.support_factorization]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    exact Nat.pow_dvd_pow p (by have := hge p hp; omega)
  have hB_pf : B.primeFactors = n.primeFactors := by
    ext p
    constructor
    · intro hp
      rw [Nat.mem_primeFactors] at hp
      obtain ⟨r, hr, hpr⟩ := hp.1.prime.exists_mem_finset_dvd hp.2.1
      have hpr' : p ∣ r := hp.1.dvd_of_dvd_pow hpr
      have heq : p = r := (Nat.prime_dvd_prime_iff_eq hp.1 (Nat.prime_of_mem_primeFactors hr)).mp hpr'
      exact heq ▸ hr
    · intro hp
      rw [Nat.mem_primeFactors]
      refine ⟨Nat.prime_of_mem_primeFactors hp, ?_, hB_pos.ne'⟩
      have he_pos : 1 ≤ n.factorization p :=
        Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn0.ne'
          (Nat.dvd_of_mem_primeFactors hp)
      have hfp1 : 1 ≤ f p - 1 := by have := hge p hp; omega
      exact dvd_trans (dvd_pow_self p (by omega)) (Finset.dvd_prod_of_mem _ hp)
  have hB_fac : ∀ p ∈ n.primeFactors, B.factorization p = f p - 1 := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hsplit : B = p ^ (f p - 1) * ∏ r ∈ n.primeFactors.erase p, r ^ (f r - 1) :=
      (Finset.mul_prod_erase n.primeFactors (fun r => r ^ (f r - 1)) hp).symm
    have hrest_pos : 0 < ∏ r ∈ n.primeFactors.erase p, r ^ (f r - 1) :=
      Finset.prod_pos fun r hr =>
        Nat.pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr)).pos
    have hnot_dvd : ¬ p ∣ ∏ r ∈ n.primeFactors.erase p, r ^ (f r - 1) := by
      intro hd
      obtain ⟨r, hr, hpr⟩ := hprime.prime.exists_mem_finset_dvd hd
      have hpr' := hprime.dvd_of_dvd_pow hpr
      have heq := (Nat.prime_dvd_prime_iff_eq hprime
        (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hr))).mp hpr'
      exact (Finset.ne_of_mem_erase hr) heq.symm
    rw [hsplit, Nat.factorization_mul (Nat.pow_pos hprime.pos).ne' hrest_pos.ne',
        Finsupp.add_apply, hprime.factorization_pow, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hnot_dvd, add_zero]
  have hB_div : B.divisors.card = n / q := by
    rw [Nat.card_divisors hB_pos.ne', hB_pf]
    calc ∏ p ∈ n.primeFactors, (B.factorization p + 1)
        = ∏ p ∈ n.primeFactors, f p := by
          refine Finset.prod_congr rfl fun p hp => ?_
          rw [hB_fac p hp]
          have := hge p hp
          omega
      _ = n / q := hprod
  exact ⟨hn_dvd_B, hB_div, hB_pf, hB_pos⟩

/-! ### Lemma 3: Size bound `Real.log B < (n : ℝ) / 2` -/

private theorem log_le_div_exp {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hx he)
  rw [Real.log_div hx.ne' he.ne', Real.log_exp] at h
  linarith

private theorem log_div_le_log_div {x K : ℝ} (hK : Real.exp 1 ≤ K) (hKx : K ≤ x) :
    Real.log x / x ≤ Real.log K / K := by
  have hK_pos : 0 < K := lt_of_lt_of_le (Real.exp_pos 1) hK
  have hx_pos : 0 < x := lt_of_lt_of_le hK_pos hKx
  have h1 : Real.log (x / K) ≤ x / K - 1 := Real.log_le_sub_one_of_pos (div_pos hx_pos hK_pos)
  rw [Real.log_div hx_pos.ne' hK_pos.ne'] at h1
  have hlogK : 1 ≤ Real.log K := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log K := Real.log_le_log (Real.exp_pos 1) hK
  rw [div_le_div_iff₀ hx_pos hK_pos]
  have hmul : K * Real.log x ≤ K * Real.log K + (x - K) := by
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hK_pos)
    have heq : K * (x / K - 1) = x - K := by field_simp [hK_pos.ne']
    linarith
  have hmul2 : K * Real.log K + (x - K) ≤ x * Real.log K := by nlinarith
  linarith

private theorem log_two_lt_070 : Real.log 2 < (0.70 : ℝ) := by
  have := Real.log_two_lt_d9
  linarith

private theorem log_three_lt_110 : Real.log 3 < (1.10 : ℝ) := by
  have h : (3 : ℝ) < Real.exp 1.10 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1.10) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hsum
    norm_num at hsum
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h

/-- Helper function `h(k) = (k - 1) * log(3 * 2^(k - 2)) / (6 * 2^(k - 2))`. -/
private noncomputable def hBound (k : ℕ) : ℝ :=
  ((k - 1 : ℕ) : ℝ) * Real.log ((3 * 2 ^ (k - 2) : ℕ) : ℝ) / ((6 * 2 ^ (k - 2) : ℕ) : ℝ)

private theorem hBound_antitone_ge5 {k : ℕ} (hk : 5 ≤ k) :
    hBound (k + 1) ≤ hBound k := by
  unfold hBound
  have hk_sub : (k + 1) - 2 = (k - 2) + 1 := by omega
  have hk1_sub : (k + 1) - 1 = k := by omega
  have hlog_pos : 0 < Real.log ((3 * 2 ^ (k - 2) : ℕ) : ℝ) := by
    apply Real.log_pos
    have : 1 < 3 * 2 ^ (k - 2) := by
      have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by norm_num)
      omega
    exact_mod_cast this
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_ge : (3 / 2 : ℝ) * Real.log 2 ≤ Real.log 3 := by
    have h98 : (2 : ℝ) ^ 3 ≤ (3 : ℝ) ^ 2 := by norm_num
    have := Real.log_le_log (by norm_num) h98
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith
  have hlog_split : Real.log ((3 * 2 ^ (k - 2) : ℕ) : ℝ) =
      Real.log 3 + ((k - 2 : ℕ) : ℝ) * Real.log 2 := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have hlog_split' : Real.log ((3 * 2 ^ ((k + 1) - 2) : ℕ) : ℝ) =
      Real.log ((3 * 2 ^ (k - 2) : ℕ) : ℝ) + Real.log 2 := by
    rw [hk_sub, pow_succ]
    have hmul : ((3 * (2 ^ (k - 2) * 2) : ℕ) : ℝ) = ((3 * 2 ^ (k - 2) : ℕ) : ℝ) * 2 := by
      push_cast; ring
    rw [hmul, Real.log_mul (by positivity) (by norm_num)]
  have hk_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; rfl
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; rfl
  have hkR : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hden_pos : (0 : ℝ) < ((6 * 2 ^ (k - 2) : ℕ) : ℝ) := by positivity
  have hden_eq : ((6 * 2 ^ ((k + 1) - 2) : ℕ) : ℝ) = 2 * ((6 * 2 ^ (k - 2) : ℕ) : ℝ) := by
    rw [hk_sub, pow_succ]; push_cast; ring
  rw [hk1_sub, hden_eq, hlog_split', hk1_cast]
  rw [div_le_div_iff₀ (by linarith) hden_pos]
  have hL_ge : ((k : ℝ) - 1 / 2) * Real.log 2 ≤ Real.log ((3 * 2 ^ (k - 2) : ℕ) : ℝ) := by
    rw [hlog_split, hk_cast]; linarith
  have hcore : (k : ℝ) * Real.log 2 ≤ ((k : ℝ) - 2) * Real.log ((3 * 2 ^ (k - 2) : ℕ) : ℝ) := by
    have h1 : ((k : ℝ) - 2) * (((k : ℝ) - 1 / 2) * Real.log 2) ≤
        ((k : ℝ) - 2) * Real.log ((3 * 2 ^ (k - 2) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hL_ge (by linarith)
    have h2 : (k : ℝ) * Real.log 2 ≤ ((k : ℝ) - 2) * (((k : ℝ) - 1 / 2) * Real.log 2) := by
      have hquad : (k : ℝ) ≤ ((k : ℝ) - 2) * ((k : ℝ) - 1 / 2) := by nlinarith
      nlinarith
    linarith
  nlinarith

/-- **Lemma 3 (Size bound for `B`):** `Real.log B < n / 2`. -/
theorem log_B_lt_half_n {n q : ℕ} (hn0 : 0 < n) (hq : q.Prime) (hq2 : q ^ 2 ∣ n)
    {f : ℕ → ℕ}
    (hprod : ∏ p ∈ n.primeFactors, f p = n / q)
    (hge : ∀ p ∈ n.primeFactors, n.factorization p + 1 ≤ f p)
    (hC_ge : ∀ p ∈ n.primeFactors, p ≠ q → p ≤ (n / q) / f p) :
    Real.log ((∏ p ∈ n.primeFactors, p ^ (f p - 1) : ℕ) : ℝ) < (n : ℝ) / 2 := by
  set P := n.primeFactors
  set k := P.card
  set N := n / q
  have hq_mem : q ∈ P := by
    rw [Nat.mem_primeFactors]
    exact ⟨hq, dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq2, hn0.ne'⟩
  have hN_mul : q * N = n := Nat.mul_div_cancel' (dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq2)
  have hN_pos : 0 < N := Nat.pos_of_mul_pos_left (hN_mul.symm ▸ hn0)
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
  have heq_ge2 : 2 ≤ n.factorization q :=
    (hq.pow_dvd_iff_le_factorization hn0.ne').mp hq2
  have hfq_ge3 : 3 ≤ f q := by have := hge q hq_mem; omega
  have hlogB : Real.log ((∏ p ∈ P, p ^ (f p - 1) : ℕ) : ℝ) =
      ∑ p ∈ P, ((f p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
    push_cast
    rw [Real.log_prod fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (f p - 1)
  have hterm_lt : ∀ p ∈ P,
      ((f p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) / (n : ℝ) <
        Real.log (p : ℝ) / ((q : ℝ) * ((N / f p : ℕ) : ℝ)) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
    have hfp_pos : 0 < f p := lt_of_lt_of_le (by omega) (hge p hp)
    have hC_mul : f p * (N / f p) = N := by
      have hdiv : f p ∣ N := by
        rw [← hprod]; exact Finset.dvd_prod_of_mem f hp
      exact Nat.mul_div_cancel' hdiv
    have hC_pos : 0 < N / f p := Nat.pos_of_mul_pos_left (hC_mul.symm ▸ hN_pos)
    have hn_eq : (n : ℝ) = (q : ℝ) * (f p : ℝ) * ((N / f p : ℕ) : ℝ) := by
      have hnat : n = q * f p * (N / f p) := by rw [mul_assoc, hC_mul, hN_mul]
      exact_mod_cast hnat
    have hfrac : ((f p - 1 : ℕ) : ℝ) < (f p : ℝ) := by exact_mod_cast (Nat.sub_lt hfp_pos one_pos)
    rw [hn_eq, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hpos_rest : 0 < Real.log (p : ℝ) * (q : ℝ) * ((N / f p : ℕ) : ℝ) := by positivity
    nlinarith
  have hlog_q_bound : Real.log (q : ℝ) / (q : ℝ) < (0.37 : ℝ) := by
    have h1 := log_le_div_exp (show (0 : ℝ) < (q : ℝ) by linarith)
    have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : Real.log (q : ℝ) / (q : ℝ) ≤ 1 / Real.exp 1 := by
      rw [div_le_div_iff₀ (by linarith) (Real.exp_pos 1)]
      rw [le_div_iff₀ (Real.exp_pos 1)] at h1
      linarith
    have h3 : 1 / Real.exp 1 < (0.37 : ℝ) := by
      rw [div_lt_iff₀ (Real.exp_pos 1)]; linarith
    linarith
  -- Show (log B) / n < 1 / 2.
  suffices hdiv : Real.log ((∏ p ∈ P, p ^ (f p - 1) : ℕ) : ℝ) / (n : ℝ) < 1 / 2 by
    rw [div_lt_iff₀ hn_posR] at hdiv; linarith
  rw [hlogB, Finset.sum_div]
  have hsum_lt : ∑ p ∈ P, ((f p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) / (n : ℝ) <
      ∑ p ∈ P, Real.log (p : ℝ) / ((q : ℝ) * ((N / f p : ℕ) : ℝ)) :=
    Finset.sum_lt_sum_of_nonempty ⟨q, hq_mem⟩ hterm_lt
  refine lt_trans hsum_lt ?_
  -- Split off absorber q.
  rw [← Finset.add_sum_erase P _ hq_mem]
  set S := P.erase q
  have hS_card : S.card = k - 1 := Finset.card_erase_of_mem hq_mem
  have hCq_ge : 2 ^ (k - 1) ≤ N / f q := by
    have hfq_pos : 0 < f q := by omega
    have heq_mul : N / f q = ∏ p ∈ S, f p := by
      have : N = f q * ∏ p ∈ S, f p := by
        rw [← hprod, Finset.mul_prod_erase P f hq_mem]
      rw [this, Nat.mul_div_cancel_left _ hfq_pos]
    rw [heq_mul, ← hS_card]
    calc 2 ^ S.card = ∏ _p ∈ S, 2 := by simp
      _ ≤ ∏ p ∈ S, f p := by
        refine Finset.prod_le_prod fun p hp => ?_
        have hpm := Finset.mem_of_mem_erase hp
        have hep : 1 ≤ n.factorization p :=
          Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hpm) hn0.ne'
            (Nat.dvd_of_mem_primeFactors hpm)
        have := hge p hpm; omega
  have hq_term : Real.log (q : ℝ) / ((q : ℝ) * ((N / f q : ℕ) : ℝ)) <
      (0.37 : ℝ) / ((2 ^ (k - 1) : ℕ) : ℝ) := by
    have hlog_pos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
    have hCq_pos : (0 : ℝ) < ((N / f q : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((2 ^ (k - 1) : ℕ) : ℝ) := by positivity
      have hle : ((2 ^ (k - 1) : ℕ) : ℝ) ≤ ((N / f q : ℕ) : ℝ) := by exact_mod_cast hCq_ge
      linarith
    have hle : Real.log (q : ℝ) / ((q : ℝ) * ((N / f q : ℕ) : ℝ)) ≤
        (Real.log (q : ℝ) / (q : ℝ)) / ((2 ^ (k - 1) : ℕ) : ℝ) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left (le_of_lt hlog_pos) (by positivity)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hCq_ge) (by linarith))
    have hlt : (Real.log (q : ℝ) / (q : ℝ)) / ((2 ^ (k - 1) : ℕ) : ℝ) <
        (0.37 : ℝ) / ((2 ^ (k - 1) : ℕ) : ℝ) :=
      div_lt_div_of_pos_right hlog_q_bound (by positivity)
    linarith
  by_cases hk1 : k = 1
  · have hS_empty : S = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hS_empty, Finset.sum_empty, add_zero]
    have : (0.37 : ℝ) / ((2 ^ (k - 1) : ℕ) : ℝ) = 0.37 := by simp [hk1]
    linarith
  have hk_ge2 : 2 ≤ k := by
    have : 1 ≤ k := Finset.card_pos.mpr ⟨q, hq_mem⟩
    omega
  -- Bound each p ∈ S using max(p, K) with K = 3 * 2^(k - 2).
  set K : ℕ := 3 * 2 ^ (k - 2)
  have hK_ge3 : 3 ≤ K := by
    have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by norm_num)
    omega
  have hK_ge_e : Real.exp 1 ≤ (K : ℝ) := by
    have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge3
    linarith [Real.exp_one_lt_d9]
  have hS_bound : ∑ p ∈ S, Real.log (p : ℝ) / ((q : ℝ) * ((N / f p : ℕ) : ℝ)) ≤ hBound k := by
    have hterm_le : ∀ p ∈ S,
        Real.log (p : ℝ) / ((q : ℝ) * ((N / f p : ℕ) : ℝ)) ≤
          Real.log (K : ℝ) / (2 * (K : ℝ)) := by
      intro p hp
      have hpm := Finset.mem_of_mem_erase hp
      have hne := Finset.ne_of_mem_erase hp
      have hprime := Nat.prime_of_mem_primeFactors hpm
      have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hprime.one_lt)
      have hCp_ge_p : p ≤ N / f p := hC_ge p hpm hne
      have hCp_ge_K : K ≤ N / f p := by
        have hfp_pos : 0 < f p := lt_of_lt_of_le (by omega) (hge p hpm)
        have hCp_eq : N / f p = f q * ∏ r ∈ S.erase p, f r := by
          have : N = f p * (f q * ∏ r ∈ S.erase p, f r) := by
            rw [← hprod, ← Finset.mul_prod_erase P f hq_mem, ← Finset.mul_prod_erase S f hp]
            ring
          rw [this, Nat.mul_div_cancel_left _ hfp_pos]
        rw [hCp_eq]
        have hcard_sp : (S.erase p).card = k - 2 := by
          rw [Finset.card_erase_of_mem hp, hS_card]; omega
        have hprod_ge : 2 ^ (k - 2) ≤ ∏ r ∈ S.erase p, f r := by
          rw [← hcard_sp]
          calc 2 ^ (S.erase p).card = ∏ _r ∈ S.erase p, 2 := by simp
            _ ≤ ∏ r ∈ S.erase p, f r := by
              refine Finset.prod_le_prod fun r hr => ?_
              have hrm := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
              have her : 1 ≤ n.factorization r :=
                Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hrm) hn0.ne'
                  (Nat.dvd_of_mem_primeFactors hrm)
              have := hge r hrm; omega
        exact Nat.mul_le_mul hfq_ge3 hprod_ge
      have hlog_ratio : Real.log (p : ℝ) / ((N / f p : ℕ) : ℝ) ≤ Real.log (K : ℝ) / (K : ℝ) := by
        by_cases hle : p ≤ K
        · calc Real.log (p : ℝ) / ((N / f p : ℕ) : ℝ)
              ≤ Real.log (K : ℝ) / ((N / f p : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right
                  (Real.log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hle))
                  (by positivity)
            _ ≤ Real.log (K : ℝ) / (K : ℝ) :=
                div_le_div_of_nonneg_left
                  (le_trans (le_of_lt hlog_pos)
                    (Real.log_le_log (by exact_mod_cast hprime.pos) (by exact_mod_cast hle)))
                  (by positivity)
                  (by exact_mod_cast hCp_ge_K)
        · push Not at hle
          calc Real.log (p : ℝ) / ((N / f p : ℕ) : ℝ)
              ≤ Real.log (p : ℝ) / (p : ℝ) :=
                div_le_div_of_nonneg_left (le_of_lt hlog_pos) (by exact_mod_cast hprime.pos)
                  (by exact_mod_cast hCp_ge_p)
            _ ≤ Real.log (K : ℝ) / (K : ℝ) :=
                log_div_le_log_div hK_ge_e (by exact_mod_cast le_of_lt hle)
      calc Real.log (p : ℝ) / ((q : ℝ) * ((N / f p : ℕ) : ℝ))
          = (1 / (q : ℝ)) * (Real.log (p : ℝ) / ((N / f p : ℕ) : ℝ)) := by ring
        _ ≤ (1 / 2) * (Real.log (K : ℝ) / (K : ℝ)) :=
          mul_le_mul (one_div_le_one_div_of_le (by norm_num) hq_ge2) hlog_ratio (by positivity) (by norm_num)
        _ = Real.log (K : ℝ) / (2 * (K : ℝ)) := by ring
    calc ∑ p ∈ S, Real.log (p : ℝ) / ((q : ℝ) * ((N / f p : ℕ) : ℝ))
        ≤ ∑ _p ∈ S, Real.log (K : ℝ) / (2 * (K : ℝ)) := Finset.sum_le_sum hterm_le
      _ = ((k - 1 : ℕ) : ℝ) * (Real.log (K : ℝ) / (2 * (K : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul, hS_card]
      _ = hBound k := by
        unfold hBound
        change ((k - 1 : ℕ) : ℝ) * (Real.log (K : ℝ) / (2 * (K : ℝ))) =
          ((k - 1 : ℕ) : ℝ) * Real.log (K : ℝ) / ((6 * 2 ^ (k - 2) : ℕ) : ℝ)
        have h2K : (2 : ℝ) * (K : ℝ) = ((6 * 2 ^ (k - 2) : ℕ) : ℝ) := by
          dsimp only [K]; push_cast; ring
        rw [← h2K]; ring
  -- Combine both terms and check k = 2, 3, 4, 5, ≥ 5!
  have hlog2 := log_two_lt_070
  have hlog3 := log_three_lt_110
  have hcomb : (0.37 : ℝ) / ((2 ^ (k - 1) : ℕ) : ℝ) + hBound k ≤ 1 / 2 := by
    by_cases hk2 : k = 2
    · rw [hk2]; unfold hBound; norm_num; linarith
    by_cases hk3 : k = 3
    · rw [hk3]; unfold hBound
      have h6 : Real.log ((3 * 2 ^ (3 - 2) : ℕ) : ℝ) = Real.log 3 + Real.log 2 := by
        rw [show ((3 * 2 ^ (3 - 2) : ℕ) : ℝ) = 3 * 2 by norm_num]
        exact Real.log_mul (by norm_num) (by norm_num)
      rw [h6]; norm_num; linarith
    by_cases hk4 : k = 4
    · rw [hk4]; unfold hBound
      have h12 : Real.log ((3 * 2 ^ (4 - 2) : ℕ) : ℝ) = Real.log 3 + 2 * Real.log 2 := by
        norm_num
        rw [show (12 : ℝ) = 3 * 2 ^ 2 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow]
        push_cast; rfl
      rw [h12]; norm_num; linarith
    have hk5 : 5 ≤ k := by omega
    have hh_le : hBound k ≤ hBound 5 := by
      have : ∀ d : ℕ, hBound (5 + d) ≤ hBound 5 := fun d => by
        induction d with
        | zero => simp
        | succ d ih =>
          calc hBound (5 + (d + 1)) = hBound ((5 + d) + 1) := by ring_nf
            _ ≤ hBound (5 + d) := hBound_antitone_ge5 (by omega)
            _ ≤ hBound 5 := ih
      simpa [Nat.add_sub_of_le hk5] using this (k - 5)
    have hh5 : hBound 5 < 0.30 := by
      unfold hBound
      have h24 : Real.log ((3 * 2 ^ (5 - 2) : ℕ) : ℝ) = Real.log 3 + 3 * Real.log 2 := by
        norm_num
        rw [show (24 : ℝ) = 3 * 2 ^ 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
            Real.log_pow]
        push_cast; rfl
      rw [h24]; norm_num; linarith
    have hfirst : (0.37 : ℝ) / ((2 ^ (k - 1) : ℕ) : ℝ) ≤ 0.37 / 16 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      have : 16 ≤ 2 ^ (k - 1) := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast this
    linarith
  linarith

/-! ### Lemma 4: Bounds on `X = (10 ^ (n - 1) / B) ^ (1 / (q - 1))` -/

private theorem log_ten_gt_23 : (2.3 : ℝ) < Real.log 10 := by
  have h : Real.exp 2.3 < (10 : ℝ) := by
    have h1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
    have h10 : Real.exp 2.3 = (Real.exp 1) ^ (2.3 : ℝ) := by
      rw [← Real.exp_mul]; simp
    have hpow : (Real.exp 1) ^ (2.3 : ℝ) < (10 : ℝ) := by
      -- Compare 10th powers: exp(23) < 10^10 using exp(1) < 2.72 and 2.72^23 < 10^10!
      have h23 : Real.exp 23 < (10 : ℝ) ^ 10 := by
        have he : Real.exp 23 = (Real.exp 1) ^ 23 := by rw [← Real.exp_nat_mul]; simp
        rw [he]
        have : (Real.exp 1) ^ 23 < (2.72 : ℝ) ^ 23 :=
          pow_lt_pow_left₀ (by linarith) (le_of_lt (Real.exp_pos 1)) (by norm_num)
        have hnum : (2.72 : ℝ) ^ 23 < (10 : ℝ) ^ 10 := by norm_num
        linarith
      by_contra hge; push Not at hge
      have hge' : (10 : ℝ) ≤ Real.exp 2.3 := by linarith [h10]
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hge' 10
      rw [← Real.exp_nat_mul] at this
      norm_num at this
      linarith
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h

private theorem log_25_lt_54 : Real.log 25 < (5.4 : ℝ) := by
  have h : (25 : ℝ) < Real.exp 5.4 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 5.4) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial] at hsum
    norm_num at hsum
    linarith
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h

/-- The real target lower bound `X = (10 ^ (n - 1) / B) ^ (1 / (q - 1))`. -/
noncomputable def targetX (n B q : ℕ) : ℝ :=
  (((10 : ℝ) ^ (n - 1)) / (B : ℝ)) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ))

theorem log_targetX {n B q : ℕ} (hB : 0 < B) (hq : 2 ≤ q) :
    Real.log (targetX n B q) = (((n - 1 : ℕ) : ℝ) * Real.log 10 - Real.log (B : ℝ)) / ((q - 1 : ℕ) : ℝ) := by
  unfold targetX
  rw [Real.log_rpow (by positivity),
      Real.log_div (by positivity) (by exact_mod_cast hB.ne'),
      Real.log_pow]
  ring

/-- **Lemma 4 (Target interval bounds):**
1. `(n : ℝ) < X`,
2. `q ≤ 13 → 25 ≤ X`,
3. `17 ≤ q → 1.8 * q < Real.log X ∧ 30.6 ≤ Real.log X`. -/
theorem targetX_bounds {n B q : ℕ} (hn8 : 8 ≤ n) (hB : 0 < B)
    (hq : q.Prime) (hq2 : q ^ 2 ∣ n)
    (hlogB : Real.log (B : ℝ) < (n : ℝ) / 2) :
    let X := targetX n B q
    (n : ℝ) < X ∧
    (q ≤ 13 → (25 : ℝ) ≤ X) ∧
    (17 ≤ q → (1.8 : ℝ) * (q : ℝ) < Real.log X ∧ (30.6 : ℝ) ≤ Real.log X) := by
  intro X
  have hq_ge2 : 2 ≤ q := hq.two_le
  have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
    have : 1 ≤ q - 1 := by omega
    exact_mod_cast this
  have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; rfl
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; rfl
  have hlog10 := log_ten_gt_23
  have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
  have hlogX_gt : (1.8 * (n : ℝ) - 2.3) / ((q : ℝ) - 1) < Real.log X := by
    rw [show X = targetX n B q from rfl, log_targetX hB hq_ge2, hn1_cast, hq1_cast]
    have hq1_pos' : 0 < (q : ℝ) - 1 := by linarith
    exact div_lt_div_of_pos_right (by nlinarith) hq1_pos'
  have hq2_le_n : q ^ 2 ≤ n := Nat.le_of_dvd (by omega) hq2
  -- 1. n < X
  have hX_gt_n : (n : ℝ) < X := by
    have ht_ge : (2.8 : ℝ) < Real.sqrt (n : ℝ) := by
      have : (2.8 : ℝ) ^ 2 < (n : ℝ) := by norm_num; linarith
      exact (Real.lt_sqrt (by norm_num)).mpr this
    set t := Real.sqrt (n : ℝ)
    have ht_sq : t ^ 2 = (n : ℝ) := Real.sq_sqrt (by linarith)
    have hq_le_t : (q : ℝ) ≤ t := by
      have : (q : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hq2_le_n
      exact (Real.le_sqrt (by positivity) (by linarith)).mpr this
    have hq_ge2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
    have hfrac : (1.8 * t ^ 2 - 2.3) / (t - 1) ≤ (1.8 * (n : ℝ) - 2.3) / ((q : ℝ) - 1) := by
      rw [ht_sq]
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    have hlin : (1.8 : ℝ) * t + 1.5 ≤ (1.8 * t ^ 2 - 2.3) / (t - 1) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hlogn : Real.log (n : ℝ) < (0.74 : ℝ) * t := by
      have heq : Real.log (n : ℝ) = 2 * Real.log t := by
        rw [← ht_sq, Real.log_pow]; push_cast; rfl
      have h1 := log_le_div_exp (show 0 < t by linarith)
      have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : t / Real.exp 1 < (0.37 : ℝ) * t := by
        rw [div_lt_iff₀ (Real.exp_pos 1)]; nlinarith
      linarith
    have hlog_lt : Real.log (n : ℝ) < Real.log X := by linarith
    have hX_pos : 0 < X := Real.rpow_pos_of_pos (by positivity) _
    exact (Real.log_lt_log_iff (by linarith) hX_pos).mp hlog_lt
  -- Helper for q ≥ 3: 1.8 * q < log X
  have hq3_log : 3 ≤ q → (1.8 : ℝ) * (q : ℝ) < Real.log X := by
    intro hq3
    have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    have hq2R : (q : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hq2_le_n
    have h1 : (1.8 * (q : ℝ) ^ 2 - 2.3) / ((q : ℝ) - 1) ≤ (1.8 * (n : ℝ) - 2.3) / ((q : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    have h2 : (1.8 : ℝ) * (q : ℝ) < (1.8 * (q : ℝ) ^ 2 - 2.3) / ((q : ℝ) - 1) := by
      rw [lt_div_iff₀ (by linarith)]; nlinarith
    linarith
  -- 2. q ≤ 13 → 25 ≤ X
  have hX_ge25 : q ≤ 13 → (25 : ℝ) ≤ X := by
    intro _
    have hX_pos : 0 < X := Real.rpow_pos_of_pos (by positivity) _
    have hlog25_lt : Real.log 25 < Real.log X := by
      by_cases hq2_eq : q = 2
      · subst hq2_eq
        have h12 : (12.1 : ℝ) ≤ (1.8 * (n : ℝ) - 2.3) / ((2 : ℝ) - 1) := by linarith
        linarith [log_25_lt_54]
      · have hq3 : 3 ≤ q := by omega
        have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        linarith [hq3_log hq3, log_25_lt_54]
    exact le_of_lt ((Real.log_lt_log_iff (by norm_num) hX_pos).mp hlog25_lt)
  -- 3. q ≥ 17 → 1.8 * q < log X ∧ 30.6 ≤ log X
  have hq17_log : 17 ≤ q → (1.8 : ℝ) * (q : ℝ) < Real.log X ∧ (30.6 : ℝ) ≤ Real.log X := by
    intro hq17
    have hqR : (17 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq17
    have h1 := hq3_log (by omega)
    exact ⟨h1, by linarith⟩
  exact ⟨hX_gt_n, hX_ge25, hq17_log⟩

/-! ### Lemma 5 & Main Theorems -/

/-- Unconditional prime existence for `q = 2` and `q = 3` using Mathlib's Bertrand's postulate! -/
theorem exists_suitable_prime_bertrand {X : ℝ} {q : ℕ}
    (hX : 2 ≤ X) (hq : q = 2 ∨ q = 3) :
    ∃ r : ℕ, r.Prime ∧ X < (r : ℝ) ∧ (r : ℝ) < X * (10 : ℝ) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
  set k : ℕ := Nat.floor X
  have hk_ne : k ≠ 0 := by
    have : 2 ≤ k := Nat.le_floor hX
    omega
  obtain ⟨r, hr_prime, hk_lt_r, hr_le_2k⟩ := Nat.exists_prime_lt_and_le_two_mul k hk_ne
  refine ⟨r, hr_prime, ?_, ?_⟩
  · have h1 : k + 1 ≤ r := hk_lt_r
    have h2 : X < (k + 1 : ℝ) := Nat.lt_floor_add_one X
    have h3 : ((k + 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast h1
    push_cast at h3; linarith
  · have hr_le_2X : (r : ℝ) ≤ 2 * X := by
      have h1 : (r : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hr_le_2k
      have h2 : (k : ℝ) ≤ X := Nat.floor_le (by linarith)
      linarith
    have htwo_lt : (2 : ℝ) < (10 : ℝ) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
      rcases hq with rfl | rfl
      · norm_num
      · have : (2 : ℝ) ^ (2 : ℕ) < (10 : ℝ) := by norm_num
        have hpos : (0 : ℝ) ≤ (10 : ℝ) ^ ((1 : ℝ) / (2 : ℝ)) := by positivity
        have hsq : ((10 : ℝ) ^ ((1 : ℝ) / (2 : ℝ))) ^ (2 : ℕ) = 10 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        change (2 : ℝ) < (10 : ℝ) ^ ((1 : ℝ) / (2 : ℝ))
        nlinarith
    nlinarith

/-- **Lemma 5 (General prime existence from Nagura and Dusart):** -/
theorem exists_suitable_prime {X : ℝ} {q : ℕ}
    (hnag : NaguraHypothesis) (hdus : DusartHypothesis)
    (hq : q.Prime) (hX_pos : 0 < X)
    (h13 : q ≤ 13 → (25 : ℝ) ≤ X)
    (h17 : 17 ≤ q → (1.8 : ℝ) * (q : ℝ) < Real.log X ∧ (30.6 : ℝ) ≤ Real.log X) :
    ∃ r : ℕ, r.Prime ∧ X < (r : ℝ) ∧ (r : ℝ) < X * (10 : ℝ) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
  by_cases hq13 : q ≤ 13
  · have hX25 := h13 hq13
    obtain ⟨r, hr_prime, hgt, hlt⟩ := hnag X hX25
    refine ⟨r, hr_prime, hgt, ?_⟩
    have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
      have : 1 ≤ q - 1 := by have := hq.two_le; omega
      exact_mod_cast this
    have hpow : (6 / 5 : ℝ) ^ (q - 1) < (10 : ℝ) := by
      calc (6 / 5 : ℝ) ^ (q - 1) ≤ (6 / 5 : ℝ) ^ 12 :=
            pow_le_pow_right₀ (by norm_num) (by omega)
        _ < 10 := by norm_num
    have hratio : (6 / 5 : ℝ) < (10 : ℝ) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
      have h1 : ((6 / 5 : ℝ) ^ (q - 1)) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) <
          (10 : ℝ) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) :=
        Real.rpow_lt_rpow (by positivity) hpow (by positivity)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
      have : ((q - 1 : ℕ) : ℝ) * (1 / ((q - 1 : ℕ) : ℝ)) = 1 := mul_one_div_cancel hq1_pos.ne'
      rw [this, Real.rpow_one] at h1
      exact h1
    nlinarith
  · have hq17 : 17 ≤ q := by
      have h14 : 14 ≤ q := by omega
      have hnot14 : q ≠ 14 := fun h => by subst h; norm_num at hq
      have hnot15 : q ≠ 15 := fun h => by subst h; norm_num at hq
      have hnot16 : q ≠ 16 := fun h => by subst h; norm_num at hq
      omega
    obtain ⟨hlog_q, hlog_30⟩ := h17 hq17
    have hX_ge : (396738 : ℝ) ≤ X := by
      have hexp20 : (396738 : ℝ) < Real.exp 20 := by
        have h2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have : (2 : ℝ) ^ 20 < (Real.exp 1) ^ 20 :=
          pow_lt_pow_left₀ h2 (by norm_num) (by norm_num)
        rw [← Real.exp_nat_mul] at this
        norm_num at this
        linarith
      have : Real.exp 20 < X := (Real.lt_log_iff_exp_lt hX_pos).mp (by linarith)
      linarith
    obtain ⟨r, hr_prime, hgt, hle⟩ := hdus X hX_ge
    refine ⟨r, hr_prime, hgt, ?_⟩
    have hqR : (17 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq17
    have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; rfl
    have hstep : 1 + 1 / (25 * (Real.log X) ^ 2) < (10 : ℝ) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
      have hrhs : 1 + (2.3 : ℝ) / ((q : ℝ) - 1) < (10 : ℝ) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
        have hdef : (10 : ℝ) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) =
            Real.exp (Real.log 10 / ((q : ℝ) - 1)) := by
          rw [Real.rpow_def_of_pos (by norm_num), hq1_cast]; ring_nf
        rw [hdef]
        have hpos : 0 < Real.log 10 / ((q : ℝ) - 1) :=
          div_pos (Real.log_pos (by norm_num)) (by linarith)
        have h1 := Real.add_one_lt_exp hpos.ne'
        have h2 : (2.3 : ℝ) / ((q : ℝ) - 1) < Real.log 10 / ((q : ℝ) - 1) :=
          div_lt_div_of_pos_right log_ten_gt_23 (by linarith)
        linarith
      have hlhs : 1 / (25 * (Real.log X) ^ 2) < (2.3 : ℝ) / ((q : ℝ) - 1) := by
        have hsq : 81 * (q : ℝ) ^ 2 < 25 * (Real.log X) ^ 2 := by nlinarith
        have h1 : 1 / (25 * (Real.log X) ^ 2) < 1 / (81 * (q : ℝ) ^ 2) :=
          one_div_lt_one_div_of_lt (by positivity) hsq
        have h2 : 1 / (81 * (q : ℝ) ^ 2) ≤ (2.3 : ℝ) / ((q : ℝ) - 1) := by
          rw [div_le_div_iff₀ (by positivity) (by linarith)]
          nlinarith
        linarith
      linarith
    have hmul : X * (1 + 1 / (25 * (Real.log X) ^ 2)) < X * (10 : ℝ) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ)) :=
      mul_lt_mul_of_pos_left hstep hX_pos
    linarith

/-- **Unconditional assembly lemma:** given a prime `r` in `(X, X * 10 ^ (1 / (q - 1)))`,
setting `m = B * r ^ (q - 1)` produces a valid `n`-digit multiple of `n` with `n` divisors. -/
theorem a_pos_of_prime_in_interval {n q B r : ℕ}
    (hn0 : 0 < n) (hq : q.Prime) (hq2 : q ^ 2 ∣ n)
    (hB_pos : 0 < B) (hn_dvd_B : n ∣ B) (hB_div : B.divisors.card = n / q)
    (hB_pf : B.primeFactors = n.primeFactors)
    (hr_prime : r.Prime)
    (hX_gt_n : (n : ℝ) < targetX n B q)
    (hr_gt : targetX n B q < (r : ℝ))
    (hr_lt : (r : ℝ) < targetX n B q * (10 : ℝ) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ))) :
    0 < a n := by
  rw [a_pos_iff]
  set m := B * r ^ (q - 1)
  have hq_ge2 : 2 ≤ q := hq.two_le
  have hq1_pos : 0 < q - 1 := by omega
  have hq1_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]; push_cast; rfl
  -- r > n, so r ∤ B.
  have hr_gt_n : n < r := by
    have : (n : ℝ) < (r : ℝ) := lt_trans hX_gt_n hr_gt
    exact_mod_cast this
  have hr_not_dvd_B : ¬ r ∣ B := by
    intro hd
    have hr_mem : r ∈ B.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hd, hB_pos.ne'⟩
    rw [hB_pf] at hr_mem
    have hr_le_n : r ≤ n := Nat.le_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr_mem)
    omega
  have hcop : Nat.Coprime B (r ^ (q - 1)) :=
    (hr_prime.coprime_iff_not_dvd.mpr hr_not_dvd_B).symm.pow_right (q - 1)
  -- Divisor count = (n / q) * q = n.
  have hdiv_card : m.divisors.card = n := by
    rw [show m = B * r ^ (q - 1) from rfl, hcop.card_divisors_mul, hB_div,
        Nat.divisors_prime_pow hr_prime, Finset.card_map, Finset.card_range,
        Nat.sub_add_cancel (by omega : 1 ≤ q)]
    exact Nat.div_mul_cancel (dvd_trans (dvd_pow_self q (by norm_num : 2 ≠ 0)) hq2)
  -- Lower and upper digit bounds: 10^(n-1) < m < 10^n.
  have hpow_X : (targetX n B q) ^ (q - 1) = (10 : ℝ) ^ (n - 1) / (B : ℝ) := by
    unfold targetX
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hq1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq1_pos.ne'
    rw [one_div_mul_cancel hq1_ne, Real.rpow_one]
  have hpow_10 : ((10 : ℝ) ^ ((1 : ℝ) / ((q - 1 : ℕ) : ℝ))) ^ (q - 1) = 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hq1_ne : ((q - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq1_pos.ne'
    rw [one_div_mul_cancel hq1_ne, Real.rpow_one]
  have hlowR : (10 : ℝ) ^ (n - 1) < (m : ℝ) := by
    have h1 := pow_lt_pow_left₀ hr_gt (le_of_lt (Real.rpow_pos_of_pos (by positivity) _)) hq1_pos.ne'
    rw [hpow_X] at h1
    have h2 := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < (B : ℝ) by exact_mod_cast hB_pos)
    have hcancel : (B : ℝ) * ((10 : ℝ) ^ (n - 1) / (B : ℝ)) = (10 : ℝ) ^ (n - 1) := by
      field_simp [show (B : ℝ) ≠ 0 by exact_mod_cast hB_pos.ne']
    rw [hcancel] at h2
    exact_mod_cast h2
  have hhighR : (m : ℝ) < (10 : ℝ) ^ n := by
    have h1 := pow_lt_pow_left₀ hr_lt (by positivity) hq1_pos.ne'
    rw [mul_pow, hpow_X, hpow_10] at h1
    have h2 := mul_lt_mul_of_pos_left h1 (show (0 : ℝ) < (B : ℝ) by exact_mod_cast hB_pos)
    have hcancel : (B : ℝ) * ((10 : ℝ) ^ (n - 1) / (B : ℝ) * 10) = (10 : ℝ) ^ n := by
      have h10n : (10 : ℝ) ^ (n - 1) * 10 = (10 : ℝ) ^ n := by
        have : n = (n - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
      calc (B : ℝ) * ((10 : ℝ) ^ (n - 1) / (B : ℝ) * 10)
          = ((B : ℝ) * ((10 : ℝ) ^ (n - 1) / (B : ℝ))) * 10 := by ring
        _ = (10 : ℝ) ^ (n - 1) * 10 := by
          congr 1; field_simp [show (B : ℝ) ≠ 0 by exact_mod_cast hB_pos.ne']
        _ = (10 : ℝ) ^ n := h10n
    rw [hcancel] at h2
    exact_mod_cast h2
  refine ⟨m, ?_, ?_, dvd_mul_of_dvd_left hn_dvd_B _, hdiv_card⟩
  · exact le_of_lt (by exact_mod_cast hlowR)
  · exact_mod_cast hhighR

/-- **Unconditional Theorem (Bertrand's postulate):**
For every positive integer `n ≠ 4` divisible by `4` or `9`, `0 < a n`.
Uses only Mathlib's `Nat.exists_prime_lt_and_le_two_mul` (zero extra hypotheses!). -/
theorem a_pos_of_sq_dvd_two_or_three {n : ℕ} (hn0 : 0 < n) (hn4 : n ≠ 4)
    (hdiv : 4 ∣ n ∨ 9 ∣ n) : 0 < a n := by
  have hnsq : ¬ Squarefree n := by
    intro hsq
    rcases hdiv with h4 | h9
    · have := hsq 2 (by simpa using h4); norm_num at this
    · have := hsq 3 (by simpa using h9); norm_num at this
  have hn8 : 8 ≤ n := eight_le_of_not_squarefree_ne_four hn0 hnsq hn4
  have hex : ∃ q : ℕ, q.Prime ∧ q ^ 2 ∣ n ∧ (q = 2 ∨ q = 3) := by
    rcases hdiv with h4 | h9
    · exact ⟨2, by norm_num, by simpa using h4, Or.inl rfl⟩
    · exact ⟨3, by norm_num, by simpa using h9, Or.inr rfl⟩
  obtain ⟨q, hq, hq2, hq23⟩ := hex
  obtain ⟨f, hprod, hge, hC_ge⟩ := greedy_factorization hn0 hn4 hq hq2
  obtain ⟨hn_dvd_B, hB_div, hB_pf, hB_pos⟩ := B_props hn0 hq hq2 hprod hge
  have hlogB := log_B_lt_half_n hn0 hq hq2 hprod hge hC_ge
  obtain ⟨hX_gt_n, _, _⟩ := targetX_bounds hn8 hB_pos hq hq2 hlogB
  have hX_ge2 : (2 : ℝ) ≤ targetX n (∏ p ∈ n.primeFactors, p ^ (f p - 1)) q := by
    have : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
    linarith
  obtain ⟨r, hr_prime, hr_gt, hr_lt⟩ := exists_suitable_prime_bertrand hX_ge2 hq23
  exact a_pos_of_prime_in_interval hn0 hq hq2 hB_pos hn_dvd_B hB_div hB_pf
    hr_prime hX_gt_n hr_gt hr_lt

/-- **Main Theorem (OEIS A182750, Jon E. Schoenfield, 2024):**
Assuming Nagura's prime-gap theorem (`x ≥ 25`) and Dusart's explicit prime-gap theorem
(`x ≥ 396738`), `a n > 0` for every nonsquarefree positive integer `n ≠ 4`. -/
theorem a182750_of_nagura_dusart
    (hnag : NaguraHypothesis) (hdus : DusartHypothesis) : A182750Conjecture := by
  intro n hn0 hnsq hn4
  have hn8 : 8 ≤ n := eight_le_of_not_squarefree_ne_four hn0 hnsq hn4
  obtain ⟨q, hq, hq2⟩ := exists_prime_sq_dvd_of_not_squarefree hnsq
  obtain ⟨f, hprod, hge, hC_ge⟩ := greedy_factorization hn0 hn4 hq hq2
  obtain ⟨hn_dvd_B, hB_div, hB_pf, hB_pos⟩ := B_props hn0 hq hq2 hprod hge
  have hlogB := log_B_lt_half_n hn0 hq hq2 hprod hge hC_ge
  obtain ⟨hX_gt_n, hX_13, hX_17⟩ := targetX_bounds hn8 hB_pos hq hq2 hlogB
  obtain ⟨r, hr_prime, hr_gt, hr_lt⟩ :=
    exists_suitable_prime hnag hdus hq (Real.rpow_pos_of_pos (by positivity) _) hX_13 hX_17
  exact a_pos_of_prime_in_interval hn0 hq hq2 hB_pos hn_dvd_B hB_div hB_pf
    hr_prime hX_gt_n hr_gt hr_lt

end ProofGen.A182750
