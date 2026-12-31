/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import ProofGen.A006165.Defs

set_option linter.style.header false

/-!
# Complete Unconditional Proof of Peter Bala's Six Conjectures on OEIS A006165

We formalize the analytic proof of Conjectures (i)–(vi) for every `n ≥ 2`
(and every `k ≥ 2` in (vi)) via the dyadic ramp-and-plateau closed form of
every iterate `aIter k`.

- Lemma 1 (`a_dyadic`): dyadic closed form of `a`.
- Lemma 2 (`aIter_mono`, `aIter_pos`, `aIter_le_pred`, `aIter_maps_to`):
  monotonicity, strict contraction, and domain closure of every iterate.
- Lemma 3 (`aIter_small`, `aIter_dyadic`): dyadic closed form of `aIter k`.
- Lemma 4 (`aIter_plateau`): preceding-block plateau lemma for `k ≥ 2`.
- Theorems 1–3 and Corollaries 1–3: all six conjectures.
-/

@[expose] public section

namespace ProofGen.A006165

/-! ### Arithmetic helpers -/

private lemma pow_two_succ (m : ℕ) : 2 ^ (m + 1) = 2 * 2 ^ m := by
  rw [pow_succ]
  ring

private lemma pow_two_sub_mul {m d : ℕ} (h : d ≤ m) : 2 ^ m = 2 ^ (m - d) * 2 ^ d := by
  calc
    2 ^ m = 2 ^ ((m - d) + d) := by congr 1; omega
    _ = 2 ^ (m - d) * 2 ^ d := pow_add 2 (m - d) d

private lemma two_mul_min (x y : ℕ) : 2 * min x y = min (2 * x) (2 * y) := by
  by_cases h : x ≤ y
  · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_left 2 h)]
  · have h' : y ≤ x := by omega
    rw [min_eq_right h', min_eq_right (Nat.mul_le_mul_left 2 h')]

private lemma pow_two_pred (m : ℕ) (hm : 1 ≤ m) : 2 ^ m = 2 * 2 ^ (m - 1) := by
  rw [pow_two_sub_mul (by omega : 1 ≤ m)]
  norm_num
  ring

private lemma pow_two_mono {i j : ℕ} (h : i ≤ j) : 2 ^ i ≤ 2 ^ j := by
  exact Nat.pow_le_pow_right (by decide : 0 < 2) h

/-! ### Lemma 1: dyadic closed form of `a` -/

private lemma a_dyadic (m : ℕ) (hm : 1 ≤ m) :
    ∀ n, 2 ^ m ≤ n → n ≤ 2 ^ (m + 1) →
      a n = min (n - 2 ^ (m - 1)) (2 ^ m) := by
  induction m with
  | zero => omega
  | succ m ih =>
      intro n hlo hhi
      cases m with
      | zero =>
          change a n = min (n - 1) 2
          interval_cases n <;> norm_num [a]
      | succ m =>
          change a n = min (n - 2 ^ (m + 1)) (2 ^ (m + 2))
          have hm1 : 1 ≤ m + 1 := by omega
          let r := n / 2
          have hpow1 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := pow_two_succ (m + 1)
          have hpow2 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := pow_two_succ (m + 2)
          have hpow_m1 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_two_succ m
          have hdpos : 0 < 2 ^ m := by positivity
          have hrlo : 2 ^ (m + 1) ≤ r := by
            dsimp only [r]
            have := Nat.div_le_div_right (c := 2) hlo
            rwa [hpow1, Nat.mul_div_right _ (by decide : 0 < 2)] at this
          have hrhi : r ≤ 2 ^ (m + 2) := by
            dsimp only [r]
            have := Nat.div_le_div_right (c := 2) hhi
            rwa [hpow2, Nat.mul_div_right _ (by decide : 0 < 2)] at this
          rw [a_eq_halves n (by omega)]
          by_cases heven : n % 2 = 0
          · have hn_eq : n = 2 * r := by
              dsimp only [r]
              have hmod := Nat.mod_add_div n 2
              omega
            have hhalf2 : (n + 1) / 2 = r := by omega
            rw [show n / 2 = r from rfl, hhalf2]
            have har : a r = min (r - 2 ^ m) (2 ^ (m + 1)) := ih hm1 r hrlo hrhi
            rw [har, ← two_mul (min (r - 2 ^ m) (2 ^ (m + 1))), two_mul_min]
            have harg : 2 * (r - 2 ^ m) = n - 2 ^ (m + 1) := by
              calc
                2 * (r - 2 ^ m) = 2 * r - 2 * 2 ^ m :=
                  Nat.mul_sub_left_distrib 2 r (2 ^ m)
                _ = n - 2 ^ (m + 1) := by rw [← hn_eq, hpow_m1]
            rw [harg, hpow1.symm]
          · let s := (n + 1) / 2
            have hs_eq : s = r + 1 := by
              dsimp only [s, r]
              have hmod := Nat.mod_add_div n 2
              omega
            have hn_eq : n = 2 * r + 1 := by
              dsimp only [r]
              have hmod := Nat.mod_add_div n 2
              omega
            have hslo : 2 ^ (m + 1) ≤ s := by omega
            have hshi : s ≤ 2 ^ (m + 2) := by
              dsimp only [s]
              have := Nat.div_le_div_right (c := 2) (by omega : n + 1 ≤ 2 ^ (m + 3))
              rwa [hpow2, Nat.mul_div_right _ (by decide : 0 < 2)] at this
            have har : a r = min (r - 2 ^ m) (2 ^ (m + 1)) := ih hm1 r hrlo hrhi
            have has : a s = min (s - 2 ^ m) (2 ^ (m + 1)) := ih hm1 s hslo hshi
            rw [show (n + 1) / 2 = s from rfl, har, has]
            have hmod_ne : n ≠ 3 * 2 ^ (m + 1) := by omega
            by_cases hlow : n < 3 * 2 ^ (m + 1)
            · have hs_bound : s ≤ 3 * 2 ^ m := by omega
              have hr_min : r - 2 ^ m ≤ 2 ^ (m + 1) := by omega
              have hs_min : s - 2 ^ m ≤ 2 ^ (m + 1) := by omega
              rw [min_eq_left hr_min, min_eq_left hs_min]
              have hres : n - 2 ^ (m + 1) ≤ 2 ^ (m + 2) := by omega
              rw [min_eq_left hres]
              omega
            · have hhigh : 3 * 2 ^ (m + 1) < n := by omega
              have hr_min : 2 ^ (m + 1) ≤ r - 2 ^ m := by omega
              have hs_min : 2 ^ (m + 1) ≤ s - 2 ^ m := by omega
              rw [min_eq_right hr_min, min_eq_right hs_min]
              have hres : 2 ^ (m + 2) ≤ n - 2 ^ (m + 1) := by omega
              rw [min_eq_right hres]
              omega

/-! ### Lemma 2: monotonicity, strict contraction, and domain closure -/

private lemma a_mono_step (n : ℕ) : a n ≤ a (n + 1) := by
  by_cases h : n ≤ 1
  · interval_cases n <;> norm_num [a]
  · have hn2 : 2 ≤ n := by omega
    let m := Nat.log 2 n
    have hmpos : 1 ≤ m := by
      exact Nat.log_pos (by decide : 1 < 2) hn2
    have hlo : 2 ^ m ≤ n := by
      exact Nat.pow_log_le_self 2 (by omega)
    have hhi : n + 1 ≤ 2 ^ (m + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      change n < 2 ^ (m + 1) at this
      omega
    rw [a_dyadic m hmpos n hlo (by omega),
      a_dyadic m hmpos (n + 1) (by omega) hhi]
    exact min_le_min (by omega) le_rfl

private lemma a_mono : Monotone a := monotone_nat_of_le_succ a_mono_step

private lemma a_pos (n : ℕ) : 1 ≤ a n := by
  by_cases h : n ≤ 2
  · rw [a_of_le_two n h]
  · have hn2 : 2 ≤ n := by omega
    let m := Nat.log 2 n
    have hmpos : 1 ≤ m := by
      exact Nat.log_pos (by decide : 1 < 2) hn2
    have hlo : 2 ^ m ≤ n := by
      exact Nat.pow_log_le_self 2 (by omega)
    have hhi : n ≤ 2 ^ (m + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      change n < 2 ^ (m + 1) at this
      omega
    rw [a_dyadic m hmpos n hlo hhi]
    apply le_min
    · have hp : 2 ^ m = 2 * 2 ^ (m - 1) := pow_two_pred m (by omega)
      have hpowpos : 0 < 2 ^ (m - 1) := by positivity
      have hfirst : 1 ≤ 2 ^ (m - 1) := by omega
      omega
    · have : 0 < 2 ^ m := by positivity
      omega

private lemma a_le_self (n : ℕ) (hn : 1 ≤ n) : a n ≤ n := by
  by_cases h : n ≤ 2
  · rw [a_of_le_two n h]
    omega
  · have hn2 : 2 ≤ n := by omega
    let m := Nat.log 2 n
    have hmpos : 1 ≤ m := by
      exact Nat.log_pos (by decide : 1 < 2) hn2
    have hlo : 2 ^ m ≤ n := by
      exact Nat.pow_log_le_self 2 (by omega)
    have hhi : n ≤ 2 ^ (m + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      change n < 2 ^ (m + 1) at this
      omega
    rw [a_dyadic m hmpos n hlo hhi]
    have hfirst : n - 2 ^ (m - 1) ≤ n := Nat.sub_le _ _
    exact le_trans (min_le_left _ _) hfirst

private lemma a_le_pred (n : ℕ) (hn : 2 ≤ n) : a n ≤ n - 1 := by
  let m := Nat.log 2 n
  have hmpos : 1 ≤ m := by
    exact Nat.log_pos (by decide : 1 < 2) hn
  have hlo : 2 ^ m ≤ n := by
    exact Nat.pow_log_le_self 2 (by omega)
  have hhi : n ≤ 2 ^ (m + 1) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    change n < 2 ^ (m + 1) at this
    omega
  rw [a_dyadic m hmpos n hlo hhi]
  have hp : 2 ^ m = 2 * 2 ^ (m - 1) := pow_two_pred m (by omega)
  have hfirst : n - 2 ^ (m - 1) ≤ n - 1 := by omega
  exact le_trans (min_le_left _ _) hfirst

private lemma a_pow_two (m : ℕ) (hm : 1 ≤ m) : a (2 ^ m) = 2 ^ (m - 1) := by
  rw [a_dyadic m hm (2 ^ m) le_rfl (by exact pow_two_mono (by omega : m ≤ m + 1))]
  have hp : 2 ^ m = 2 * 2 ^ (m - 1) := pow_two_pred m (by omega)
  rw [show 2 ^ m - 2 ^ (m - 1) = 2 ^ (m - 1) by omega]
  exact min_eq_left (by exact pow_two_mono (by omega : m - 1 ≤ m))

private lemma aIter_pos (k n : ℕ) (hn : 1 ≤ n) : 1 ≤ aIter k n := by
  induction k with
  | zero => simpa
  | succ k ih =>
      rw [aIter_succ]
      exact a_pos _

private lemma aIter_le_self (k n : ℕ) (hn : 1 ≤ n) : aIter k n ≤ n := by
  induction k with
  | zero => simpa
  | succ k ih =>
      rw [aIter_succ]
      exact le_trans (a_le_self _ (aIter_pos k n hn)) ih

private lemma aIter_le_pred (k n : ℕ) (hk : 1 ≤ k) (hn : 2 ≤ n) :
    aIter k n ≤ n - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  induction k generalizing n with
  | zero => simpa using a_le_pred n hn
  | succ k ih =>
      rw [aIter_succ]
      exact le_trans (a_le_self _ (aIter_pos (k + 1) n (by omega))) (ih n hn (by omega))

private lemma aIter_mono (k : ℕ) : Monotone (aIter k) := by
  induction k with
  | zero => intro x y h; exact h
  | succ k ih =>
      intro x y h
      rw [aIter_succ, aIter_succ]
      exact a_mono (ih h)

/-! ### Lemma 3: dyadic closed form of every iterate -/

private lemma aIter_small (k n : ℕ) (hk : 1 ≤ k) (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ k) :
    aIter k n = 1 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst k
        rw [aIter_one]
        exact a_of_le_two n hn2
      · have hk1 : 1 ≤ k := by omega
        rw [aIter_succ_last]
        have hp : a (2 ^ (k + 1)) = 2 ^ k := by
          simpa only [show k + 1 - 1 = k by omega] using a_pow_two (k + 1) (by omega)
        exact ih (a n) hk1 (a_pos n) (le_trans (a_mono hn2) (le_of_eq hp))

private lemma aIter_dyadic (k m n : ℕ) (hk : 1 ≤ k) (hm : k ≤ m)
    (hlo : 2 ^ m ≤ n) (hhi : n ≤ 2 ^ (m + 1)) :
    aIter k n = min (n - 2 ^ m + 2 ^ (m - k)) (2 ^ (m + 1 - k)) := by
  induction k generalizing m n with
  | zero => omega
  | succ k ih =>
      by_cases hk0 : k = 0
      · subst k
        change a n = min (n - 2 ^ m + 2 ^ (m - 1)) (2 ^ m)
        rw [a_dyadic m (by omega) n hlo hhi]
        have hp : 2 ^ m = 2 * 2 ^ (m - 1) := pow_two_pred m (by omega)
        congr 1
        omega
      · have hk1 : 1 ≤ k := by omega
        have hm1 : k ≤ m - 1 := by omega
        have hpow_m1 : 2 ^ m = 2 * 2 ^ (m - 1) := pow_two_pred m (by omega)
        have hpow_m2 : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := pow_two_pred (m - 1) (by omega)
        have hpow_mk : 2 ^ (m - k) = 2 * 2 ^ (m - (k + 1)) := by
          calc
            2 ^ (m - k) = 2 ^ ((m - (k + 1)) + 1) := by congr 1; omega
            _ = 2 * 2 ^ (m - (k + 1)) := pow_two_succ _
        have hlepow : 2 ^ (m - (k + 1)) ≤ 2 ^ (m - 2) :=
          pow_two_mono (by omega : m - (k + 1) ≤ m - 2)
        let n0 := 2 ^ m + 2 ^ (m - (k + 1))
        have hn0_lo : 2 ^ m ≤ n0 := by dsimp only [n0]; omega
        have hn0_hi : n0 ≤ 2 ^ (m + 1) := by
          dsimp only [n0]
          have : 2 ^ (m - (k + 1)) ≤ 2 ^ m := pow_two_mono (by omega)
          omega
        have han0 : a n0 = n0 - 2 ^ (m - 1) := by
          rw [a_dyadic m (by omega) n0 hn0_lo hn0_hi]
          exact min_eq_left (by omega)
        have he1 : (m - 1) - k = m - (k + 1) := by omega
        have he2 : (m - 1) + 1 - k = m - k := by omega
        have he3 : m + 1 - (k + 1) = m - k := by omega
        rw [aIter_succ_last]
        by_cases hle : n ≤ n0
        · have hn_upper : n ≤ 3 * 2 ^ (m - 1) := by
            dsimp only [n0] at hle
            omega
          have han : a n = n - 2 ^ (m - 1) := by
            rw [a_dyadic m (by omega) n hlo hhi]
            exact min_eq_left (by omega)
          have hih := ih (m - 1) (a n) hk1 hm1 (by omega) (by omega)
          rw [han] at hih ⊢
          rw [hih, he1, he2, he3]
          congr 1
          omega
        · have hge : n0 ≤ n := by omega
          have hih0 : aIter k (a n0) = 2 ^ (m - k) := by
            rw [han0]
            have hih := ih (m - 1) (n0 - 2 ^ (m - 1)) hk1 hm1 (by omega) (by omega)
            rw [hih, he1, he2]
            have hfirst : (n0 - 2 ^ (m - 1) - 2 ^ (m - 1) + 2 ^ (m - (k + 1))) =
                2 ^ (m - k) := by
              dsimp only [n0]
              omega
            rw [hfirst]
            exact min_self _
          have htop : aIter k (a (2 ^ (m + 1))) = 2 ^ (m - k) := by
            have hp : a (2 ^ (m + 1)) = 2 ^ m := by
              simpa only [show m + 1 - 1 = m by omega] using a_pow_two (m + 1) (by omega)
            rw [hp]
            have hih := ih m (2 ^ m) hk1 (by omega) le_rfl
              (by exact pow_two_mono (by omega : m ≤ m + 1))
            rw [hih]
            have hfirst : 2 ^ m - 2 ^ m + 2 ^ (m - k) = 2 ^ (m - k) := by omega
            rw [hfirst]
            have hlepow' : 2 ^ (m - k) ≤ 2 ^ (m + 1 - k) :=
              pow_two_mono (by omega : m - k ≤ m + 1 - k)
            exact min_eq_left hlepow'
          have hmono1 : aIter (k + 1) n0 ≤ aIter (k + 1) n := aIter_mono (k + 1) hge
          have hmono2 : aIter (k + 1) n ≤ aIter (k + 1) (2 ^ (m + 1)) :=
            aIter_mono (k + 1) hhi
          rw [aIter_succ_last k n0, aIter_succ_last k n] at hmono1
          rw [aIter_succ_last k n, aIter_succ_last k (2 ^ (m + 1))] at hmono2
          have hlower : 2 ^ (m - k) ≤ aIter k (a n) := by
            rw [← hih0]
            exact hmono1
          have hupper : aIter k (a n) ≤ 2 ^ (m - k) := by
            rw [← htop]
            exact hmono2
          have hval : aIter k (a n) = 2 ^ (m - k) := le_antisymm hupper hlower
          rw [hval, he3]
          have hfirst : 2 ^ (m - k) ≤ n - 2 ^ m + 2 ^ (m - (k + 1)) := by omega
          exact (min_eq_right hfirst).symm

/-! ### Lemma 4: preceding-block plateau lemma -/

private lemma aIter_plateau (k m x : ℕ) (hk : 2 ≤ k) (hm : k ≤ m)
    (hlo : (2 ^ k - 1) * 2 ^ (m - k) ≤ x) (hhi : x ≤ 2 ^ k * 2 ^ (m - k)) :
    aIter k x = 2 ^ (m - k) := by
  by_cases hmk : m = k
  · subst m
    have hpow0 : 2 ^ (k - k) = 1 := by rw [show k - k = 0 by omega]; norm_num
    rw [hpow0, mul_one] at hlo hhi
    have hx1 : 1 ≤ x := by
      have hkpow : 4 ≤ 2 ^ k := pow_two_mono hk
      omega
    simpa using aIter_small k x (by omega) hx1 hhi
  · have hmk1 : k + 1 ≤ m := by omega
    let u := 2 ^ (m - 1 - k)
    have hu_pos : 0 < u := by dsimp only [u]; positivity
    have hpow_h : 2 ^ (m - k) = 2 * u := by
      dsimp only [u]
      calc
        2 ^ (m - k) = 2 ^ ((m - 1 - k) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (m - 1 - k) := pow_two_succ _
    have hpow_m : 2 ^ m = 2 ^ k * 2 ^ (m - k) := by
      calc
        2 ^ m = 2 ^ (k + (m - k)) := by congr 1; omega
        _ = 2 ^ k * 2 ^ (m - k) := pow_add 2 k (m - k)
    have hpow_m1 : 2 ^ (m - 1) = 2 ^ k * u := by
      dsimp only [u]
      calc
        2 ^ (m - 1) = 2 ^ (k + (m - 1 - k)) := by congr 1; omega
        _ = 2 ^ k * 2 ^ (m - 1 - k) := pow_add 2 k (m - 1 - k)
    have hkpow4 : 4 ≤ 2 ^ k := pow_two_mono hk
    have hcoef : 2 ^ k + 1 ≤ 2 * (2 ^ k - 1) := by omega
    have hxlo' : 2 ^ k * u + u ≤ (2 ^ k - 1) * (2 * u) := by
      calc
        2 ^ k * u + u = (2 ^ k + 1) * u := by ring
        _ ≤ (2 * (2 ^ k - 1)) * u := Nat.mul_le_mul_right u hcoef
        _ = (2 ^ k - 1) * (2 * u) := by ring
    rw [← hpow_h] at hxlo'
    have hxlo : 2 ^ (m - 1) + 2 ^ (m - 1 - k) ≤ x := by
      rw [hpow_m1]
      change 2 ^ k * u + u ≤ x
      exact le_trans hxlo' hlo
    have hxhi : x ≤ 2 ^ m := by omega
    have hxhi' : x ≤ 2 ^ ((m - 1) + 1) := by
      rw [show (m - 1) + 1 = m by omega]
      exact hxhi
    rw [aIter_dyadic k (m - 1) x (by omega) (by omega) (by omega) hxhi']
    have harg : x - 2 ^ (m - 1) + 2 ^ (m - 1 - k) ≥ 2 ^ (m - k) := by
      rw [hpow_m1, hpow_h]
      change x - (2 ^ k * u) + u ≥ 2 * u
      omega
    rw [show m - 1 + 1 - k = m - k by omega]
    exact min_eq_right harg

/-! ### Evaluation helpers -/

private lemma a_ramp (m n : ℕ) (hm : 1 ≤ m) (hlo : 2 ^ m ≤ n)
    (hhi : n ≤ 3 * 2 ^ (m - 1)) : a n = n - 2 ^ (m - 1) := by
  rw [a_dyadic m hm n hlo (by have hp := pow_two_pred m hm; omega)]
  exact min_eq_left (by have hp := pow_two_pred m hm; omega)

private lemma a_plateau (m n : ℕ) (hm : 1 ≤ m) (hlo : 3 * 2 ^ (m - 1) ≤ n)
    (hhi : n ≤ 2 ^ (m + 1)) : a n = 2 ^ m := by
  rw [a_dyadic m hm n (by have hp := pow_two_pred m hm; omega) hhi]
  exact min_eq_right (by have hp := pow_two_pred m hm; omega)

private lemma aIterk_ramp (k m n : ℕ) (hk : 1 ≤ k) (hm : k ≤ m)
    (hlo : 2 ^ m ≤ n) (hhi : n ≤ 2 ^ m + 2 ^ (m - k)) :
    aIter k n = n - 2 ^ m + 2 ^ (m - k) := by
  rw [aIter_dyadic k m n hk hm hlo (by
    have : 2 ^ (m - k) ≤ 2 ^ m := pow_two_mono (by omega)
    omega)]
  have hp : 2 ^ (m + 1 - k) = 2 * 2 ^ (m - k) := by
    calc
      2 ^ (m + 1 - k) = 2 ^ ((m - k) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (m - k) := pow_two_succ _
  exact min_eq_left (by omega)

private lemma aIterk_plateau (k m n : ℕ) (hk : 1 ≤ k) (hm : k ≤ m)
    (hlo : 2 ^ m + 2 ^ (m - k) ≤ n) (hhi : n ≤ 2 ^ (m + 1)) :
    aIter k n = 2 ^ (m + 1 - k) := by
  have hlo' : 2 ^ m ≤ n := le_trans (Nat.le_add_right (2 ^ m) (2 ^ (m - k))) hlo
  rw [aIter_dyadic k m n hk hm hlo' hhi]
  have hp : 2 ^ (m + 1 - k) = 2 * 2 ^ (m - k) := by
    calc
      2 ^ (m + 1 - k) = 2 ^ ((m - k) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (m - k) := pow_two_succ _
  have hfirst : 2 ^ (m + 1 - k) ≤ n - 2 ^ m + 2 ^ (m - k) := by omega
  exact min_eq_right hfirst

/-! ### Theorem 1: Conjecture (iv) -/

private lemma conjecture_iv (n : ℕ) (hn : 2 ≤ n) : ConjIV n := by
  unfold ConjIV
  by_cases hn4 : 4 ≤ n
  · let m := Nat.log 2 n
    have hm2 : 2 ≤ m := by
      dsimp only [m]
      exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 2 ≤ n)
    let q := 2 ^ (m - 2)
    have hq : 0 < q := by dsimp only [q]; positivity
    have hpow_m : 2 ^ m = 4 * q := by
      dsimp only [q]
      calc
        2 ^ m = 2 ^ ((m - 2) + 2) := by congr 1; omega
        _ = 2 ^ (m - 2) * 4 := by rw [pow_add]; norm_num
        _ = 4 * 2 ^ (m - 2) := by ring
    have hpow_m1 : 2 ^ (m - 1) = 2 * q := by
      dsimp only [q]
      calc
        2 ^ (m - 1) = 2 ^ ((m - 2) + 1) := by congr 1; omega
        _ = 2 * 2 ^ (m - 2) := pow_two_succ _
    have hpow_mnext : 2 ^ (m + 1) = 8 * q := by
      rw [pow_two_succ m, hpow_m]
      ring
    have hloglo : 2 ^ m ≤ n := by
      dsimp only [m]
      exact Nat.pow_log_le_self 2 (by omega)
    have hnlo : 4 * q ≤ n := by omega
    have hnhi : n ≤ 8 * q := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      change n < 2 ^ (m + 1) at this
      omega
    have ha_n : a n = if n ≤ 6 * q then n - 2 * q else 4 * q := by
      split_ifs with h
      · simpa [hpow_m1] using a_ramp m n (by omega) (by omega) (by omega)
      · simpa [hpow_m] using a_plateau m n (by omega) (by omega) (by omega)
    have ha2_n : aIter 2 n = if n ≤ 5 * q then n - 3 * q else 2 * q := by
      have hi := aIter_dyadic 2 m n (by omega) (by omega)
        (by omega) (by omega)
      change aIter 2 n = min (n - 2 ^ m + 2 ^ (m - 2)) (2 ^ (m - 1)) at hi
      rw [hpow_m, hpow_m1] at hi
      dsimp only [q] at hi
      change aIter 2 n = min (n - 4 * q + q) (2 * q) at hi
      rw [hi]
      split_ifs with h
      · rw [min_eq_left (by omega)]
        omega
      · exact min_eq_right (by omega)
    rw [ha_n, ha2_n]
    have hp2 : 2 ^ ((m - 1) - 1) = q := by
      rw [show (m - 1) - 1 = m - 2 by omega]
    have hp3 : 2 ^ ((m - 1) + 1) = 4 * q := by
      rw [show (m - 1) + 1 = m by omega, hpow_m]
    by_cases h5 : n ≤ 5 * q
    · rw [if_pos h5]
      rw [if_pos (by omega : n ≤ 6 * q)]
      have ha3q : a (3 * q) = 2 * q := by
        simpa [hp3, hpow_m1] using
          a_plateau (m - 1) (3 * q) (by omega) (by omega) (by omega)
      have hsub : n - (n - 3 * q) = 3 * q := by omega
      rw [hsub, ha3q]
      omega
    · rw [if_neg h5]
      by_cases h6 : n ≤ 6 * q
      · rw [if_pos h6]
        have ha : a (n - 2 * q) = 2 * q := by
          simpa [hp3, hpow_m1] using a_plateau (m - 1) (n - 2 * q) (by omega)
            (by omega) (by omega)
        rw [ha]
        omega
      · rw [if_neg h6]
        have ha : a (n - 2 * q) = (n - 2 * q) - 2 * q := by
          simpa [hpow_m1] using a_ramp m (n - 2 * q) (by omega) (by omega) (by omega)
        rw [ha]
        omega
  · interval_cases n <;> norm_num [a]

/-! ### Dyadic block setup and Theorem 2: Conjecture (iii) -/

private lemma dyadic_setup (n : ℕ) (hn4 : 4 ≤ n) :
    ∃ m q : ℕ, 2 ≤ m ∧ 0 < q ∧ q = 2 ^ (m - 2) ∧
      2 ^ m = 4 * q ∧ 2 ^ (m - 1) = 2 * q ∧ 2 ^ (m + 1) = 8 * q ∧
      4 * q ≤ n ∧ n ≤ 8 * q := by
  let m := Nat.log 2 n
  have hm2 : 2 ≤ m := by
    dsimp only [m]
    exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 2 ≤ n)
  let q := 2 ^ (m - 2)
  have hq : 0 < q := by dsimp only [q]; positivity
  have hpow_m : 2 ^ m = 4 * q := by
    dsimp only [q]
    calc
      2 ^ m = 2 ^ ((m - 2) + 2) := by congr 1; omega
      _ = 2 ^ (m - 2) * 4 := by rw [pow_add]; norm_num
      _ = 4 * 2 ^ (m - 2) := by ring
  have hpow_m1 : 2 ^ (m - 1) = 2 * q := by
    dsimp only [q]
    calc
      2 ^ (m - 1) = 2 ^ ((m - 2) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (m - 2) := pow_two_succ _
  have hpow_mnext : 2 ^ (m + 1) = 8 * q := by
    rw [pow_two_succ m, hpow_m]
    ring
  have hloglo : 2 ^ m ≤ n := by
    dsimp only [m]
    exact Nat.pow_log_le_self 2 (by omega)
  have hloghi : n ≤ 2 ^ (m + 1) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    change n < 2 ^ (m + 1) at this
    omega
  exact ⟨m, q, hm2, hq, rfl, hpow_m, hpow_m1, hpow_mnext,
    by omega, by omega⟩

private lemma conjecture_iii (n : ℕ) (hn : 2 ≤ n) : ConjIII n := by
  unfold ConjIII
  by_cases hn4 : 4 ≤ n
  · obtain ⟨m, q, hm2, hq, hqdef, hpow_m, hpow_m1, hpow_mnext, hnlo, hnhi⟩ :=
      dyadic_setup n hn4
    have hp2 : 2 ^ ((m - 1) - 1) = q := by
      rw [show (m - 1) - 1 = m - 2 by omega, hqdef]
    have hp3 : 2 ^ ((m - 1) + 1) = 4 * q := by
      rw [show (m - 1) + 1 = m by omega, hpow_m]
    have h_low_ramp : ∀ x, 2 * q ≤ x → x ≤ 3 * q → a x = x - q := by
      intro x hxlo hxhi
      simpa [hp2, hpow_m1] using a_ramp (m - 1) x (by omega) (by omega) (by omega)
    have h_low_plat : ∀ x, 3 * q ≤ x → x ≤ 4 * q → a x = 2 * q := by
      intro x hxlo hxhi
      simpa [hp2, hp3, hpow_m1] using a_plateau (m - 1) x (by omega) (by omega) (by omega)
    have h_up_ramp : ∀ x, 4 * q ≤ x → x ≤ 6 * q → a x = x - 2 * q := by
      intro x hxlo hxhi
      simpa [hpow_m1] using a_ramp m x (by omega) (by omega) (by omega)
    have h_up_plat : ∀ x, 6 * q ≤ x → x ≤ 8 * q → a x = 4 * q := by
      intro x hxlo hxhi
      simpa [hpow_m] using a_plateau m x (by omega) (by omega) (by omega)
    have han : a n = if n ≤ 6 * q then n - 2 * q else 4 * q := by
      split_ifs with h
      · exact h_up_ramp n (by omega) (by omega)
      · exact h_up_plat n (by omega) (by omega)
    have ha2n : aIter 2 n = if n ≤ 5 * q then n - 3 * q else 2 * q := by
      have hi := aIter_dyadic 2 m n (by omega) (by omega) (by omega) (by omega)
      change aIter 2 n = min (n - 2 ^ m + 2 ^ (m - 2)) (2 ^ (m - 1)) at hi
      rw [hpow_m, hpow_m1] at hi
      rw [← hqdef] at hi
      change aIter 2 n = min (n - 4 * q + q) (2 * q) at hi
      rw [hi]
      split_ifs with h
      · rw [min_eq_left (by omega)]
        omega
      · exact min_eq_right (by omega)
    set x1 := n - a n
    set x2 := n - a x1
    set x3 := n - a x2
    change aIter 2 n = a x3
    by_cases h5 : n ≤ 5 * q
    · rw [if_pos h5] at ha2n
      rw [if_pos (by omega : n ≤ 6 * q)] at han
      rw [ha2n]
      have hx1 : x1 = 2 * q := by dsimp only [x1]; rw [han]; omega
      have hax1 : a x1 = q := by
        rw [hx1, h_low_ramp (2 * q) (by omega) (by omega)]
        omega
      have hx2 : x2 = n - q := by dsimp only [x2]; rw [hax1]
      have hax2 : a x2 = 2 * q := by rw [hx2]; exact h_low_plat (n - q) (by omega) (by omega)
      have hx3 : x3 = n - 2 * q := by dsimp only [x3]; rw [hax2]
      have hax3 : a x3 = n - 3 * q := by
        rw [hx3]
        have := h_low_ramp (n - 2 * q) (by omega) (by omega)
        omega
      rw [hax3]
    · rw [if_neg h5] at ha2n
      by_cases h6 : n ≤ 6 * q
      · rw [if_pos h6] at han
        rw [ha2n]
        have hx1 : x1 = 2 * q := by dsimp only [x1]; rw [han]; omega
        have hax1 : a x1 = q := by
          rw [hx1, h_low_ramp (2 * q) (by omega) (by omega)]
          omega
        have hx2 : x2 = n - q := by dsimp only [x2]; rw [hax1]
        have hax2 : a x2 = n - 3 * q := by
          rw [hx2]
          have := h_up_ramp (n - q) (by omega) (by omega)
          omega
        have hx3 : x3 = 3 * q := by dsimp only [x3]; rw [hax2]; omega
        have hax3 : a x3 = 2 * q := by rw [hx3]; exact h_low_plat _ (by omega) (by omega)
        rw [hax3]
      · rw [if_neg h6] at han
        by_cases h7 : n ≤ 7 * q
        · rw [ha2n]
          have hx1 : x1 = n - 4 * q := by dsimp only [x1]; rw [han]
          have hax1 : a x1 = n - 5 * q := by
            rw [hx1]
            have := h_low_ramp (n - 4 * q) (by omega) (by omega)
            omega
          have hx2 : x2 = 5 * q := by dsimp only [x2]; rw [hax1]; omega
          have hax2 : a x2 = 3 * q := by
            rw [hx2]
            have := h_up_ramp (5 * q) (by omega) (by omega)
            omega
          have hx3 : x3 = n - 3 * q := by dsimp only [x3]; rw [hax2]
          have hax3 : a x3 = 2 * q := by rw [hx3]; exact h_low_plat _ (by omega) (by omega)
          rw [hax3]
        · rw [ha2n]
          have hx1 : x1 = n - 4 * q := by dsimp only [x1]; rw [han]
          have hax1 : a x1 = 2 * q := by rw [hx1]; exact h_low_plat (n - 4 * q) (by omega) (by omega)
          have hx2 : x2 = n - 2 * q := by dsimp only [x2]; rw [hax1]
          have hax2 : a x2 = n - 4 * q := by
            rw [hx2]
            have := h_up_ramp (n - 2 * q) (by omega) (by omega)
            omega
          have hx3 : x3 = 4 * q := by dsimp only [x3]; rw [hax2]; omega
          have hax3 : a x3 = 2 * q := by rw [hx3]; exact h_low_plat _ (by omega) (by omega)
          rw [hax3]
  · interval_cases n <;> norm_num [a]

/-! ### Corollaries 1 and 2: Conjectures (i) and (ii) -/

private lemma conjecture_i (n : ℕ) (hn : 2 ≤ n) : ConjI n := by
  unfold ConjI
  set x1 := n - a n
  set x2 := n - a x1
  set x3 := n - a x2
  set x4 := n - a x3
  change a n + a x4 = n
  have h3 := conjecture_iii n hn
  unfold ConjIII at h3
  change aIter 2 n = a x3 at h3
  have hx4 : x4 = n - aIter 2 n := by dsimp only [x4]; rw [← h3]
  have h4 := conjecture_iv n hn
  unfold ConjIV at h4
  change n - a n = a (n - aIter 2 n) at h4
  rw [hx4, ← h4]
  have hle := a_le_self n (by omega : 1 ≤ n)
  omega

private lemma conjecture_ii (n : ℕ) (hn : 2 ≤ n) : ConjII n := by
  unfold ConjII
  set x1 := n - a n
  set x2 := n - a x1
  set x3 := n - a x2
  set x4 := n - a x3
  set x5 := n - a x4
  have h1 := conjecture_i n hn
  unfold ConjI at h1
  change a n + a x4 = n at h1
  have hax4 : a x4 = n - a n := by omega
  have hx5 : x5 = a n := by
    dsimp only [x5]
    rw [hax4]
    have hle := a_le_self n (by omega : 1 ≤ n)
    omega
  rw [hx5]
  have h3 := conjecture_iii n hn
  unfold ConjIII at h3
  change aIter 2 n = a x3 at h3
  change a x3 = aIter 2 n
  exact h3.symm

/-! ### Theorem 3: Conjecture (vi) -/

private lemma conjecture_vi (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) : ConjVI k n := by
  unfold ConjVI
  by_cases hsmall : n ≤ 2 ^ k
  · have hak : aIter k n = 1 := aIter_small k n (by omega) (by omega) hsmall
    have hy1_lt : n - 1 < 2 ^ k := by
      have hkpow : 2 ^ k ≥ 4 := pow_two_mono hk
      omega
    have hak_n1 : aIter k (n - 1) = 1 :=
      aIter_small k (n - 1) (by omega) (by omega) (le_of_lt hy1_lt)
    set y1 := n - aIter k n
    set y2 := n - aIter k y1
    set y3 := n - aIter k y2
    change aIter k y1 = aIter k y3
    have hy1 : y1 = n - 1 := by dsimp only [y1]; rw [hak]
    have hay1 : aIter k y1 = 1 := by rw [hy1]; exact hak_n1
    have hy2 : y2 = n - 1 := by dsimp only [y2]; rw [hay1]
    have hay2 : aIter k y2 = 1 := by rw [hy2]; exact hak_n1
    have hy3 : y3 = n - 1 := by dsimp only [y3]; rw [hay2]
    rw [hay1, hy3]
    exact hak_n1.symm
  · have hn_gt : 2 ^ k < n := by omega
    let m := Nat.log 2 n
    have hm : k ≤ m := by
      dsimp only [m]
      exact Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ k ≤ n)
    have hloglo : 2 ^ m ≤ n := by
      dsimp only [m]
      exact Nat.pow_log_le_self 2 (by omega)
    have hloghi : n ≤ 2 ^ (m + 1) := by
      have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
      change n < 2 ^ (m + 1) at this
      omega
    let h := 2 ^ (m - k)
    have hhpos : 0 < h := by dsimp only [h]; positivity
    have hkpow4 : 4 ≤ 2 ^ k := pow_two_mono hk
    have hKh : 2 ^ k * h = 2 ^ m := by
      dsimp only [h]
      calc
        2 ^ k * 2 ^ (m - k) = 2 ^ (k + (m - k)) := (pow_add 2 k (m - k)).symm
        _ = 2 ^ m := by congr 1; omega
    have hP2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_two_succ m
    have h4h : 4 * h ≤ 2 ^ k * h := Nat.mul_le_mul_right h hkpow4
    have hle_h_P : h ≤ 2 ^ m := by rw [← hKh]; omega
    have hprev : ∀ x, 2 ^ m - h ≤ x → x ≤ 2 ^ m → aIter k x = h := by
      intro x hxlo hxhi
      have h1 : (2 ^ k - 1) * h ≤ x := by
        rw [Nat.sub_mul, one_mul, hKh]
        exact hxlo
      have h2 : x ≤ 2 ^ k * h := by rw [hKh]; exact hxhi
      exact aIter_plateau k m x hk hm h1 h2
    have hramp : ∀ x, 2 ^ m ≤ x → x ≤ 2 ^ m + h →
        aIter k x = x - 2 ^ m + h := by
      intro x hxlo hxhi
      exact aIterk_ramp k m x (by omega) hm hxlo hxhi
    have hplat : ∀ x, 2 ^ m + h ≤ x → x ≤ 2 ^ (m + 1) →
        aIter k x = 2 * h := by
      intro x hxlo hxhi
      have hp : 2 ^ (m + 1 - k) = 2 * h := by
        dsimp only [h]
        calc
          2 ^ (m + 1 - k) = 2 ^ ((m - k) + 1) := by congr 1; omega
          _ = 2 * 2 ^ (m - k) := pow_two_succ _
      simpa [hp] using aIterk_plateau k m x (by omega) hm hxlo hxhi
    set y1 := n - aIter k n
    set y2 := n - aIter k y1
    set y3 := n - aIter k y2
    change aIter k y1 = aIter k y3
    by_cases hc1 : n ≤ 2 ^ m + h
    · have hank : aIter k n = n - 2 ^ m + h := hramp n hloglo hc1
      have hy1v : y1 = 2 ^ m - h := by dsimp only [y1]; rw [hank]; omega
      have hay1 : aIter k y1 = h := by rw [hy1v]; exact hprev _ (by omega) (Nat.sub_le _ _)
      have hy2v : y2 = n - h := by dsimp only [y2]; rw [hay1]
      have hay2 : aIter k y2 = h := by
        rw [hy2v]
        exact hprev _ (by omega) (by omega)
      have hy3v : y3 = n - h := by dsimp only [y3]; rw [hay2]
      rw [hay1, hy3v]
      rw [hy2v] at hay2
      exact hay2.symm
    · by_cases hc2 : n ≤ 2 ^ m + 2 * h
      · have hank : aIter k n = 2 * h := hplat n (by omega) hloghi
        have hy1v : y1 = n - 2 * h := by dsimp only [y1]; rw [hank]
        have hay1 : aIter k y1 = h := by
          rw [hy1v]
          exact hprev _ (by omega) (by omega)
        have hy2v : y2 = n - h := by dsimp only [y2]; rw [hay1]
        have hay2 : aIter k y2 = n - 2 ^ m := by
          rw [hy2v]
          have := hramp (n - h) (by omega) (by omega)
          omega
        have hy3v : y3 = 2 ^ m := by dsimp only [y3]; rw [hay2]; omega
        have hay3 : aIter k y3 = h := by
          rw [hy3v]
          exact hprev _ (Nat.sub_le _ _) le_rfl
        rw [hay1, hay3]
      · by_cases hc3 : n ≤ 2 ^ m + 3 * h
        · have hank : aIter k n = 2 * h := hplat n (by omega) hloghi
          have hy1v : y1 = n - 2 * h := by dsimp only [y1]; rw [hank]
          have hay1 : aIter k y1 = n - 2 ^ m - h := by
            rw [hy1v]
            have := hramp (n - 2 * h) (by omega) (by omega)
            omega
          have hy2v : y2 = 2 ^ m + h := by dsimp only [y2]; rw [hay1]; omega
          have hay2 : aIter k y2 = 2 * h := by
            rw [hy2v]
            exact hplat _ (by omega) (by omega)
          have hy3v : y3 = n - 2 * h := by dsimp only [y3]; rw [hay2]
          have hay3 : aIter k y3 = n - 2 ^ m - h := by
            rw [hy3v]
            have := hramp (n - 2 * h) (by omega) (by omega)
            omega
          rw [hay1, hay3]
        · have hank : aIter k n = 2 * h := hplat n (by omega) hloghi
          have hy1v : y1 = n - 2 * h := by dsimp only [y1]; rw [hank]
          have hay1 : aIter k y1 = 2 * h := by
            rw [hy1v]
            exact hplat _ (by omega) (by omega)
          have hy2v : y2 = n - 2 * h := by dsimp only [y2]; rw [hay1]
          have hay2 : aIter k y2 = 2 * h := by
            rw [hy2v, ← hy1v]
            exact hay1
          have hy3v : y3 = n - 2 * h := by dsimp only [y3]; rw [hay2]
          rw [hay1, hy3v, ← hy2v]
          exact hay2.symm

/-! ### Corollary 3: Conjecture (v) -/

private lemma conjecture_v (n : ℕ) (hn : 2 ≤ n) : ConjV n := by
  unfold ConjV
  have h4 := conjecture_iv n hn
  unfold ConjIV at h4
  have ha_eq : a (n - a n) = aIter 2 (n - aIter 2 n) := by
    calc
      a (n - a n) = a (a (n - aIter 2 n)) := by rw [h4]
      _ = aIter 2 (n - aIter 2 n) := rfl
  have h6 := conjecture_vi 2 n (by omega) hn
  unfold ConjVI at h6
  change aIter 2 (n - aIter 2 n) =
    aIter 2 (n - aIter 2 (n - aIter 2 (n - aIter 2 n))) at h6
  exact ha_eq.trans h6

/-! ### Main theorem: all six conjectures and sharpness -/

theorem bala_conjecture_i (n : ℕ) (hn : 2 ≤ n) : ConjI n := conjecture_i n hn
theorem bala_conjecture_ii (n : ℕ) (hn : 2 ≤ n) : ConjII n := conjecture_ii n hn
theorem bala_conjecture_iii (n : ℕ) (hn : 2 ≤ n) : ConjIII n := conjecture_iii n hn
theorem bala_conjecture_iv (n : ℕ) (hn : 2 ≤ n) : ConjIV n := conjecture_iv n hn
theorem bala_conjecture_v (n : ℕ) (hn : 2 ≤ n) : ConjV n := conjecture_v n hn
theorem bala_conjecture_vi (k n : ℕ) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ConjVI k n := conjecture_vi k n hk hn

theorem bala_conjectures_all (n : ℕ) (hn : 2 ≤ n) :
    ConjI n ∧ ConjII n ∧ ConjIII n ∧ ConjIV n ∧ ConjV n :=
  ⟨conjecture_i n hn, conjecture_ii n hn, conjecture_iii n hn,
    conjecture_iv n hn, conjecture_v n hn⟩

/-- Conjecture (vi) fails at `k = 1`, `n = 5`, so `k ≥ 2` is sharp. -/
theorem bala_conj_vi_fails_at_k_one : ¬ ConjVI 1 5 := by
  norm_num [ConjVI, a]

#print axioms ProofGen.A006165.bala_conjecture_i
#print axioms ProofGen.A006165.bala_conjecture_ii
#print axioms ProofGen.A006165.bala_conjecture_iii
#print axioms ProofGen.A006165.bala_conjecture_iv
#print axioms ProofGen.A006165.bala_conjecture_v
#print axioms ProofGen.A006165.bala_conjecture_vi
#print axioms ProofGen.A006165.bala_conjectures_all

end ProofGen.A006165
