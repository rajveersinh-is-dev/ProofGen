module

public import ProofGen.Erdos479.Phase11DivisorSpectrum

/-!
# Erdős Problem 479: Phase 47 — New Kernel-Verified Direct-Scan Seed Witnesses

Direct scan (`pow(2, n, n) == k % n`, all `n`, no skipping; Phase 47 S1
census: 87 values of `k` scanned to `NMAX ≥ 20,000,000`, 746 hits) found
new nontrivial elements of `A k` beyond those previously formalized in
this repository. This module kernel-verifies **51 witnesses** via the
Phase 11 self-log pair theorems (`selfLog_mem_A`, `selfLog_two_mul_mem_A`):
4 from the initial probe (`3763, 1803962 ∈ A 12`; `1010 ∈ A 14`;
`2951 ∈ A 20`) and 47 batch witnesses (one per newly covered `k`:
negative `k ∈ {-70,-66,-62,-58,-54,-50,-46,-42,-38,-26,-22,-19,-17,-15,-14,-10,-9,-5}`
and positive `k ∈ {15,19,26,28,30,31,34,35,38,39,41,43,45,47,49,50,52,54,56,58,60,62,66,78,82,86,90,94,98}`),
each recorded with its factorization and self-log pair `(p, a)`.

Notes: `maxRecDepth` is raised on the large-exponent `decide`s (the proof
terms are still kernel-checked; no `sorry`/native evaluation is used).
One witness (`2817889 ∈ A (-62)`, exponent `68729`) instead proves its
divisibility hypothesis by exponent reduction modulo the order of `2`
in `ZMod 41`. Already-formalized hits were excluded (`19147 ∈ A 5` and
`262279 ∈ A 11` in `SubclassClassification`; `3175999 ∈ A 21` in Phase 8).

These are new elements of the respective `A k`; they do not by themselves
prove infinitude for any `k`. (For `k = 12` the previously formalized
nontrivial witnesses were `125714, 167716`; for `k = 14`, `9227438`.)
-/

@[expose] public section

namespace ProofGen.Erdos479

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `3763 = 53 * 71 ∈ A 12`
(self-log pair `p = 71`, `a = 53`). -/
theorem mem_A_12_3763 : 3763 ∈ A 12 := by
  have h := selfLog_mem_A (k := 12) (p := 71) (a := 53)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 10000 in
/-- **New witness (Phase 47 direct scan):** `1803962 = 2 * 179 * 5039 ∈ A 12`
(self-log pair `p = 5039`, `a = 179`). -/
theorem mem_A_12_1803962 : 1803962 ∈ A 12 := by
  have h := selfLog_two_mul_mem_A (k := 12) (p := 5039) (a := 179)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `1010 = 2 * 5 * 101 ∈ A 14`
(self-log pair `p = 101`, `a = 5`). -/
theorem mem_A_14_1010 : 1010 ∈ A 14 := by
  have h := selfLog_two_mul_mem_A (k := 14) (p := 101) (a := 5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `2951 = 13 * 227 ∈ A 20`
(self-log pair `p = 227`, `a = 13`). -/
theorem mem_A_20_2951 : 2951 ∈ A 20 := by
  have h := selfLog_mem_A (k := 20) (p := 227) (a := 13)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `489646 = 2 * 47 * 5209 ∈ A (-70)`
(self-log pair `p = 5209`, `a = 47`). -/
theorem mem_A_neg_70_489646 : 489646 ∈ A (-70) := by
  have h := selfLog_two_mul_mem_A (k := (-70)) (p := 5209) (a := 47)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `1090 = 2 * 5 * 109 ∈ A (-66)`
(self-log pair `p = 109`, `a = 5`). -/
theorem mem_A_neg_66_1090 : 1090 ∈ A (-66) := by
  have h := selfLog_two_mul_mem_A (k := (-66)) (p := 109) (a := 5)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `68902 = 2 * 47 * 733 ∈ A (-58)`
(self-log pair `p = 733`, `a = 47`). -/
theorem mem_A_neg_58_68902 : 68902 ∈ A (-58) := by
  have h := selfLog_two_mul_mem_A (k := (-58)) (p := 733) (a := 47)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `16166 = 2 * 59 * 137 ∈ A (-50)`
(self-log pair `p = 137`, `a = 59`). -/
theorem mem_A_neg_50_16166 : 16166 ∈ A (-50) := by
  have h := selfLog_two_mul_mem_A (k := (-50)) (p := 137) (a := 59)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `4154 = 2 * 31 * 67 ∈ A (-46)`
(self-log pair `p = 67`, `a = 31`). -/
theorem mem_A_neg_46_4154 : 4154 ∈ A (-46) := by
  have h := selfLog_two_mul_mem_A (k := (-46)) (p := 67) (a := 31)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `30406 = 2 * 23 * 661 ∈ A (-42)`
(self-log pair `p = 661`, `a = 23`). -/
theorem mem_A_neg_42_30406 : 30406 ∈ A (-42) := by
  have h := selfLog_two_mul_mem_A (k := (-42)) (p := 661) (a := 23)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `1273 = 19 * 67 ∈ A (-54)`
(self-log pair `p = 67`, `a = 19`). -/
theorem mem_A_neg_54_1273 : 1273 ∈ A (-54) := by
  have h := selfLog_mem_A (k := (-54)) (p := 67) (a := 19)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `1639 = 11 * 149 ∈ A (-38)`
(self-log pair `p = 149`, `a = 11`). -/
theorem mem_A_neg_38_1639 : 1639 ∈ A (-38) := by
  have h := selfLog_mem_A (k := (-38)) (p := 149) (a := 11)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `1003 = 17 * 59 ∈ A (-26)`
(self-log pair `p = 59`, `a = 17`). -/
theorem mem_A_neg_26_1003 : 1003 ∈ A (-26) := by
  have h := selfLog_mem_A (k := (-26)) (p := 59) (a := 17)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `9542 = 2 * 13 * 367 ∈ A (-22)`
(self-log pair `p = 367`, `a = 13`). -/
theorem mem_A_neg_22_9542 : 9542 ∈ A (-22) := by
  have h := selfLog_two_mul_mem_A (k := (-22)) (p := 367) (a := 13)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `20077 = 17 * 1181 ∈ A (-19)`
(self-log pair `p = 1181`, `a = 17`). -/
theorem mem_A_neg_19_20077 : 20077 ∈ A (-19) := by
  have h := selfLog_mem_A (k := (-19)) (p := 1181) (a := 17)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `12017 = 61 * 197 ∈ A (-17)`
(self-log pair `p = 197`, `a = 61`). -/
theorem mem_A_neg_17_12017 : 12017 ∈ A (-17) := by
  have h := selfLog_mem_A (k := (-17)) (p := 197) (a := 61)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `3679 = 13 * 283 ∈ A (-15)`
(self-log pair `p = 283`, `a = 13`). -/
theorem mem_A_neg_15_3679 : 3679 ∈ A (-15) := by
  have h := selfLog_mem_A (k := (-15)) (p := 283) (a := 13)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `12127 = 67 * 181 ∈ A (-10)`
(self-log pair `p = 181`, `a = 67`). -/
theorem mem_A_neg_10_12127 : 12127 ∈ A (-10) := by
  have h := selfLog_mem_A (k := (-10)) (p := 181) (a := 67)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `117283 = 17 * 6899 ∈ A (-9)`
(self-log pair `p = 6899`, `a = 17`). -/
theorem mem_A_neg_9_117283 : 117283 ∈ A (-9) := by
  have h := selfLog_mem_A (k := (-9)) (p := 6899) (a := 17)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `1517 = 37 * 41 ∈ A (-5)`
(self-log pair `p = 41`, `a = 37`). -/
theorem mem_A_neg_5_1517 : 1517 ∈ A (-5) := by
  have h := selfLog_mem_A (k := (-5)) (p := 41) (a := 37)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `6635771 = 449 * 14779 ∈ A (-14)`
(self-log pair `p = 14779`, `a = 449`). -/
theorem mem_A_neg_14_6635771 : 6635771 ∈ A (-14) := by
  have h := selfLog_mem_A (k := (-14)) (p := 14779) (a := 449)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `44669 = 19 * 2351 ∈ A (15)`
(self-log pair `p = 2351`, `a = 19`). -/
theorem mem_A_15_44669 : 44669 ∈ A 15 := by
  have h := selfLog_mem_A (k := 15) (p := 2351) (a := 19)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `10081 = 17 * 593 ∈ A (19)`
(self-log pair `p = 593`, `a = 17`). -/
theorem mem_A_19_10081 : 10081 ∈ A 19 := by
  have h := selfLog_mem_A (k := 19) (p := 593) (a := 17)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `2041 = 13 * 157 ∈ A (28)`
(self-log pair `p = 157`, `a = 13`). -/
theorem mem_A_28_2041 : 2041 ∈ A 28 := by
  have h := selfLog_mem_A (k := 28) (p := 157) (a := 13)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `2714 = 2 * 23 * 59 ∈ A (26)`
(self-log pair `p = 59`, `a = 23`). -/
theorem mem_A_26_2714 : 2714 ∈ A 26 := by
  have h := selfLog_two_mul_mem_A (k := 26) (p := 59) (a := 23)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `143702 = 2 * 13 * 5527 ∈ A (30)`
(self-log pair `p = 5527`, `a = 13`). -/
theorem mem_A_30_143702 : 143702 ∈ A 30 := by
  have h := selfLog_two_mul_mem_A (k := 30) (p := 5527) (a := 13)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `140039 = 131 * 1069 ∈ A (31)`
(self-log pair `p = 1069`, `a = 131`). -/
theorem mem_A_31_140039 : 140039 ∈ A 31 := by
  have h := selfLog_mem_A (k := 31) (p := 1069) (a := 131)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `150281 = 67 * 2243 ∈ A (34)`
(self-log pair `p = 2243`, `a = 67`). -/
theorem mem_A_34_150281 : 150281 ∈ A 34 := by
  have h := selfLog_mem_A (k := 34) (p := 2243) (a := 67)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `5882 = 2 * 17 * 173 ∈ A (38)`
(self-log pair `p = 173`, `a = 17`). -/
theorem mem_A_38_5882 : 5882 ∈ A 38 := by
  have h := selfLog_two_mul_mem_A (k := 38) (p := 173) (a := 17)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `62771 = 41 * 1531 ∈ A (39)`
(self-log pair `p = 1531`, `a = 41`). -/
theorem mem_A_39_62771 : 62771 ∈ A 39 := by
  have h := selfLog_mem_A (k := 39) (p := 1531) (a := 41)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `2453 = 11 * 223 ∈ A (41)`
(self-log pair `p = 223`, `a = 11`). -/
theorem mem_A_41_2453 : 2453 ∈ A 41 := by
  have h := selfLog_mem_A (k := 41) (p := 223) (a := 11)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `7871 = 17 * 463 ∈ A (43)`
(self-log pair `p = 463`, `a = 17`). -/
theorem mem_A_43_7871 : 7871 ∈ A 43 := by
  have h := selfLog_mem_A (k := 43) (p := 463) (a := 17)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `345119 = 563 * 613 ∈ A (45)`
(self-log pair `p = 613`, `a = 563`). -/
theorem mem_A_45_345119 : 345119 ∈ A 45 := by
  have h := selfLog_mem_A (k := 45) (p := 613) (a := 563)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `143321 = 251 * 571 ∈ A (47)`
(self-log pair `p = 571`, `a = 251`). -/
theorem mem_A_47_143321 : 143321 ∈ A 47 := by
  have h := selfLog_mem_A (k := 47) (p := 571) (a := 251)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `1075439 = 97 * 11087 ∈ A (49)`
(self-log pair `p = 11087`, `a = 97`). -/
theorem mem_A_49_1075439 : 1075439 ∈ A 49 := by
  have h := selfLog_mem_A (k := 49) (p := 11087) (a := 97)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `1643561 = 509 * 3229 ∈ A (50)`
(self-log pair `p = 3229`, `a = 509`). -/
theorem mem_A_50_1643561 : 1643561 ∈ A 50 := by
  have h := selfLog_mem_A (k := 50) (p := 3229) (a := 509)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `8119513 = 2293 * 3541 ∈ A (52)`
(self-log pair `p = 3541`, `a = 2293`). -/
theorem mem_A_52_8119513 : 8119513 ∈ A 52 := by
  have h := selfLog_mem_A (k := 52) (p := 3541) (a := 2293)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `4069 = 13 * 313 ∈ A (54)`
(self-log pair `p = 313`, `a = 13`). -/
theorem mem_A_54_4069 : 4069 ∈ A 54 := by
  have h := selfLog_mem_A (k := 54) (p := 313) (a := 13)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `1742 = 2 * 13 * 67 ∈ A (56)`
(self-log pair `p = 67`, `a = 13`). -/
theorem mem_A_56_1742 : 1742 ∈ A 56 := by
  have h := selfLog_two_mul_mem_A (k := 56) (p := 67) (a := 13)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `59378 = 2 * 11 * 2699 ∈ A (58)`
(self-log pair `p = 2699`, `a = 11`). -/
theorem mem_A_58_59378 : 59378 ∈ A 58 := by
  have h := selfLog_two_mul_mem_A (k := 58) (p := 2699) (a := 11)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `25546 = 2 * 53 * 241 ∈ A (60)`
(self-log pair `p = 241`, `a = 53`). -/
theorem mem_A_60_25546 : 25546 ∈ A 60 := by
  have h := selfLog_two_mul_mem_A (k := 60) (p := 241) (a := 53)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `196534 = 2 * 13 * 7559 ∈ A (62)`
(self-log pair `p = 7559`, `a = 13`). -/
theorem mem_A_62_196534 : 196534 ∈ A 62 := by
  have h := selfLog_two_mul_mem_A (k := 62) (p := 7559) (a := 13)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `3007 = 31 * 97 ∈ A (66)`
(self-log pair `p = 97`, `a = 31`). -/
theorem mem_A_66_3007 : 3007 ∈ A 66 := by
  have h := selfLog_mem_A (k := 66) (p := 97) (a := 31)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `70682 = 2 * 59 * 599 ∈ A (78)`
(self-log pair `p = 599`, `a = 59`). -/
theorem mem_A_78_70682 : 70682 ∈ A 78 := by
  have h := selfLog_two_mul_mem_A (k := 78) (p := 599) (a := 59)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `2438 = 2 * 23 * 53 ∈ A (82)`
(self-log pair `p = 53`, `a = 23`). -/
theorem mem_A_82_2438 : 2438 ∈ A 82 := by
  have h := selfLog_two_mul_mem_A (k := 82) (p := 53) (a := 23)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `3934 = 2 * 7 * 281 ∈ A (86)`
(self-log pair `p = 281`, `a = 7`). -/
theorem mem_A_86_3934 : 3934 ∈ A 86 := by
  have h := selfLog_two_mul_mem_A (k := 86) (p := 281) (a := 7)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `6631 = 19 * 349 ∈ A (90)`
(self-log pair `p = 349`, `a = 19`). -/
theorem mem_A_90_6631 : 6631 ∈ A 90 := by
  have h := selfLog_mem_A (k := 90) (p := 349) (a := 19)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `8973478 = 2 * 757 * 5927 ∈ A (94)`
(self-log pair `p = 5927`, `a = 757`). -/
theorem mem_A_94_8973478 : 8973478 ∈ A 94 := by
  have h := selfLog_two_mul_mem_A (k := 94) (p := 5927) (a := 757)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `1537 = 29 * 53 ∈ A (98)`
(self-log pair `p = 53`, `a = 29`). -/
theorem mem_A_98_1537 : 1537 ∈ A 98 := by
  have h := selfLog_mem_A (k := 98) (p := 53) (a := 29)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `2817889 = 41 * 68729 ∈ A (-62)`
(self-log pair `p = 68729`, `a = 41`). -/
theorem mem_A_neg_62_2817889 : 2817889 ∈ A (-62) := by
  have hdvd : ((41 : ℕ) : ℤ) ∣ (2 : ℤ) ^ 68729 - (-62) := by
    have h1 : (2 : ZMod 41) ^ 20 = 1 := by decide
    have hpow : (2 : ZMod 41) ^ 68729 = (-62 : ZMod 41) := by
      rw [show (68729 : ℕ) = 20 * 3436 + 9 by norm_num, pow_add, pow_mul, h1]
      decide
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, sub_eq_zero]
    exact_mod_cast hpow
  have h := selfLog_mem_A (k := (-62)) (p := 68729) (a := 41)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) hdvd
  norm_num at h ⊢
  exact h

set_option maxRecDepth 100000 in
/-- **New witness (Phase 47 direct scan):** `683147 = 31 * 22037 ∈ A (35)`
(self-log pair `p = 22037`, `a = 31`). -/
theorem mem_A_35_683147 : 683147 ∈ A 35 := by
  have h := selfLog_mem_A (k := 35) (p := 22037) (a := 31)
    (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide)
  norm_num at h ⊢
  exact h

end ProofGen.Erdos479
