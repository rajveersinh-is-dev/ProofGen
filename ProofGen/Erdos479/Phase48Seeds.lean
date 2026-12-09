module

public import ProofGen.Erdos479.Phase47LargeSeeds

/-!
# Erdős Problem 479: Phase 48 — Extended Direct Band + Adjoin-Chain Endpoints

Two formalization sources, both kernel-verified by direct `decide`
(`exponentiation.threshold 100000000`, above every exponent used):

1. **Extended direct band:** census hits with
   `6,611,474 < n ≤ 16,297,953`. S2's audit (`PHASE47_VERIFY_ROUTES.md`
   §2.0) had proven the direct route to `6,611,474` with the bracket
   `(10^7, 1.75×10^8)` untested; a binary-search scratch audit in
   Phase 48 found the kernel numeral-size ceiling between
   `16,297,953` (pass) and `17,009,517` (fail) — consistent with a
   `2^21`-byte numeral cap — extending the feasible direct band.
2. **Adjoin-chain endpoints:** members obtained by the adjoin step
   `n ↦ n·p` (`p ∤ n` prime, `p | 2^n − k`, `L | p − 1` for
   `L = ord_{n_odd}(2)/gcd(ord, n)`) iterated from census seeds;
   chains were found of length ≤ 3 within prime bound `1.1×10^6`
   and stop there (existence beyond the bound not excluded).
   Endpoints `≤ 16,297,953` not already in the repository are
   formalized here by direct `decide`.

No infinitude is proved: T_k-iteration and adjoin iteration were both
tested across the census and do not iterate unconditionally
(see `research/phase48/PHASE48_RECURSION_LEDGER.md`).
-/

@[expose] public section

namespace ProofGen.Erdos479

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `462 ∈ A (-62)` (adjoin from seed 42 by prime 11; direct kernel `decide`). -/
theorem mem_A_neg_62_462 : 462 ∈ A (-62) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `17514 ∈ A (-62)` (adjoin from seed 126 by prime 139; direct kernel `decide`). -/
theorem mem_A_neg_62_17514 : 17514 ∈ A (-62) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `9466182 ∈ A (-62)` (census band, 2*3^2*11*47809; direct kernel `decide`). -/
theorem mem_A_neg_62_9466182 : 9466182 ∈ A (-62) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `28483 ∈ A (-54)` (adjoin from seed 91 by prime 313; direct kernel `decide`). -/
theorem mem_A_neg_54_28483 : 28483 ∈ A (-54) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `9490138 ∈ A (-54)` (census band, 2*7*701*967; direct kernel `decide`). -/
theorem mem_A_neg_54_9490138 : 9490138 ∈ A (-54) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `10012639 ∈ A (-54)` (census band, 7*13*19*5791; direct kernel `decide`). -/
theorem mem_A_neg_54_10012639 : 10012639 ∈ A (-54) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `114 ∈ A (-50)` (adjoin from seed 6 by prime 19; direct kernel `decide`). -/
theorem mem_A_neg_50_114 : 114 ∈ A (-50) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `9872034 ∈ A (-50)` (census band, 2*3*107*15377; direct kernel `decide`). -/
theorem mem_A_neg_50_9872034 : 9872034 ∈ A (-50) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `15112038 ∈ A (-50)` (census band, 2*3*107*23539; direct kernel `decide`). -/
theorem mem_A_neg_50_15112038 : 15112038 ∈ A (-50) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `279 ∈ A (-46)` (adjoin from seed 9 by prime 31; direct kernel `decide`). -/
theorem mem_A_neg_46_279 : 279 ∈ A (-46) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `1070 ∈ A (-46)` (adjoin from seed 10 by prime 107; direct kernel `decide`). -/
theorem mem_A_neg_46_1070 : 1070 ∈ A (-46) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `12661126 ∈ A (-46)` (census band, 2*149*42487; direct kernel `decide`). -/
theorem mem_A_neg_46_12661126 : 12661126 ∈ A (-46) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `14301898 ∈ A (-42)` (census band, 2*13*550073; direct kernel `decide`). -/
theorem mem_A_neg_42_14301898 : 14301898 ∈ A (-42) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `102 ∈ A (-38)` (adjoin from seed 6 by prime 17; direct kernel `decide`). -/
theorem mem_A_neg_38_102 : 102 ∈ A (-38) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `8308614 ∈ A (-38)` (census band, 2*3*17*81457; direct kernel `decide`). -/
theorem mem_A_neg_38_8308614 : 8308614 ∈ A (-38) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `13732019 ∈ A (-38)` (census band, 7*263*7459; direct kernel `decide`). -/
theorem mem_A_neg_38_13732019 : 13732019 ∈ A (-38) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `273 ∈ A (-34)` (adjoin from seed 21 by prime 13; direct kernel `decide`). -/
theorem mem_A_neg_34_273 : 273 ∈ A (-34) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `270 ∈ A (-26)` (adjoin from seed 54 by prime 5; direct kernel `decide`). -/
theorem mem_A_neg_26_270 : 270 ∈ A (-26) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `1110 ∈ A (-26)` (adjoin from seed 30 by prime 37; direct kernel `decide`). -/
theorem mem_A_neg_26_1110 : 1110 ∈ A (-26) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `19170 ∈ A (-26)` (adjoin from seed 270 by prime 71; direct kernel `decide`). -/
theorem mem_A_neg_26_19170 : 19170 ∈ A (-26) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `20070 ∈ A (-26)` (adjoin from seed 90 by prime 223; direct kernel `decide`). -/
theorem mem_A_neg_26_20070 : 20070 ∈ A (-26) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `540570 ∈ A (-26)` (adjoin from seed 1110 by prime 487; direct kernel `decide`). -/
theorem mem_A_neg_26_540570 : 540570 ∈ A (-26) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `565650 ∈ A (-26)` (adjoin from seed 1350 by prime 419; direct kernel `decide`). -/
theorem mem_A_neg_26_565650 : 565650 ∈ A (-26) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `11241430 ∈ A (-26)` (census band, 2*5*71^2*223; direct kernel `decide`). -/
theorem mem_A_neg_26_11241430 : 11241430 ∈ A (-26) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `16395 ∈ A (-22)` (adjoin from seed 15 by prime 1093; direct kernel `decide`). -/
theorem mem_A_neg_22_16395 : 16395 ∈ A (-22) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `531 ∈ A (-19)` (adjoin from seed 9 by prime 59; direct kernel `decide`). -/
theorem mem_A_neg_19_531 : 531 ∈ A (-19) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `10339 ∈ A (-19)` (adjoin from seed 49 by prime 211; direct kernel `decide`). -/
theorem mem_A_neg_19_10339 : 10339 ∈ A (-19) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `12151489 ∈ A (-19)` (census band, 7*137*12671; direct kernel `decide`). -/
theorem mem_A_neg_19_12151489 : 12151489 ∈ A (-19) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `13929181 ∈ A (-19)` (census band, 7^2*284269; direct kernel `decide`). -/
theorem mem_A_neg_19_13929181 : 13929181 ∈ A (-19) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `725 ∈ A (-18)` (adjoin from seed 25 by prime 29; direct kernel `decide`). -/
theorem mem_A_neg_18_725 : 725 ∈ A (-18) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `105 ∈ A (-13)` (adjoin from seed 21 by prime 5; direct kernel `decide`). -/
theorem mem_A_neg_13_105 : 105 ∈ A (-13) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `261 ∈ A (-10)` (adjoin from seed 9 by prime 29; direct kernel `decide`). -/
theorem mem_A_neg_10_261 : 261 ∈ A (-10) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `16394 ∈ A (-10)` (adjoin from seed 14 by prime 1171; direct kernel `decide`). -/
theorem mem_A_neg_10_16394 : 16394 ∈ A (-10) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `432091 ∈ A (-9)` (adjoin from seed 121 by prime 3571; direct kernel `decide`). -/
theorem mem_A_neg_9_432091 : 432091 ∈ A (-9) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `1484413 ∈ A (-5)` (adjoin from seed 133 by prime 11161; direct kernel `decide`). -/
theorem mem_A_neg_5_1484413 : 1484413 ∈ A (-5) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `10289371 ∈ A (-5)` (census band, 167*61613; direct kernel `decide`). -/
theorem mem_A_neg_5_10289371 : 10289371 ∈ A (-5) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `262134 ∈ A (10)` (adjoin from seed 18 by prime 14563; direct kernel `decide`). -/
theorem mem_A_10_262134 : 262134 ∈ A 10 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `61610 ∈ A (14)` (adjoin from seed 1010 by prime 61; direct kernel `decide`). -/
theorem mem_A_14_61610 : 61610 ∈ A 14 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `481 ∈ A (15)` (adjoin from seed 13 by prime 37; direct kernel `decide`). -/
theorem mem_A_15_481 : 481 ∈ A 15 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `53559 ∈ A (17)` (adjoin from seed 99 by prime 541; direct kernel `decide`). -/
theorem mem_A_17_53559 : 53559 ∈ A 17 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `86555 ∈ A (18)` (adjoin from seed 35 by prime 2473; direct kernel `decide`). -/
theorem mem_A_18_86555 : 86555 ∈ A 18 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `10538675 ∈ A (18)` (census band, 5^2*7^3*1229; direct kernel `decide`). -/
theorem mem_A_18_10538675 : 10538675 ∈ A 18 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `15374219 ∈ A (18)` (census band, 7*439*5003; direct kernel `decide`). -/
theorem mem_A_18_15374219 : 15374219 ∈ A 18 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `555 ∈ A (23)` (adjoin from seed 15 by prime 37; direct kernel `decide`). -/
theorem mem_A_23_555 : 555 ∈ A 23 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `1356 ∈ A (28)` (adjoin from seed 12 by prime 113; direct kernel `decide`). -/
theorem mem_A_28_1356 : 1356 ∈ A 28 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `14562 ∈ A (28)` (adjoin from seed 18 by prime 809; direct kernel `decide`). -/
theorem mem_A_28_14562 : 14562 ∈ A 28 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `24084 ∈ A (28)` (adjoin from seed 108 by prime 223; direct kernel `decide`). -/
theorem mem_A_28_24084 : 24084 ∈ A 28 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `38286 ∈ A (28)` (adjoin from seed 54 by prime 709; direct kernel `decide`). -/
theorem mem_A_28_38286 : 38286 ∈ A 28 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `777 ∈ A (29)` (adjoin from seed 21 by prime 37; direct kernel `decide`). -/
theorem mem_A_29_777 : 777 ∈ A 29 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `2359749 ∈ A (29)` (adjoin from seed 777 by prime 3037; direct kernel `decide`). -/
theorem mem_A_29_2359749 : 2359749 ∈ A 29 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `876169 ∈ A (30)` (adjoin from seed 49 by prime 17881; direct kernel `decide`). -/
theorem mem_A_30_876169 : 876169 ∈ A 30 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `7930534 ∈ A (30)` (census band, 2*17*233251; direct kernel `decide`). -/
theorem mem_A_30_7930534 : 7930534 ∈ A 30 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `12971534 ∈ A (30)` (census band, 2*37*175291; direct kernel `decide`). -/
theorem mem_A_30_12971534 : 12971534 ∈ A 30 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `14561758 ∈ A (30)` (census band, 2*17*359*1193; direct kernel `decide`). -/
theorem mem_A_30_14561758 : 14561758 ∈ A 30 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `330 ∈ A (34)` (adjoin from seed 110 by prime 3; direct kernel `decide`). -/
theorem mem_A_34_330 : 330 ∈ A 34 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `9570 ∈ A (34)` (adjoin from seed 330 by prime 29; direct kernel `decide`). -/
theorem mem_A_34_9570 : 9570 ∈ A 34 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `9155410 ∈ A (34)` (census band, 2*5*11*83231; direct kernel `decide`). -/
theorem mem_A_34_9155410 : 9155410 ∈ A 34 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `9767670 ∈ A (34)` (census band, 2*3*5*11*29599; direct kernel `decide`). -/
theorem mem_A_34_9767670 : 9767670 ∈ A 34 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `477 ∈ A (35)` (adjoin from seed 9 by prime 53; direct kernel `decide`). -/
theorem mem_A_35_477 : 477 ∈ A 35 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `671 ∈ A (35)` (adjoin from seed 11 by prime 61; direct kernel `decide`). -/
theorem mem_A_35_671 : 671 ∈ A 35 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `697 ∈ A (36)` (adjoin from seed 17 by prime 41; direct kernel `decide`). -/
theorem mem_A_36_697 : 697 ∈ A 36 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `2060 ∈ A (36)` (adjoin from seed 20 by prime 103; direct kernel `decide`). -/
theorem mem_A_36_2060 : 2060 ∈ A 36 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `9142057 ∈ A (36)` (census band, 41*222977; direct kernel `decide`). -/
theorem mem_A_36_9142057 : 9142057 ∈ A 36 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `13222948 ∈ A (36)` (census band, 2^2*211*15667; direct kernel `decide`). -/
theorem mem_A_36_13222948 : 13222948 ∈ A 36 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `14364571 ∈ A (37)` (census band, 13*179*6173; direct kernel `decide`). -/
theorem mem_A_37_14364571 : 14364571 ∈ A 37 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `7098418 ∈ A (38)` (census band, 2*17^2*12281; direct kernel `decide`). -/
theorem mem_A_38_7098418 : 7098418 ∈ A 38 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `8176423 ∈ A (39)` (census band, 797*10259; direct kernel `decide`). -/
theorem mem_A_39_8176423 : 8176423 ∈ A 39 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `156 ∈ A (40)` (adjoin from seed 12 by prime 13; direct kernel `decide`). -/
theorem mem_A_40_156 : 156 ∈ A 40 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `312 ∈ A (40)` (adjoin from seed 24 by prime 13; direct kernel `decide`). -/
theorem mem_A_40_312 : 312 ∈ A 40 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `16692 ∈ A (40)` (adjoin from seed 156 by prime 107; direct kernel `decide`). -/
theorem mem_A_40_16692 : 16692 ∈ A 40 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `8719464 ∈ A (40)` (census band, 2^3*3*13*27947; direct kernel `decide`). -/
theorem mem_A_40_8719464 : 8719464 ∈ A 40 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `117 ∈ A (44)` (adjoin from seed 9 by prime 13; direct kernel `decide`). -/
theorem mem_A_44_117 : 117 ∈ A 44 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `1204 ∈ A (44)` (adjoin from seed 28 by prime 43; direct kernel `decide`). -/
theorem mem_A_44_1204 : 1204 ∈ A 44 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `3010 ∈ A (44)` (adjoin from seed 70 by prime 43; direct kernel `decide`). -/
theorem mem_A_44_3010 : 3010 ∈ A 44 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `34281 ∈ A (44)` (adjoin from seed 117 by prime 293; direct kernel `decide`). -/
theorem mem_A_44_34281 : 34281 ∈ A 44 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `275716 ∈ A (44)` (adjoin from seed 1204 by prime 229; direct kernel `decide`). -/
theorem mem_A_44_275716 : 275716 ∈ A 44 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `262098 ∈ A (46)` (adjoin from seed 18 by prime 14561; direct kernel `decide`). -/
theorem mem_A_46_262098 : 262098 ∈ A 46 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `15775487 ∈ A (46)` (census band, 7*13*173357; direct kernel `decide`). -/
theorem mem_A_46_15775487 : 15775487 ∈ A 46 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `1131 ∈ A (47)` (adjoin from seed 39 by prime 29; direct kernel `decide`). -/
theorem mem_A_47_1131 : 1131 ∈ A 47 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `7791 ∈ A (50)` (adjoin from seed 147 by prime 53; direct kernel `decide`). -/
theorem mem_A_50_7791 : 7791 ∈ A 50 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `21399 ∈ A (50)` (adjoin from seed 21 by prime 1019; direct kernel `decide`). -/
theorem mem_A_50_21399 : 21399 ∈ A 50 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `16297953 ∈ A (50)` (census band, 3*7*19*40847; direct kernel `decide`). -/
theorem mem_A_50_16297953 : 16297953 ∈ A 50 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `4044 ∈ A (52)` (adjoin from seed 12 by prime 337; direct kernel `decide`). -/
theorem mem_A_52_4044 : 4044 ∈ A 52 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `7863277 ∈ A (52)` (census band, 37*461^2; direct kernel `decide`). -/
theorem mem_A_52_7863277 : 7863277 ∈ A 52 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `970 ∈ A (54)` (adjoin from seed 10 by prime 97; direct kernel `decide`). -/
theorem mem_A_54_970 : 970 ∈ A 54 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `11486074 ∈ A (54)` (census band, 2*43*133559; direct kernel `decide`). -/
theorem mem_A_54_11486074 : 11486074 ∈ A 54 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `220 ∈ A (56)` (adjoin from seed 20 by prime 11; direct kernel `decide`). -/
theorem mem_A_56_220 : 220 ∈ A 56 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `440 ∈ A (56)` (adjoin from seed 40 by prime 11; direct kernel `decide`). -/
theorem mem_A_56_440 : 440 ∈ A 56 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `49060 ∈ A (56)` (adjoin from seed 220 by prime 223; direct kernel `decide`). -/
theorem mem_A_56_49060 : 49060 ∈ A 56 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `570680 ∈ A (56)` (adjoin from seed 440 by prime 1297; direct kernel `decide`). -/
theorem mem_A_56_570680 : 570680 ∈ A 56 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `11748297 ∈ A (62)` (census band, 3*11*577*617; direct kernel `decide`). -/
theorem mem_A_62_11748297 : 11748297 ∈ A 62 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `11832917 ∈ A (66)` (census band, 31*381707; direct kernel `decide`). -/
theorem mem_A_66_11832917 : 11832917 ∈ A 66 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `1635 ∈ A (68)` (adjoin from seed 15 by prime 109; direct kernel `decide`). -/
theorem mem_A_68_1635 : 1635 ∈ A 68 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `12975 ∈ A (68)` (adjoin from seed 75 by prime 173; direct kernel `decide`). -/
theorem mem_A_68_12975 : 12975 ∈ A 68 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `23764 ∈ A (68)` (adjoin from seed 52 by prime 457; direct kernel `decide`). -/
theorem mem_A_68_23764 : 23764 ∈ A 68 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `40875 ∈ A (68)` (adjoin from seed 375 by prime 109; direct kernel `decide`). -/
theorem mem_A_68_40875 : 40875 ∈ A 68 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `190 ∈ A (74)` (adjoin from seed 10 by prime 19; direct kernel `decide`). -/
theorem mem_A_74_190 : 190 ∈ A 74 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `350 ∈ A (74)` (adjoin from seed 50 by prime 7; direct kernel `decide`). -/
theorem mem_A_74_350 : 350 ∈ A 74 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `1353 ∈ A (74)` (adjoin from seed 33 by prime 41; direct kernel `decide`). -/
theorem mem_A_74_1353 : 1353 ∈ A 74 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `151550 ∈ A (74)` (adjoin from seed 350 by prime 433; direct kernel `decide`). -/
theorem mem_A_74_151550 : 151550 ∈ A 74 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `379810 ∈ A (74)` (adjoin from seed 190 by prime 1999; direct kernel `decide`). -/
theorem mem_A_74_379810 : 379810 ∈ A 74 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `414 ∈ A (82)` (adjoin from seed 18 by prime 23; direct kernel `decide`). -/
theorem mem_A_82_414 : 414 ∈ A 82 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `594 ∈ A (82)` (adjoin from seed 54 by prime 11; direct kernel `decide`). -/
theorem mem_A_82_594 : 594 ∈ A 82 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `11124378 ∈ A (82)` (census band, 2*3^4*68669; direct kernel `decide`). -/
theorem mem_A_82_11124378 : 11124378 ∈ A 82 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `15378814 ∈ A (82)` (census band, 2*11*699037; direct kernel `decide`). -/
theorem mem_A_82_15378814 : 15378814 ∈ A 82 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `27202 ∈ A (86)` (adjoin from seed 406 by prime 67; direct kernel `decide`). -/
theorem mem_A_86_27202 : 27202 ∈ A 86 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `14821582 ∈ A (86)` (census band, 2*41*180751; direct kernel `decide`). -/
theorem mem_A_86_14821582 : 14821582 ∈ A 86 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `930 ∈ A (94)` (adjoin from seed 310 by prime 3; direct kernel `decide`). -/
theorem mem_A_94_930 : 930 ∈ A 94 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `207 ∈ A (98)` (adjoin from seed 9 by prime 23; direct kernel `decide`). -/
theorem mem_A_98_207 : 207 ∈ A 98 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 100000000 in
set_option maxRecDepth 100000 in
/-- **New witness (Phase 48):** `7268495 ∈ A (98)` (census band, 5*13*67*1669; direct kernel `decide`). -/
theorem mem_A_98_7268495 : 7268495 ∈ A 98 := ⟨by norm_num, by decide⟩

end ProofGen.Erdos479
