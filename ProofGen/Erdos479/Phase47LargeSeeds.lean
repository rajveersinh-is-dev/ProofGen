module

public import ProofGen.Erdos479.Phase47Seeds

/-!
# Erdős Problem 479: Phase 47 (follow-up) — Large Direct-Census Witnesses

38 further kernel-verified elements of `A k` from the Phase 47 direct
census (S1), with `3,000,000 < n ≤ 6,611,474`, formalized by the direct
kernel-`decide` route scoped in the S2 verification-route audit
(`PHASE47_VERIFY_ROUTES.md` §2.0/§3: proven to `n = 6,611,474` under
default kernel settings; `exponentiation.threshold` must exceed the
exponent). Shapes include multiprime and semiprime `n` inaccessible to
the self-log pair theorems of `Phase47Seeds.lean`.

These are new elements of the respective `A k` (not previously in this
repository, word-boundary checked); they do not by themselves prove
infinitude or multiplicity growth for any `k`.
-/

@[expose] public section

namespace ProofGen.Erdos479

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3752623 = 7*229*2341 ∈ A (-54)` (multiprime shape). -/
theorem mem_A_neg_54_3752623 : 3752623 ∈ A (-54) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4986601 = 37*307*439 ∈ A (-54)` (multiprime shape). -/
theorem mem_A_neg_54_4986601 : 4986601 ∈ A (-54) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`5414743 = 647*8369 ∈ A (-38)` (semiprime shape). -/
theorem mem_A_neg_38_5414743 : 5414743 ∈ A (-38) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`5942189 = 11^2*49109 ∈ A (-27)` (multiprime shape). -/
theorem mem_A_neg_27_5942189 : 5942189 ∈ A (-27) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3040794 = 2*3^3*56311 ∈ A (-26)` (multiprime shape). -/
theorem mem_A_neg_26_3040794 : 3040794 ∈ A (-26) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`5595510 = 2*3*5*37*71^2 ∈ A (-26)` (multiprime shape). -/
theorem mem_A_neg_26_5595510 : 5595510 ∈ A (-26) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3330723 = 3*11*100931 ∈ A (-25)` (multiprime shape). -/
theorem mem_A_neg_25_3330723 : 3330723 ∈ A (-25) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`6308237 = 13*139*3491 ∈ A (-7)` (multiprime shape). -/
theorem mem_A_neg_7_6308237 : 6308237 ∈ A (-7) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3627557 = 41*103*859 ∈ A (-5)` (multiprime shape). -/
theorem mem_A_neg_5_3627557 : 3627557 ∈ A (-5) := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3830879 = 13*103*2861 ∈ A (7)` (multiprime shape). -/
theorem mem_A_7_3830879 : 3830879 ∈ A 7 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4031785 = 5*23*35059 ∈ A (12)` (multiprime shape). -/
theorem mem_A_12_4031785 : 4031785 ∈ A 12 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4834519 = 59*67*1223 ∈ A (13)` (multiprime shape). -/
theorem mem_A_13_4834519 : 4834519 ∈ A 13 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3820821 = 3*193*6599 ∈ A (14)` (multiprime shape). -/
theorem mem_A_14_3820821 : 3820821 ∈ A 14 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4260059 = 149*28591 ∈ A (18)` (semiprime shape). -/
theorem mem_A_18_4260059 : 4260059 ∈ A 18 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`6469715 = 5*7^2*26407 ∈ A (18)` (multiprime shape). -/
theorem mem_A_18_6469715 : 6469715 ∈ A 18 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3345113 = 593*5641 ∈ A (19)` (semiprime shape). -/
theorem mem_A_19_3345113 : 3345113 ∈ A 19 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3494412 = 2^2*3^2*113*859 ∈ A (28)` (multiprime shape). -/
theorem mem_A_28_3494412 : 3494412 ∈ A 28 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4473836 = 2^2*47*53*449 ∈ A (28)` (multiprime shape). -/
theorem mem_A_28_4473836 : 4473836 ∈ A 28 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4689061 = 13*107*3371 ∈ A (28)` (multiprime shape). -/
theorem mem_A_28_4689061 : 4689061 ∈ A 28 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4657821 = 3*7*293*757 ∈ A (29)` (multiprime shape). -/
theorem mem_A_29_4657821 : 4657821 ∈ A 29 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`6588043 = 7*11*67*1277 ∈ A (30)` (multiprime shape). -/
theorem mem_A_30_6588043 : 6588043 ∈ A 30 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4743530 = 2*5*11*29*1487 ∈ A (34)` (multiprime shape). -/
theorem mem_A_34_4743530 : 4743530 ∈ A 34 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4980413 = 19*262127 ∈ A (34)` (semiprime shape). -/
theorem mem_A_34_4980413 : 4980413 ∈ A 34 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3261731 = 11*61*4861 ∈ A (35)` (multiprime shape). -/
theorem mem_A_35_3261731 : 3261731 ∈ A 35 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3319212 = 2^2*3*13*21277 ∈ A (40)` (multiprime shape). -/
theorem mem_A_40_3319212 : 3319212 ∈ A 40 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4754856 = 2^3*3*67*2957 ∈ A (40)` (multiprime shape). -/
theorem mem_A_40_4754856 : 4754856 ∈ A 40 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4667908 = 2^2*7*43*3877 ∈ A (44)` (multiprime shape). -/
theorem mem_A_44_4667908 : 4667908 ∈ A 44 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4731757 = 97*48781 ∈ A (44)` (semiprime shape). -/
theorem mem_A_44_4731757 : 4731757 ∈ A 44 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3233171 = 37*87383 ∈ A (50)` (semiprime shape). -/
theorem mem_A_50_3233171 : 3233171 ∈ A 50 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3630849 = 3*23*101*521 ∈ A (50)` (multiprime shape). -/
theorem mem_A_50_3630849 : 3630849 ∈ A 50 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`5858261 = 23*29*8783 ∈ A (50)` (multiprime shape). -/
theorem mem_A_50_5858261 : 5858261 ∈ A 50 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3531133 = 179*19727 ∈ A (54)` (semiprime shape). -/
theorem mem_A_54_3531133 : 3531133 ∈ A 54 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3871642 = 2*601*3221 ∈ A (54)` (multiprime shape). -/
theorem mem_A_54_3871642 : 3871642 ∈ A 54 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`3858733 = 23*167771 ∈ A (58)` (semiprime shape). -/
theorem mem_A_58_3858733 : 3858733 ∈ A 58 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4643722 = 2*37*62753 ∈ A (62)` (multiprime shape). -/
theorem mem_A_62_4643722 : 4643722 ∈ A 62 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`6403765 = 5*571*2243 ∈ A (62)` (multiprime shape). -/
theorem mem_A_62_6403765 : 6403765 ∈ A 62 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`4902711 = 3*11*29*47*109 ∈ A (68)` (multiprime shape). -/
theorem mem_A_68_4902711 : 4902711 ∈ A 68 := ⟨by norm_num, by decide⟩

set_option exponentiation.threshold 10000000 in
set_option maxRecDepth 100000 in
/-- **New large witness (Phase 47 census, direct kernel `decide`):**
`5890089 = 3*71*27653 ∈ A (86)` (multiprime shape). -/
theorem mem_A_86_5890089 : 5890089 ∈ A 86 := ⟨by norm_num, by decide⟩

end ProofGen.Erdos479
