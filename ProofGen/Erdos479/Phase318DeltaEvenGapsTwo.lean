module

public import ProofGen.Erdos479.Phase313DeltaOddBatchFour

/-!
# Erdős Problem 479: Phase 318 — even gaps `k = 142`, `218`, `266`

The even coverage map skips `142`, `218`, `266`.  This file fills them with
the finite base computation used for `86` in Phase 317: the base sum over the
primes dividing `k` is evaluated exactly from the arithmetic density
`arithC` (Phase 73/75), the remaining primes `≤ k` are adjoined with positive
local factors (`deltaSumOver_union_prod`), and the resulting value is
positive, giving `DeltaBasePosFour k`; `HrAll k` is witnessed by an odd prime
of valuation one, and `SectorSplitHypFour k` follows unconditionally
(Phase 298).

**Scope.**  These are concrete instances only.  This file proves no general
`DeltaBasePosFour`, no infinitude of any `A k`, and resolves no open
hypothesis.  Erdős 479 remains **OPEN**.
-/

@[expose] public section

namespace ProofGen.Erdos479

open Classical

/-! ## `k = 142` -/

theorem squarefree318_142_1 : Squarefree (1 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 1 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 2 := by
    by_contra h
    have hb : 2 ≤ x := by omega
    have hbb : 2 * 2 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
theorem sqfIntBase318_142_1 : sqfInt (1 : ℤ) = 1 := by
  exact sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simp)
theorem sqfIntNegBase318_142_1 : sqfInt (-(1 : ℤ)) = -1 := by
  rw [sqfInt_neg (d := (1 : ℤ)) (by norm_num), sqfIntBase318_142_1]

theorem squarefree318_142_2 : Squarefree (2 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 2 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 2 := by
    by_contra h
    have hb : 2 ≤ x := by omega
    have hbb : 2 * 2 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
theorem sqfIntBase318_142_2 : sqfInt (2 : ℤ) = 2 := by
  exact sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree318_142_2)
theorem sqfIntNegBase318_142_2 : sqfInt (-(2 : ℤ)) = -2 := by
  rw [sqfInt_neg (d := (2 : ℤ)) (by norm_num), sqfIntBase318_142_2]

theorem squarefree318_142_71 : Squarefree (71 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 71 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 9 := by
    by_contra h
    have hb : 9 ≤ x := by omega
    have hbb : 9 * 9 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
theorem sqfIntBase318_142_71 : sqfInt (71 : ℤ) = 71 := by
  exact sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree318_142_71)
theorem sqfIntNegBase318_142_71 : sqfInt (-(71 : ℤ)) = -71 := by
  rw [sqfInt_neg (d := (71 : ℤ)) (by norm_num), sqfIntBase318_142_71]

theorem squarefree318_142_142 : Squarefree (142 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 142 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 12 := by
    by_contra h
    have hb : 12 ≤ x := by omega
    have hbb : 12 * 12 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
theorem sqfIntBase318_142_142 : sqfInt (142 : ℤ) = 142 := by
  exact sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree318_142_142)
theorem sqfIntNegBase318_142_142 : sqfInt (-(142 : ℤ)) = -142 := by
  rw [sqfInt_neg (d := (142 : ℤ)) (by norm_num), sqfIntBase318_142_142]

theorem sqfInt318_142_neg_142 : sqfInt (-142 : ℤ) = -142 := by
  exact sqfIntNegBase318_142_142
theorem disc318_142_neg_142 : (quadDisc (sqfInt (-142 : ℤ))).natAbs = 568 := by
  rw [sqfInt318_142_neg_142]; norm_num [quadDisc]
theorem sqfInt318_142_142 : sqfInt (142 : ℤ) = 142 := by
  exact sqfIntBase318_142_142
theorem disc318_142_142 : (quadDisc (sqfInt (142 : ℤ))).natAbs = 568 := by
  rw [sqfInt318_142_142]; norm_num [quadDisc]
theorem sqfInt318_142_neg_284 : sqfInt (-284 : ℤ) = -71 := by
  have h : (-284 : ℤ) = (-71 : ℤ) * (2 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_142_71]
theorem disc318_142_neg_284 : (quadDisc (sqfInt (-284 : ℤ))).natAbs = 71 := by
  rw [sqfInt318_142_neg_284]; norm_num [quadDisc]
theorem sqfInt318_142_284 : sqfInt (284 : ℤ) = 71 := by
  have h : (284 : ℤ) = (71 : ℤ) * (2 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_142_71]
theorem disc318_142_284 : (quadDisc (sqfInt (284 : ℤ))).natAbs = 284 := by
  rw [sqfInt318_142_284]; norm_num [quadDisc]
theorem sqfInt318_142_neg_568 : sqfInt (-568 : ℤ) = -142 := by
  have h : (-568 : ℤ) = (-142 : ℤ) * (2 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_142_142]
theorem disc318_142_neg_568 : (quadDisc (sqfInt (-568 : ℤ))).natAbs = 568 := by
  rw [sqfInt318_142_neg_568]; norm_num [quadDisc]
theorem sqfInt318_142_568 : sqfInt (568 : ℤ) = 142 := by
  have h : (568 : ℤ) = (142 : ℤ) * (2 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_142_142]
theorem disc318_142_568 : (quadDisc (sqfInt (568 : ℤ))).natAbs = 568 := by
  rw [sqfInt318_142_568]; norm_num [quadDisc]
theorem sqfInt318_142_neg_335288020283744810172416 : sqfInt (-335288020283744810172416 : ℤ) = -71 := by
  have h : (-335288020283744810172416 : ℤ) = (-71 : ℤ) * (68719476736 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_142_71]
theorem disc318_142_neg_335288020283744810172416 : (quadDisc (sqfInt (-335288020283744810172416 : ℤ))).natAbs = 71 := by
  rw [sqfInt318_142_neg_335288020283744810172416]; norm_num [quadDisc]
theorem sqfInt318_142_335288020283744810172416 : sqfInt (335288020283744810172416 : ℤ) = 71 := by
  have h : (335288020283744810172416 : ℤ) = (71 : ℤ) * (68719476736 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_142_71]
theorem disc318_142_335288020283744810172416 : (quadDisc (sqfInt (335288020283744810172416 : ℤ))).natAbs = 284 := by
  rw [sqfInt318_142_335288020283744810172416]; norm_num [quadDisc]
theorem sqfInt318_142_neg_649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408 : sqfInt (-649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408 : ℤ) = -142 := by
  have h : (-649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408 : ℤ) = (-142 : ℤ) * (2138415301692701650291828893190357329823022421032574372998179511073104723968 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_142_142]
theorem disc318_142_neg_649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408 : (quadDisc (sqfInt (-649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408 : ℤ))).natAbs = 568 := by
  rw [sqfInt318_142_neg_649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408]; norm_num [quadDisc]
theorem sqfInt318_142_649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408 : sqfInt (649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408 : ℤ) = 142 := by
  have h : (649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408 : ℤ) = (142 : ℤ) * (2138415301692701650291828893190357329823022421032574372998179511073104723968 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_142_142]
theorem disc318_142_649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408 : (quadDisc (sqfInt (649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408 : ℤ))).natAbs = 568 := by
  rw [sqfInt318_142_649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408]; norm_num [quadDisc]
theorem sqfInt318_142_neg_1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816 : sqfInt (-1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816 : ℤ) = -71 := by
  have h : (-1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816 : ℤ) = (-71 : ℤ) * (4276830603385403300583657786380714659646044842065148745996359022146209447936 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_142_71]
theorem disc318_142_neg_1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816 : (quadDisc (sqfInt (-1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816 : ℤ))).natAbs = 71 := by
  rw [sqfInt318_142_neg_1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816]; norm_num [quadDisc]
theorem sqfInt318_142_1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816 : sqfInt (1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816 : ℤ) = 71 := by
  have h : (1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816 : ℤ) = (71 : ℤ) * (4276830603385403300583657786380714659646044842065148745996359022146209447936 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_142_71]
theorem disc318_142_1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816 : (quadDisc (sqfInt (1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816 : ℤ))).natAbs = 284 := by
  rw [sqfInt318_142_1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816]; norm_num [quadDisc]

theorem notQuartic318_142_142 (l : ℕ) : ¬ quarticArith l (142 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt318_142_142] at h <;> norm_num at h
theorem notQuartic318_142_568 (l : ℕ) : ¬ quarticArith l (568 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt318_142_568] at h <;> norm_num at h

theorem fact318_142_1 : (1 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem mult318_142_1 : multiplicity 2 (1 : ℕ) = 0 := by
  rw [← Nat.factorization_def 1 Nat.prime_two]; exact fact318_142_1
theorem fact318_142_2 : (2 : ℕ).factorization 2 = 1 := by
  rw [show (2 : ℕ) = 2 ^ 1 * 1 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two]
theorem mult318_142_2 : multiplicity 2 (2 : ℕ) = 1 := by
  rw [← Nat.factorization_def 2 Nat.prime_two]; exact fact318_142_2
theorem fact318_142_4 : (4 : ℕ).factorization 2 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 * 1 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two]
theorem mult318_142_4 : multiplicity 2 (4 : ℕ) = 2 := by
  rw [← Nat.factorization_def 4 Nat.prime_two]; exact fact318_142_4
theorem fact318_142_71 : (71 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem mult318_142_71 : multiplicity 2 (71 : ℕ) = 0 := by
  rw [← Nat.factorization_def 71 Nat.prime_two]; exact fact318_142_71
theorem fact318_142_142 : (142 : ℕ).factorization 2 = 1 := by
  rw [show (142 : ℕ) = 2 ^ 1 * 71 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 71) by norm_num)]
theorem mult318_142_142 : multiplicity 2 (142 : ℕ) = 1 := by
  rw [← Nat.factorization_def 142 Nat.prime_two]; exact fact318_142_142
theorem fact318_142_284 : (284 : ℕ).factorization 2 = 2 := by
  rw [show (284 : ℕ) = 2 ^ 2 * 71 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 71) by norm_num)]
theorem mult318_142_284 : multiplicity 2 (284 : ℕ) = 2 := by
  rw [← Nat.factorization_def 284 Nat.prime_two]; exact fact318_142_284

theorem oddPart318_142_1 : oddPartN 1 = 1 := by
  unfold oddPartN; rw [fact318_142_1]; norm_num
theorem oddPart318_142_2 : oddPartN 2 = 1 := by
  unfold oddPartN; rw [fact318_142_2]; norm_num
theorem oddPart318_142_71 : oddPartN 71 = 71 := by
  unfold oddPartN; rw [fact318_142_71]; norm_num
theorem oddPart318_142_142 : oddPartN 142 = 71 := by
  unfold oddPartN; rw [fact318_142_142]; norm_num
set_option maxRecDepth 8192 in
theorem totient318_142_2 : (2 : ℕ).totient = 1 := by decide
set_option maxRecDepth 8192 in
theorem totient318_142_4 : (4 : ℕ).totient = 2 := by decide
set_option maxRecDepth 8192 in
theorem totient318_142_142 : (142 : ℕ).totient = 70 := by decide
set_option maxRecDepth 8192 in
theorem totient318_142_284 : (284 : ℕ).totient = 140 := by decide

theorem d2arith318_142_1_1 : d2arith 1 1 (142) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_568, disc318_142_568, mult318_142_1, mult318_142_2, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_1_1 : arithC (142) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_1_1, oddPart318_142_1, oddPart318_142_1, totient318_142_2]
theorem d2arith318_142_1_2 : d2arith 1 2 (142) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_568, disc318_142_568, mult318_142_2, mult318_142_4, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_1_2 : arithC (142) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_1_2, oddPart318_142_2, oddPart318_142_1, totient318_142_4]
theorem d2arith318_142_1_71 : d2arith 1 71 (142) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_568, disc318_142_568, mult318_142_71, mult318_142_142, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_1_71 : arithC (142) 1 71 = 1 / 9940 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_1_71, oddPart318_142_71, oddPart318_142_1, totient318_142_142]
theorem d2arith318_142_1_142 : d2arith 1 142 (142) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_568, disc318_142_568, mult318_142_142, mult318_142_284, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_1_142 : arithC (142) 1 142 = 1 / 39760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_1_142, oddPart318_142_142, oddPart318_142_1, totient318_142_284]
theorem d2arith318_142_2_1 : d2arith 2 1 (142) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_284, disc318_142_284, disc318_142_neg_568, disc318_142_568, mult318_142_2, mult318_142_4, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_2_1 : arithC (142) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_2_1, oddPart318_142_2, oddPart318_142_1, totient318_142_4]
theorem d2arith318_142_2_2 : d2arith 2 2 (142) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_284, disc318_142_284, disc318_142_neg_568, disc318_142_568, mult318_142_2, mult318_142_4, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_2_2 : arithC (142) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_2_2, oddPart318_142_2, oddPart318_142_2, totient318_142_4]
theorem d2arith318_142_2_71 : d2arith 2 71 (142) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_568, disc318_142_568, disc318_142_neg_335288020283744810172416, disc318_142_335288020283744810172416, mult318_142_142, mult318_142_284, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_2_71 : arithC (142) 2 71 = 1 / 19880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_2_71, oddPart318_142_142, oddPart318_142_1, totient318_142_284]
theorem d2arith318_142_2_142 : d2arith 2 142 (142) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_568, disc318_142_568, disc318_142_neg_335288020283744810172416, disc318_142_335288020283744810172416, mult318_142_142, mult318_142_284, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_2_142 : arithC (142) 2 142 = 1 / 39760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_2_142, oddPart318_142_142, oddPart318_142_2, totient318_142_284]
theorem d2arith318_142_71_1 : d2arith 71 1 (142) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_568, disc318_142_568, mult318_142_71, mult318_142_142, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_71_1 : arithC (142) 71 1 = 1 / 9940 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_71_1, oddPart318_142_71, oddPart318_142_1, totient318_142_142]
theorem d2arith318_142_71_2 : d2arith 71 2 (142) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_568, disc318_142_568, mult318_142_142, mult318_142_284, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_71_2 : arithC (142) 71 2 = 1 / 39760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_71_2, oddPart318_142_142, oddPart318_142_1, totient318_142_284]
theorem d2arith318_142_71_71 : d2arith 71 71 (142) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_568, disc318_142_568, mult318_142_71, mult318_142_142, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_71_71 : arithC (142) 71 71 = 1 / 705740 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_71_71, oddPart318_142_71, oddPart318_142_71, totient318_142_142]
theorem d2arith318_142_71_142 : d2arith 71 142 (142) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_568, disc318_142_568, mult318_142_142, mult318_142_284, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_71_142 : arithC (142) 71 142 = 1 / 2822960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_71_142, oddPart318_142_142, oddPart318_142_71, totient318_142_284]
theorem d2arith318_142_142_1 : d2arith 142 1 (142) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_568, disc318_142_568, disc318_142_neg_649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408, disc318_142_649340440356915326885544089651109264877292993851375635852762467584335257216047249665609163897537371592378979056507051154735649526718665074666121260433408, disc318_142_neg_1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816, disc318_142_1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816, mult318_142_142, mult318_142_284, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_142_1 : arithC (142) 142 1 = 1 / 19880 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_142_1, oddPart318_142_142, oddPart318_142_1, totient318_142_284]
theorem d2arith318_142_142_2 : d2arith 142 2 (142) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_568, disc318_142_568, disc318_142_neg_1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816, disc318_142_1298680880713830653771088179302218529754585987702751271705524935168670514432094499331218327795074743184757958113014102309471299053437330149332242520866816, mult318_142_142, mult318_142_284, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_142_2 : arithC (142) 142 2 = 1 / 39760 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_142_2, oddPart318_142_142, oddPart318_142_2, totient318_142_284]
theorem d2arith318_142_142_71 : d2arith 142 71 (142) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_284, disc318_142_284, disc318_142_neg_568, disc318_142_568, mult318_142_142, mult318_142_284, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_142_71 : arithC (142) 142 71 = 1 / 1411480 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_142_71, oddPart318_142_142, oddPart318_142_71, totient318_142_284]
theorem d2arith318_142_142_142 : d2arith 142 142 (142) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_142_neg_142, disc318_142_142, disc318_142_neg_284, disc318_142_284, disc318_142_neg_568, disc318_142_568, mult318_142_142, mult318_142_284, notQuartic318_142_142, notQuartic318_142_568, Nat.odd_iff, Nat.even_iff]
theorem arithC318_142_142_142 : arithC (142) 142 142 = 1 / 2822960 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_142_142_142, oddPart318_142_142, oddPart318_142_142, totient318_142_284]

theorem deltaSumOver318_142_base : deltaSumOver (142) {2, 71} = 881893 / 2822960 := by
  have hpow : ({2, 71} : Finset ℕ).powerset = {∅, {2}, {71}, {2, 71}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC318_142_1_1, arithC318_142_1_2, arithC318_142_1_71, arithC318_142_1_142, arithC318_142_2_1, arithC318_142_2_2, arithC318_142_2_71, arithC318_142_2_142, arithC318_142_71_1, arithC318_142_71_2, arithC318_142_71_71, arithC318_142_71_142, arithC318_142_142_1, arithC318_142_142_2, arithC318_142_142_71, arithC318_142_142_142]

theorem deltaSumOver318_142_primeSetUpTo_pos : 0 < deltaSumOver (142 : ℤ) (primeSetUpTo 142) := by
  have hsub : ({2, 71} : Finset ℕ) ⊆ primeSetUpTo 142 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hunion : primeSetUpTo 142 = {2, 71} ∪ (primeSetUpTo 142 \ {2, 71}) := (Finset.union_sdiff_of_subset hsub).symm
  rw [hunion, deltaSumOver_union_prod Finset.disjoint_sdiff ?_ ?_ ?_]
  · refine mul_pos ?_ (Finset.prod_pos ?_)
    · rw [deltaSumOver318_142_base]; norm_num
    · intro q hq
      have hqP : q ∈ primeSetUpTo 142 := (Finset.mem_sdiff.mp hq).1
      have hqT : q ∉ ({2, 71} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
      simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
      have hq2 : q ≠ 2 := by
        intro h; rw [h] at hqT; simp at hqT
      exact (localFactor_spec hqP.2 hq2).2.2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  · intro q hq
    have hqP : q ∈ primeSetUpTo 142 := (Finset.mem_sdiff.mp hq).1
    have hqT : q ∉ ({2, 71} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
    simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
    have hq2 : q ≠ 2 := by
      intro h; rw [h] at hqT; simp at hqT
    exact ⟨hqP.2, hq2⟩
  · intro q hq
    have hqP : q ∈ primeSetUpTo 142 := (Finset.mem_sdiff.mp hq).1
    have hqT : q ∉ ({2, 71} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
    simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
    have hqprime : q.Prime := hqP.2
    have hq2 : q ≠ 2 := by
      intro h; rw [h] at hqT; simp at hqT
    have hk318 : (142 : ℤ) ≠ 0 := by norm_num
    have hqk : ¬ q ∣ 142 := by
      intro hd
      have hd2 : q ∣ 2 * 71 := by rwa [show (142 : ℕ) = 2 * 71 by norm_num] at hd
      rcases hqprime.dvd_mul.mp hd2 with h | h
      ·
        have hq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h
        exact hqT (by simp [hq])
      ·
        have hq : q = 71 := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h
        exact hqT (by simp [hq])
    intro m n hm hn h1 h2
    exact d2InvAtPrime_of_not_dvd (m := m) (n := n) hk318 hqprime hq2 hqk hm hn h1 h2

theorem deltaBasePosFour_onehundredfortytwo : DeltaBasePosFour (142 : ℤ) := by
  refine ⟨142, by norm_num, ?_⟩
  exact deltaSumOver318_142_primeSetUpTo_pos

set_option linter.style.haveILetI false in
theorem padicValRat318_142_71 : padicValRat 71 (142 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 71) := ⟨by norm_num⟩
  have hu : padicValRat 71 (2 : ℚ) = 0 := by
    have h : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
    rw [h, padicValRat.of_nat, Nat.cast_eq_zero]
    exact multiplicity_eq_zero_of_not_dvd (a := 71) (b := 2) (by norm_num)
  have hw : padicValRat 71 (71 : ℚ) = 1 := padicValRat.self (by norm_num)
  rw [show (142 : ℚ) = 71 * 2 by norm_num,
    padicValRat.mul (p := 71) (by norm_num) (by norm_num), hw, hu]
  norm_num
theorem hrOne318_142 : HrOne (142 : ℤ) := ⟨71, by norm_num, by norm_num, by norm_num, padicValRat318_142_71⟩
theorem hrAll_onehundredfortytwo : HrAll (142 : ℤ) := HrAll_of_HrOne hrOne318_142

theorem sectorSplitHypFour_onehundredfortytwo : SectorSplitHypFour (142 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num) hrAll_onehundredfortytwo deltaBasePosFour_onehundredfortytwo

/-! ## `k = 218` -/

theorem squarefree318_218_1 : Squarefree (1 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 1 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 2 := by
    by_contra h
    have hb : 2 ≤ x := by omega
    have hbb : 2 * 2 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
theorem sqfIntBase318_218_1 : sqfInt (1 : ℤ) = 1 := by
  exact sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simp)
theorem sqfIntNegBase318_218_1 : sqfInt (-(1 : ℤ)) = -1 := by
  rw [sqfInt_neg (d := (1 : ℤ)) (by norm_num), sqfIntBase318_218_1]

theorem squarefree318_218_2 : Squarefree (2 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 2 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 2 := by
    by_contra h
    have hb : 2 ≤ x := by omega
    have hbb : 2 * 2 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
theorem sqfIntBase318_218_2 : sqfInt (2 : ℤ) = 2 := by
  exact sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree318_218_2)
theorem sqfIntNegBase318_218_2 : sqfInt (-(2 : ℤ)) = -2 := by
  rw [sqfInt_neg (d := (2 : ℤ)) (by norm_num), sqfIntBase318_218_2]

theorem squarefree318_218_109 : Squarefree (109 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 109 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 11 := by
    by_contra h
    have hb : 11 ≤ x := by omega
    have hbb : 11 * 11 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
theorem sqfIntBase318_218_109 : sqfInt (109 : ℤ) = 109 := by
  exact sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree318_218_109)
theorem sqfIntNegBase318_218_109 : sqfInt (-(109 : ℤ)) = -109 := by
  rw [sqfInt_neg (d := (109 : ℤ)) (by norm_num), sqfIntBase318_218_109]

theorem squarefree318_218_218 : Squarefree (218 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 218 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 15 := by
    by_contra h
    have hb : 15 ≤ x := by omega
    have hbb : 15 * 15 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
theorem sqfIntBase318_218_218 : sqfInt (218 : ℤ) = 218 := by
  exact sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree318_218_218)
theorem sqfIntNegBase318_218_218 : sqfInt (-(218 : ℤ)) = -218 := by
  rw [sqfInt_neg (d := (218 : ℤ)) (by norm_num), sqfIntBase318_218_218]

theorem sqfInt318_218_neg_218 : sqfInt (-218 : ℤ) = -218 := by
  exact sqfIntNegBase318_218_218
theorem disc318_218_neg_218 : (quadDisc (sqfInt (-218 : ℤ))).natAbs = 872 := by
  rw [sqfInt318_218_neg_218]; norm_num [quadDisc]
theorem sqfInt318_218_218 : sqfInt (218 : ℤ) = 218 := by
  exact sqfIntBase318_218_218
theorem disc318_218_218 : (quadDisc (sqfInt (218 : ℤ))).natAbs = 872 := by
  rw [sqfInt318_218_218]; norm_num [quadDisc]
theorem sqfInt318_218_neg_436 : sqfInt (-436 : ℤ) = -109 := by
  have h : (-436 : ℤ) = (-109 : ℤ) * (2 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_218_109]
theorem disc318_218_neg_436 : (quadDisc (sqfInt (-436 : ℤ))).natAbs = 436 := by
  rw [sqfInt318_218_neg_436]; norm_num [quadDisc]
theorem sqfInt318_218_436 : sqfInt (436 : ℤ) = 109 := by
  have h : (436 : ℤ) = (109 : ℤ) * (2 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_218_109]
theorem disc318_218_436 : (quadDisc (sqfInt (436 : ℤ))).natAbs = 109 := by
  rw [sqfInt318_218_436]; norm_num [quadDisc]
theorem sqfInt318_218_neg_872 : sqfInt (-872 : ℤ) = -218 := by
  have h : (-872 : ℤ) = (-218 : ℤ) * (2 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_218_218]
theorem disc318_218_neg_872 : (quadDisc (sqfInt (-872 : ℤ))).natAbs = 872 := by
  rw [sqfInt318_218_neg_872]; norm_num [quadDisc]
theorem sqfInt318_218_872 : sqfInt (872 : ℤ) = 218 := by
  have h : (872 : ℤ) = (218 : ℤ) * (2 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_218_218]
theorem disc318_218_872 : (quadDisc (sqfInt (872 : ℤ))).natAbs = 872 := by
  rw [sqfInt318_218_872]; norm_num [quadDisc]
theorem sqfInt318_218_neg_141490089395074052877456024971247616 : sqfInt (-141490089395074052877456024971247616 : ℤ) = -109 := by
  have h : (-141490089395074052877456024971247616 : ℤ) = (-109 : ℤ) * (36028797018963968 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_218_109]
theorem disc318_218_neg_141490089395074052877456024971247616 : (quadDisc (sqfInt (-141490089395074052877456024971247616 : ℤ))).natAbs = 436 := by
  rw [sqfInt318_218_neg_141490089395074052877456024971247616]; norm_num [quadDisc]
theorem sqfInt318_218_141490089395074052877456024971247616 : sqfInt (141490089395074052877456024971247616 : ℤ) = 109 := by
  have h : (141490089395074052877456024971247616 : ℤ) = (109 : ℤ) * (36028797018963968 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_218_109]
theorem disc318_218_141490089395074052877456024971247616 : (quadDisc (sqfInt (141490089395074052877456024971247616 : ℤ))).natAbs = 109 := by
  rw [sqfInt318_218_141490089395074052877456024971247616]; norm_num [quadDisc]
theorem sqfInt318_218_neg_779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168 : sqfInt (-779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168 : ℤ) = -218 := by
  have h : (-779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168 : ℤ) = (-218 : ℤ) * (1890822034422687798182365514467346323972934323396410982503521882989723717003639609151510958459808793142132984664676545199079424 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_218_218]
theorem disc318_218_neg_779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168 : (quadDisc (sqfInt (-779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168 : ℤ))).natAbs = 872 := by
  rw [sqfInt318_218_neg_779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168]; norm_num [quadDisc]
theorem sqfInt318_218_779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168 : sqfInt (779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168 : ℤ) = 218 := by
  have h : (779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168 : ℤ) = (218 : ℤ) * (1890822034422687798182365514467346323972934323396410982503521882989723717003639609151510958459808793142132984664676545199079424 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_218_218]
theorem disc318_218_779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168 : (quadDisc (sqfInt (779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168 : ℤ))).natAbs = 872 := by
  rw [sqfInt318_218_779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168]; norm_num [quadDisc]
theorem sqfInt318_218_neg_1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336 : sqfInt (-1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336 : ℤ) = -109 := by
  have h : (-1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336 : ℤ) = (-109 : ℤ) * (3781644068845375596364731028934692647945868646792821965007043765979447434007279218303021916919617586284265969329353090398158848 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_218_109]
theorem disc318_218_neg_1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336 : (quadDisc (sqfInt (-1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336 : ℤ))).natAbs = 436 := by
  rw [sqfInt318_218_neg_1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336]; norm_num [quadDisc]
theorem sqfInt318_218_1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336 : sqfInt (1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336 : ℤ) = 109 := by
  have h : (1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336 : ℤ) = (109 : ℤ) * (3781644068845375596364731028934692647945868646792821965007043765979447434007279218303021916919617586284265969329353090398158848 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_218_109]
theorem disc318_218_1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336 : (quadDisc (sqfInt (1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336 : ℤ))).natAbs = 109 := by
  rw [sqfInt318_218_1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336]; norm_num [quadDisc]

theorem notQuartic318_218_218 (l : ℕ) : ¬ quarticArith l (218 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt318_218_218] at h <;> norm_num at h
theorem notQuartic318_218_872 (l : ℕ) : ¬ quarticArith l (872 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt318_218_872] at h <;> norm_num at h

theorem fact318_218_1 : (1 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem mult318_218_1 : multiplicity 2 (1 : ℕ) = 0 := by
  rw [← Nat.factorization_def 1 Nat.prime_two]; exact fact318_218_1
theorem fact318_218_2 : (2 : ℕ).factorization 2 = 1 := by
  rw [show (2 : ℕ) = 2 ^ 1 * 1 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two]
theorem mult318_218_2 : multiplicity 2 (2 : ℕ) = 1 := by
  rw [← Nat.factorization_def 2 Nat.prime_two]; exact fact318_218_2
theorem fact318_218_4 : (4 : ℕ).factorization 2 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 * 1 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two]
theorem mult318_218_4 : multiplicity 2 (4 : ℕ) = 2 := by
  rw [← Nat.factorization_def 4 Nat.prime_two]; exact fact318_218_4
theorem fact318_218_109 : (109 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem mult318_218_109 : multiplicity 2 (109 : ℕ) = 0 := by
  rw [← Nat.factorization_def 109 Nat.prime_two]; exact fact318_218_109
theorem fact318_218_218 : (218 : ℕ).factorization 2 = 1 := by
  rw [show (218 : ℕ) = 2 ^ 1 * 109 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 109) by norm_num)]
theorem mult318_218_218 : multiplicity 2 (218 : ℕ) = 1 := by
  rw [← Nat.factorization_def 218 Nat.prime_two]; exact fact318_218_218
theorem fact318_218_436 : (436 : ℕ).factorization 2 = 2 := by
  rw [show (436 : ℕ) = 2 ^ 2 * 109 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 109) by norm_num)]
theorem mult318_218_436 : multiplicity 2 (436 : ℕ) = 2 := by
  rw [← Nat.factorization_def 436 Nat.prime_two]; exact fact318_218_436

theorem oddPart318_218_1 : oddPartN 1 = 1 := by
  unfold oddPartN; rw [fact318_218_1]; norm_num
theorem oddPart318_218_2 : oddPartN 2 = 1 := by
  unfold oddPartN; rw [fact318_218_2]; norm_num
theorem oddPart318_218_109 : oddPartN 109 = 109 := by
  unfold oddPartN; rw [fact318_218_109]; norm_num
theorem oddPart318_218_218 : oddPartN 218 = 109 := by
  unfold oddPartN; rw [fact318_218_218]; norm_num
set_option maxRecDepth 8192 in
theorem totient318_218_2 : (2 : ℕ).totient = 1 := by decide
set_option maxRecDepth 8192 in
theorem totient318_218_4 : (4 : ℕ).totient = 2 := by decide
set_option maxRecDepth 8192 in
theorem totient318_218_218 : (218 : ℕ).totient = 108 := by decide
set_option maxRecDepth 8192 in
theorem totient318_218_436 : (436 : ℕ).totient = 216 := by decide

theorem d2arith318_218_1_1 : d2arith 1 1 (218) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_872, disc318_218_872, mult318_218_1, mult318_218_2, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_1_1 : arithC (218) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_1_1, oddPart318_218_1, oddPart318_218_1, totient318_218_2]
theorem d2arith318_218_1_2 : d2arith 1 2 (218) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_872, disc318_218_872, mult318_218_2, mult318_218_4, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_1_2 : arithC (218) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_1_2, oddPart318_218_2, oddPart318_218_1, totient318_218_4]
theorem d2arith318_218_1_109 : d2arith 1 109 (218) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_872, disc318_218_872, mult318_218_109, mult318_218_218, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_1_109 : arithC (218) 1 109 = 1 / 23544 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_1_109, oddPart318_218_109, oddPart318_218_1, totient318_218_218]
theorem d2arith318_218_1_218 : d2arith 1 218 (218) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_872, disc318_218_872, mult318_218_218, mult318_218_436, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_1_218 : arithC (218) 1 218 = 1 / 94176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_1_218, oddPart318_218_218, oddPart318_218_1, totient318_218_436]
theorem d2arith318_218_2_1 : d2arith 2 1 (218) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_436, disc318_218_436, disc318_218_neg_872, disc318_218_872, mult318_218_2, mult318_218_4, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_2_1 : arithC (218) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_2_1, oddPart318_218_2, oddPart318_218_1, totient318_218_4]
theorem d2arith318_218_2_2 : d2arith 2 2 (218) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_436, disc318_218_436, disc318_218_neg_872, disc318_218_872, mult318_218_2, mult318_218_4, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_2_2 : arithC (218) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_2_2, oddPart318_218_2, oddPart318_218_2, totient318_218_4]
theorem d2arith318_218_2_109 : d2arith 2 109 (218) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_872, disc318_218_872, disc318_218_neg_141490089395074052877456024971247616, disc318_218_141490089395074052877456024971247616, mult318_218_218, mult318_218_436, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_2_109 : arithC (218) 2 109 = 1 / 47088 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_2_109, oddPart318_218_218, oddPart318_218_1, totient318_218_436]
theorem d2arith318_218_2_218 : d2arith 2 218 (218) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_872, disc318_218_872, disc318_218_neg_141490089395074052877456024971247616, disc318_218_141490089395074052877456024971247616, mult318_218_218, mult318_218_436, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_2_218 : arithC (218) 2 218 = 1 / 94176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_2_218, oddPart318_218_218, oddPart318_218_2, totient318_218_436]
theorem d2arith318_218_109_1 : d2arith 109 1 (218) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_872, disc318_218_872, mult318_218_109, mult318_218_218, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_109_1 : arithC (218) 109 1 = 1 / 23544 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_109_1, oddPart318_218_109, oddPart318_218_1, totient318_218_218]
theorem d2arith318_218_109_2 : d2arith 109 2 (218) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_872, disc318_218_872, mult318_218_218, mult318_218_436, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_109_2 : arithC (218) 109 2 = 1 / 94176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_109_2, oddPart318_218_218, oddPart318_218_1, totient318_218_436]
theorem d2arith318_218_109_109 : d2arith 109 109 (218) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_872, disc318_218_872, mult318_218_109, mult318_218_218, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_109_109 : arithC (218) 109 109 = 1 / 2566296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_109_109, oddPart318_218_109, oddPart318_218_109, totient318_218_218]
theorem d2arith318_218_109_218 : d2arith 109 218 (218) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_872, disc318_218_872, mult318_218_218, mult318_218_436, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_109_218 : arithC (218) 109 218 = 1 / 10265184 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_109_218, oddPart318_218_218, oddPart318_218_109, totient318_218_436]
theorem d2arith318_218_218_1 : d2arith 218 1 (218) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_872, disc318_218_872, disc318_218_neg_779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168, disc318_218_779395336557120727452435537630151275228814215347792701328333141932040506895886741907210769615977314633153093606726139747539240083899274072117915758948740583498229883044791920049040373472545089451191661069395094905145941406921682385734378700705399117447168, disc318_218_neg_1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336, disc318_218_1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336, mult318_218_218, mult318_218_436, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_218_1 : arithC (218) 218 1 = 1 / 47088 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_218_1, oddPart318_218_218, oddPart318_218_1, totient318_218_436]
theorem d2arith318_218_218_2 : d2arith 218 2 (218) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_872, disc318_218_872, disc318_218_neg_1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336, disc318_218_1558790673114241454904871075260302550457628430695585402656666283864081013791773483814421539231954629266306187213452279495078480167798548144235831517897481166996459766089583840098080746945090178902383322138790189810291882813843364771468757401410798234894336, mult318_218_218, mult318_218_436, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_218_2 : arithC (218) 218 2 = 1 / 94176 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_218_2, oddPart318_218_218, oddPart318_218_2, totient318_218_436]
theorem d2arith318_218_218_109 : d2arith 218 109 (218) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_436, disc318_218_436, disc318_218_neg_872, disc318_218_872, mult318_218_218, mult318_218_436, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_218_109 : arithC (218) 218 109 = 1 / 5132592 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_218_109, oddPart318_218_218, oddPart318_218_109, totient318_218_436]
theorem d2arith318_218_218_218 : d2arith 218 218 (218) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_218_neg_218, disc318_218_218, disc318_218_neg_436, disc318_218_436, disc318_218_neg_872, disc318_218_872, mult318_218_218, mult318_218_436, notQuartic318_218_218, notQuartic318_218_872, Nat.odd_iff, Nat.even_iff]
theorem arithC318_218_218_218 : arithC (218) 218 218 = 1 / 10265184 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_218_218_218, oddPart318_218_218, oddPart318_218_218, totient318_218_436]

theorem deltaSumOver318_218_base : deltaSumOver (218) {2, 109} = 801859 / 2566296 := by
  have hpow : ({2, 109} : Finset ℕ).powerset = {∅, {2}, {109}, {2, 109}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC318_218_1_1, arithC318_218_1_2, arithC318_218_1_109, arithC318_218_1_218, arithC318_218_2_1, arithC318_218_2_2, arithC318_218_2_109, arithC318_218_2_218, arithC318_218_109_1, arithC318_218_109_2, arithC318_218_109_109, arithC318_218_109_218, arithC318_218_218_1, arithC318_218_218_2, arithC318_218_218_109, arithC318_218_218_218]

theorem deltaSumOver318_218_primeSetUpTo_pos : 0 < deltaSumOver (218 : ℤ) (primeSetUpTo 218) := by
  have hsub : ({2, 109} : Finset ℕ) ⊆ primeSetUpTo 218 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hunion : primeSetUpTo 218 = {2, 109} ∪ (primeSetUpTo 218 \ {2, 109}) := (Finset.union_sdiff_of_subset hsub).symm
  rw [hunion, deltaSumOver_union_prod Finset.disjoint_sdiff ?_ ?_ ?_]
  · refine mul_pos ?_ (Finset.prod_pos ?_)
    · rw [deltaSumOver318_218_base]; norm_num
    · intro q hq
      have hqP : q ∈ primeSetUpTo 218 := (Finset.mem_sdiff.mp hq).1
      have hqT : q ∉ ({2, 109} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
      simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
      have hq2 : q ≠ 2 := by
        intro h; rw [h] at hqT; simp at hqT
      exact (localFactor_spec hqP.2 hq2).2.2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> norm_num
  · intro q hq
    have hqP : q ∈ primeSetUpTo 218 := (Finset.mem_sdiff.mp hq).1
    have hqT : q ∉ ({2, 109} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
    simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
    have hq2 : q ≠ 2 := by
      intro h; rw [h] at hqT; simp at hqT
    exact ⟨hqP.2, hq2⟩
  · intro q hq
    have hqP : q ∈ primeSetUpTo 218 := (Finset.mem_sdiff.mp hq).1
    have hqT : q ∉ ({2, 109} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
    simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
    have hqprime : q.Prime := hqP.2
    have hq2 : q ≠ 2 := by
      intro h; rw [h] at hqT; simp at hqT
    have hk318 : (218 : ℤ) ≠ 0 := by norm_num
    have hqk : ¬ q ∣ 218 := by
      intro hd
      have hd2 : q ∣ 2 * 109 := by rwa [show (218 : ℕ) = 2 * 109 by norm_num] at hd
      rcases hqprime.dvd_mul.mp hd2 with h | h
      ·
        have hq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h
        exact hqT (by simp [hq])
      ·
        have hq : q = 109 := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h
        exact hqT (by simp [hq])
    intro m n hm hn h1 h2
    exact d2InvAtPrime_of_not_dvd (m := m) (n := n) hk318 hqprime hq2 hqk hm hn h1 h2

theorem deltaBasePosFour_twohundredeighteen : DeltaBasePosFour (218 : ℤ) := by
  refine ⟨218, by norm_num, ?_⟩
  exact deltaSumOver318_218_primeSetUpTo_pos

set_option linter.style.haveILetI false in
theorem padicValRat318_218_109 : padicValRat 109 (218 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 109) := ⟨by norm_num⟩
  have hu : padicValRat 109 (2 : ℚ) = 0 := by
    have h : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
    rw [h, padicValRat.of_nat, Nat.cast_eq_zero]
    exact multiplicity_eq_zero_of_not_dvd (a := 109) (b := 2) (by norm_num)
  have hw : padicValRat 109 (109 : ℚ) = 1 := padicValRat.self (by norm_num)
  rw [show (218 : ℚ) = 109 * 2 by norm_num,
    padicValRat.mul (p := 109) (by norm_num) (by norm_num), hw, hu]
  norm_num
theorem hrOne318_218 : HrOne (218 : ℤ) := ⟨109, by norm_num, by norm_num, by norm_num, padicValRat318_218_109⟩
theorem hrAll_twohundredeighteen : HrAll (218 : ℤ) := HrAll_of_HrOne hrOne318_218

theorem sectorSplitHypFour_twohundredeighteen : SectorSplitHypFour (218 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num) hrAll_twohundredeighteen deltaBasePosFour_twohundredeighteen

/-! ## `k = 266` -/

theorem squarefree318_266_1 : Squarefree (1 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 1 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 2 := by
    by_contra h
    have hb : 2 ≤ x := by omega
    have hbb : 2 * 2 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
theorem sqfIntBase318_266_1 : sqfInt (1 : ℤ) = 1 := by
  exact sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simp)
theorem sqfIntNegBase318_266_1 : sqfInt (-(1 : ℤ)) = -1 := by
  rw [sqfInt_neg (d := (1 : ℤ)) (by norm_num), sqfIntBase318_266_1]

theorem squarefree318_266_2 : Squarefree (2 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 2 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 2 := by
    by_contra h
    have hb : 2 ≤ x := by omega
    have hbb : 2 * 2 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
theorem sqfIntBase318_266_2 : sqfInt (2 : ℤ) = 2 := by
  exact sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree318_266_2)
theorem sqfIntNegBase318_266_2 : sqfInt (-(2 : ℤ)) = -2 := by
  rw [sqfInt_neg (d := (2 : ℤ)) (by norm_num), sqfIntBase318_266_2]

theorem squarefree318_266_133 : Squarefree (133 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 133 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 12 := by
    by_contra h
    have hb : 12 ≤ x := by omega
    have hbb : 12 * 12 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
theorem sqfIntBase318_266_133 : sqfInt (133 : ℤ) = 133 := by
  exact sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree318_266_133)
theorem sqfIntNegBase318_266_133 : sqfInt (-(133 : ℤ)) = -133 := by
  rw [sqfInt_neg (d := (133 : ℤ)) (by norm_num), sqfIntBase318_266_133]

theorem squarefree318_266_266 : Squarefree (266 : ℕ) := by
  intro x hx
  have hle : x * x ≤ 266 := Nat.le_of_dvd (by norm_num) hx
  have hxlt : x < 17 := by
    by_contra h
    have hb : 17 ≤ x := by omega
    have hbb : 17 * 17 ≤ x * x := Nat.mul_le_mul hb hb
    omega
  interval_cases x
  · norm_num at hx
  · exact isUnit_one
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
  · norm_num at hx
theorem sqfIntBase318_266_266 : sqfInt (266 : ℤ) = 266 := by
  exact sqfInt_eq_self_of_natAbs_squarefree (by norm_num) (by simpa using squarefree318_266_266)
theorem sqfIntNegBase318_266_266 : sqfInt (-(266 : ℤ)) = -266 := by
  rw [sqfInt_neg (d := (266 : ℤ)) (by norm_num), sqfIntBase318_266_266]

theorem sqfInt318_266_neg_266 : sqfInt (-266 : ℤ) = -266 := by
  exact sqfIntNegBase318_266_266
theorem disc318_266_neg_266 : (quadDisc (sqfInt (-266 : ℤ))).natAbs = 1064 := by
  rw [sqfInt318_266_neg_266]; norm_num [quadDisc]
theorem sqfInt318_266_266 : sqfInt (266 : ℤ) = 266 := by
  exact sqfIntBase318_266_266
theorem disc318_266_266 : (quadDisc (sqfInt (266 : ℤ))).natAbs = 1064 := by
  rw [sqfInt318_266_266]; norm_num [quadDisc]
theorem sqfInt318_266_neg_532 : sqfInt (-532 : ℤ) = -133 := by
  have h : (-532 : ℤ) = (-133 : ℤ) * (2 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_133]
theorem disc318_266_neg_532 : (quadDisc (sqfInt (-532 : ℤ))).natAbs = 532 := by
  rw [sqfInt318_266_neg_532]; norm_num [quadDisc]
theorem sqfInt318_266_532 : sqfInt (532 : ℤ) = 133 := by
  have h : (532 : ℤ) = (133 : ℤ) * (2 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_133]
theorem disc318_266_532 : (quadDisc (sqfInt (532 : ℤ))).natAbs = 133 := by
  rw [sqfInt318_266_532]; norm_num [quadDisc]
theorem sqfInt318_266_neg_1064 : sqfInt (-1064 : ℤ) = -266 := by
  have h : (-1064 : ℤ) = (-266 : ℤ) * (2 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_266]
theorem disc318_266_neg_1064 : (quadDisc (sqfInt (-1064 : ℤ))).natAbs = 1064 := by
  rw [sqfInt318_266_neg_1064]; norm_num [quadDisc]
theorem sqfInt318_266_1064 : sqfInt (1064 : ℤ) = 266 := by
  have h : (1064 : ℤ) = (266 : ℤ) * (2 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_266]
theorem disc318_266_1064 : (quadDisc (sqfInt (1064 : ℤ))).natAbs = 1064 := by
  rw [sqfInt318_266_1064]; norm_num [quadDisc]
theorem sqfInt318_266_neg_34048 : sqfInt (-34048 : ℤ) = -133 := by
  have h : (-34048 : ℤ) = (-133 : ℤ) * (16 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_133]
theorem disc318_266_neg_34048 : (quadDisc (sqfInt (-34048 : ℤ))).natAbs = 532 := by
  rw [sqfInt318_266_neg_34048]; norm_num [quadDisc]
theorem sqfInt318_266_34048 : sqfInt (34048 : ℤ) = 133 := by
  have h : (34048 : ℤ) = (133 : ℤ) * (16 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_133]
theorem disc318_266_34048 : (quadDisc (sqfInt (34048 : ℤ))).natAbs = 133 := by
  rw [sqfInt318_266_34048]; norm_num [quadDisc]
theorem sqfInt318_266_neg_139460608 : sqfInt (-139460608 : ℤ) = -133 := by
  have h : (-139460608 : ℤ) = (-133 : ℤ) * (1024 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_133]
theorem disc318_266_neg_139460608 : (quadDisc (sqfInt (-139460608 : ℤ))).natAbs = 532 := by
  rw [sqfInt318_266_neg_139460608]; norm_num [quadDisc]
theorem sqfInt318_266_139460608 : sqfInt (139460608 : ℤ) = 133 := by
  have h : (139460608 : ℤ) = (133 : ℤ) * (1024 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_133]
theorem disc318_266_139460608 : (quadDisc (sqfInt (139460608 : ℤ))).natAbs = 133 := by
  rw [sqfInt318_266_139460608]; norm_num [quadDisc]
theorem sqfInt318_266_neg_94226152134563456 : sqfInt (-94226152134563456 : ℤ) = -266 := by
  have h : (-94226152134563456 : ℤ) = (-266 : ℤ) * (18821096 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_266]
theorem disc318_266_neg_94226152134563456 : (quadDisc (sqfInt (-94226152134563456 : ℤ))).natAbs = 1064 := by
  rw [sqfInt318_266_neg_94226152134563456]; norm_num [quadDisc]
theorem sqfInt318_266_94226152134563456 : sqfInt (94226152134563456 : ℤ) = 266 := by
  have h : (94226152134563456 : ℤ) = (266 : ℤ) * (18821096 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_266]
theorem disc318_266_94226152134563456 : (quadDisc (sqfInt (94226152134563456 : ℤ))).natAbs = 1064 := by
  rw [sqfInt318_266_94226152134563456]; norm_num [quadDisc]
theorem sqfInt318_266_neg_188452304269126912 : sqfInt (-188452304269126912 : ℤ) = -133 := by
  have h : (-188452304269126912 : ℤ) = (-133 : ℤ) * (37642192 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_133]
theorem disc318_266_neg_188452304269126912 : (quadDisc (sqfInt (-188452304269126912 : ℤ))).natAbs = 532 := by
  rw [sqfInt318_266_neg_188452304269126912]; norm_num [quadDisc]
theorem sqfInt318_266_188452304269126912 : sqfInt (188452304269126912 : ℤ) = 133 := by
  have h : (188452304269126912 : ℤ) = (133 : ℤ) * (37642192 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_133]
theorem disc318_266_188452304269126912 : (quadDisc (sqfInt (188452304269126912 : ℤ))).natAbs = 133 := by
  rw [sqfInt318_266_188452304269126912]; norm_num [quadDisc]
theorem sqfInt318_266_neg_49401640850326005219328 : sqfInt (-49401640850326005219328 : ℤ) = -133 := by
  have h : (-49401640850326005219328 : ℤ) = (-133 : ℤ) * (19272802304 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_133]
theorem disc318_266_neg_49401640850326005219328 : (quadDisc (sqfInt (-49401640850326005219328 : ℤ))).natAbs = 532 := by
  rw [sqfInt318_266_neg_49401640850326005219328]; norm_num [quadDisc]
theorem sqfInt318_266_49401640850326005219328 : sqfInt (49401640850326005219328 : ℤ) = 133 := by
  have h : (49401640850326005219328 : ℤ) = (133 : ℤ) * (19272802304 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_133]
theorem disc318_266_49401640850326005219328 : (quadDisc (sqfInt (49401640850326005219328 : ℤ))).natAbs = 133 := by
  rw [sqfInt318_266_49401640850326005219328]; norm_num [quadDisc]
theorem sqfInt318_266_neg_2896483507231028201000244658459211015913472 : sqfInt (-2896483507231028201000244658459211015913472 : ℤ) = -133 := by
  have h : (-2896483507231028201000244658459211015913472 : ℤ) = (-133 : ℤ) * (147573952589676412928 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_133]
theorem disc318_266_neg_2896483507231028201000244658459211015913472 : (quadDisc (sqfInt (-2896483507231028201000244658459211015913472 : ℤ))).natAbs = 532 := by
  rw [sqfInt318_266_neg_2896483507231028201000244658459211015913472]; norm_num [quadDisc]
theorem sqfInt318_266_2896483507231028201000244658459211015913472 : sqfInt (2896483507231028201000244658459211015913472 : ℤ) = 133 := by
  have h : (2896483507231028201000244658459211015913472 : ℤ) = (133 : ℤ) * (147573952589676412928 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_133]
theorem disc318_266_2896483507231028201000244658459211015913472 : (quadDisc (sqfInt (2896483507231028201000244658459211015913472 : ℤ))).natAbs = 133 := by
  rw [sqfInt318_266_2896483507231028201000244658459211015913472]; norm_num [quadDisc]
theorem sqfInt318_266_neg_11823637220585080101130704773304865991424475136 : sqfInt (-11823637220585080101130704773304865991424475136 : ℤ) = -266 := by
  have h : (-11823637220585080101130704773304865991424475136 : ℤ) = (-266 : ℤ) * (6667065620433171892736 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_266]
theorem disc318_266_neg_11823637220585080101130704773304865991424475136 : (quadDisc (sqfInt (-11823637220585080101130704773304865991424475136 : ℤ))).natAbs = 1064 := by
  rw [sqfInt318_266_neg_11823637220585080101130704773304865991424475136]; norm_num [quadDisc]
theorem sqfInt318_266_11823637220585080101130704773304865991424475136 : sqfInt (11823637220585080101130704773304865991424475136 : ℤ) = 266 := by
  have h : (11823637220585080101130704773304865991424475136 : ℤ) = (266 : ℤ) * (6667065620433171892736 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_266]
theorem disc318_266_11823637220585080101130704773304865991424475136 : (quadDisc (sqfInt (11823637220585080101130704773304865991424475136 : ℤ))).natAbs = 1064 := by
  rw [sqfInt318_266_11823637220585080101130704773304865991424475136]; norm_num [quadDisc]
theorem sqfInt318_266_neg_23647274441170160202261409546609731982848950272 : sqfInt (-23647274441170160202261409546609731982848950272 : ℤ) = -133 := by
  have h : (-23647274441170160202261409546609731982848950272 : ℤ) = (-133 : ℤ) * (13334131240866343785472 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_133]
theorem disc318_266_neg_23647274441170160202261409546609731982848950272 : (quadDisc (sqfInt (-23647274441170160202261409546609731982848950272 : ℤ))).natAbs = 532 := by
  rw [sqfInt318_266_neg_23647274441170160202261409546609731982848950272]; norm_num [quadDisc]
theorem sqfInt318_266_23647274441170160202261409546609731982848950272 : sqfInt (23647274441170160202261409546609731982848950272 : ℤ) = 133 := by
  have h : (23647274441170160202261409546609731982848950272 : ℤ) = (133 : ℤ) * (13334131240866343785472 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_133]
theorem disc318_266_23647274441170160202261409546609731982848950272 : (quadDisc (sqfInt (23647274441170160202261409546609731982848950272 : ℤ))).natAbs = 133 := by
  rw [sqfInt318_266_23647274441170160202261409546609731982848950272]; norm_num [quadDisc]
theorem sqfInt318_266_neg_1513425564234890252944730210983022846902332817408 : sqfInt (-1513425564234890252944730210983022846902332817408 : ℤ) = -133 := by
  have h : (-1513425564234890252944730210983022846902332817408 : ℤ) = (-133 : ℤ) * (106673049926930750283776 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_133]
theorem disc318_266_neg_1513425564234890252944730210983022846902332817408 : (quadDisc (sqfInt (-1513425564234890252944730210983022846902332817408 : ℤ))).natAbs = 532 := by
  rw [sqfInt318_266_neg_1513425564234890252944730210983022846902332817408]; norm_num [quadDisc]
theorem sqfInt318_266_1513425564234890252944730210983022846902332817408 : sqfInt (1513425564234890252944730210983022846902332817408 : ℤ) = 133 := by
  have h : (1513425564234890252944730210983022846902332817408 : ℤ) = (133 : ℤ) * (106673049926930750283776 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_133]
theorem disc318_266_1513425564234890252944730210983022846902332817408 : (quadDisc (sqfInt (1513425564234890252944730210983022846902332817408 : ℤ))).natAbs = 133 := by
  rw [sqfInt318_266_1513425564234890252944730210983022846902332817408]; norm_num [quadDisc]
theorem sqfInt318_266_neg_32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296 : sqfInt (-32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296 : ℤ) = -266 := by
  have h : (-32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296 : ℤ) = (-266 : ℤ) * (11020162984956711817863105820991800930851826124043146529290581686155574457855702229325162253354166795220440185050525935349501952647146784383342140538980050927616 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_266]
theorem disc318_266_neg_32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296 : (quadDisc (sqfInt (-32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296 : ℤ))).natAbs = 1064 := by
  rw [sqfInt318_266_neg_32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296]; norm_num [quadDisc]
theorem sqfInt318_266_32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296 : sqfInt (32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296 : ℤ) = 266 := by
  have h : (32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296 : ℤ) = (266 : ℤ) * (11020162984956711817863105820991800930851826124043146529290581686155574457855702229325162253354166795220440185050525935349501952647146784383342140538980050927616 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_266]
theorem disc318_266_32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296 : (quadDisc (sqfInt (32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296 : ℤ))).natAbs = 1064 := by
  rw [sqfInt318_266_32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296]; norm_num [quadDisc]
theorem sqfInt318_266_neg_64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592 : sqfInt (-64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592 : ℤ) = -133 := by
  have h : (-64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592 : ℤ) = (-133 : ℤ) * (22040325969913423635726211641983601861703652248086293058581163372311148915711404458650324506708333590440880370101051870699003905294293568766684281077960101855232 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntNegBase318_266_133]
theorem disc318_266_neg_64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592 : (quadDisc (sqfInt (-64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592 : ℤ))).natAbs = 532 := by
  rw [sqfInt318_266_neg_64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592]; norm_num [quadDisc]
theorem sqfInt318_266_64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592 : sqfInt (64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592 : ℤ) = 133 := by
  have h : (64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592 : ℤ) = (133 : ℤ) * (22040325969913423635726211641983601861703652248086293058581163372311148915711404458650324506708333590440880370101051870699003905294293568766684281077960101855232 : ℤ) ^ 2 := by norm_num
  rw [h, sqfInt_mul_sq (by norm_num), sqfIntBase318_266_133]
theorem disc318_266_64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592 : (quadDisc (sqfInt (64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592 : ℤ))).natAbs = 133 := by
  rw [sqfInt318_266_64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592]; norm_num [quadDisc]

theorem notQuartic318_266_266 (l : ℕ) : ¬ quarticArith l (266 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt318_266_266] at h <;> norm_num at h
theorem notQuartic318_266_1064 (l : ℕ) : ¬ quarticArith l (1064 : ℤ) := by
  rintro ⟨t, -, h | h⟩ <;> rw [sqfInt318_266_1064] at h <;> norm_num at h

theorem fact318_266_1 : (1 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem mult318_266_1 : multiplicity 2 (1 : ℕ) = 0 := by
  rw [← Nat.factorization_def 1 Nat.prime_two]; exact fact318_266_1
theorem fact318_266_2 : (2 : ℕ).factorization 2 = 1 := by
  rw [show (2 : ℕ) = 2 ^ 1 * 1 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two]
theorem mult318_266_2 : multiplicity 2 (2 : ℕ) = 1 := by
  rw [← Nat.factorization_def 2 Nat.prime_two]; exact fact318_266_2
theorem fact318_266_4 : (4 : ℕ).factorization 2 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 * 1 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two]
theorem mult318_266_4 : multiplicity 2 (4 : ℕ) = 2 := by
  rw [← Nat.factorization_def 4 Nat.prime_two]; exact fact318_266_4
theorem fact318_266_7 : (7 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem mult318_266_7 : multiplicity 2 (7 : ℕ) = 0 := by
  rw [← Nat.factorization_def 7 Nat.prime_two]; exact fact318_266_7
theorem fact318_266_14 : (14 : ℕ).factorization 2 = 1 := by
  rw [show (14 : ℕ) = 2 ^ 1 * 7 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]
theorem mult318_266_14 : multiplicity 2 (14 : ℕ) = 1 := by
  rw [← Nat.factorization_def 14 Nat.prime_two]; exact fact318_266_14
theorem fact318_266_19 : (19 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem mult318_266_19 : multiplicity 2 (19 : ℕ) = 0 := by
  rw [← Nat.factorization_def 19 Nat.prime_two]; exact fact318_266_19
theorem fact318_266_28 : (28 : ℕ).factorization 2 = 2 := by
  rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 7) by norm_num)]
theorem mult318_266_28 : multiplicity 2 (28 : ℕ) = 2 := by
  rw [← Nat.factorization_def 28 Nat.prime_two]; exact fact318_266_28
theorem fact318_266_38 : (38 : ℕ).factorization 2 = 1 := by
  rw [show (38 : ℕ) = 2 ^ 1 * 19 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]
theorem mult318_266_38 : multiplicity 2 (38 : ℕ) = 1 := by
  rw [← Nat.factorization_def 38 Nat.prime_two]; exact fact318_266_38
theorem fact318_266_76 : (76 : ℕ).factorization 2 = 2 := by
  rw [show (76 : ℕ) = 2 ^ 2 * 19 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 19) by norm_num)]
theorem mult318_266_76 : multiplicity 2 (76 : ℕ) = 2 := by
  rw [← Nat.factorization_def 76 Nat.prime_two]; exact fact318_266_76
theorem fact318_266_133 : (133 : ℕ).factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
theorem mult318_266_133 : multiplicity 2 (133 : ℕ) = 0 := by
  rw [← Nat.factorization_def 133 Nat.prime_two]; exact fact318_266_133
theorem fact318_266_266 : (266 : ℕ).factorization 2 = 1 := by
  rw [show (266 : ℕ) = 2 ^ 1 * 133 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 133) by norm_num)]
theorem mult318_266_266 : multiplicity 2 (266 : ℕ) = 1 := by
  rw [← Nat.factorization_def 266 Nat.prime_two]; exact fact318_266_266
theorem fact318_266_532 : (532 : ℕ).factorization 2 = 2 := by
  rw [show (532 : ℕ) = 2 ^ 2 * 133 by norm_num,
    Nat.factorization_mul (by positivity) (by norm_num), Nat.factorization_pow]
  simp [Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd (show ¬ (2 ∣ 133) by norm_num)]
theorem mult318_266_532 : multiplicity 2 (532 : ℕ) = 2 := by
  rw [← Nat.factorization_def 532 Nat.prime_two]; exact fact318_266_532

theorem oddPart318_266_1 : oddPartN 1 = 1 := by
  unfold oddPartN; rw [fact318_266_1]; norm_num
theorem oddPart318_266_2 : oddPartN 2 = 1 := by
  unfold oddPartN; rw [fact318_266_2]; norm_num
theorem oddPart318_266_7 : oddPartN 7 = 7 := by
  unfold oddPartN; rw [fact318_266_7]; norm_num
theorem oddPart318_266_14 : oddPartN 14 = 7 := by
  unfold oddPartN; rw [fact318_266_14]; norm_num
theorem oddPart318_266_19 : oddPartN 19 = 19 := by
  unfold oddPartN; rw [fact318_266_19]; norm_num
theorem oddPart318_266_38 : oddPartN 38 = 19 := by
  unfold oddPartN; rw [fact318_266_38]; norm_num
theorem oddPart318_266_133 : oddPartN 133 = 133 := by
  unfold oddPartN; rw [fact318_266_133]; norm_num
theorem oddPart318_266_266 : oddPartN 266 = 133 := by
  unfold oddPartN; rw [fact318_266_266]; norm_num
set_option maxRecDepth 8192 in
theorem totient318_266_2 : (2 : ℕ).totient = 1 := by decide
set_option maxRecDepth 8192 in
theorem totient318_266_4 : (4 : ℕ).totient = 2 := by decide
set_option maxRecDepth 8192 in
theorem totient318_266_14 : (14 : ℕ).totient = 6 := by decide
set_option maxRecDepth 8192 in
theorem totient318_266_28 : (28 : ℕ).totient = 12 := by decide
set_option maxRecDepth 8192 in
theorem totient318_266_38 : (38 : ℕ).totient = 18 := by decide
set_option maxRecDepth 8192 in
theorem totient318_266_76 : (76 : ℕ).totient = 36 := by decide
set_option maxRecDepth 8192 in
theorem totient318_266_266 : (266 : ℕ).totient = 108 := by decide
set_option maxRecDepth 8192 in
theorem totient318_266_532 : (532 : ℕ).totient = 216 := by decide

theorem d2arith318_266_1_1 : d2arith 1 1 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_1, mult318_266_2, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_1_1 : arithC (266) 1 1 = 1 / 2 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_1_1, oddPart318_266_1, oddPart318_266_1, totient318_266_2]
theorem d2arith318_266_1_2 : d2arith 1 2 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_2, mult318_266_4, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_1_2 : arithC (266) 1 2 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_1_2, oddPart318_266_2, oddPart318_266_1, totient318_266_4]
theorem d2arith318_266_1_7 : d2arith 1 7 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_7, mult318_266_14, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_1_7 : arithC (266) 1 7 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_1_7, oddPart318_266_7, oddPart318_266_1, totient318_266_14]
theorem d2arith318_266_1_14 : d2arith 1 14 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_14, mult318_266_28, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_1_14 : arithC (266) 1 14 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_1_14, oddPart318_266_14, oddPart318_266_1, totient318_266_28]
theorem d2arith318_266_1_19 : d2arith 1 19 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_19, mult318_266_38, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_1_19 : arithC (266) 1 19 = 1 / 684 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_1_19, oddPart318_266_19, oddPart318_266_1, totient318_266_38]
theorem d2arith318_266_1_38 : d2arith 1 38 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_38, mult318_266_76, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_1_38 : arithC (266) 1 38 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_1_38, oddPart318_266_38, oddPart318_266_1, totient318_266_76]
theorem d2arith318_266_1_133 : d2arith 1 133 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_133, mult318_266_266, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_1_133 : arithC (266) 1 133 = 1 / 28728 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_1_133, oddPart318_266_133, oddPart318_266_1, totient318_266_266]
theorem d2arith318_266_1_266 : d2arith 1 266 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_1_266 : arithC (266) 1 266 = 1 / 114912 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_1_266, oddPart318_266_266, oddPart318_266_1, totient318_266_532]
theorem d2arith318_266_2_1 : d2arith 2 1 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_532, disc318_266_532, disc318_266_neg_1064, disc318_266_1064, mult318_266_2, mult318_266_4, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_2_1 : arithC (266) 2 1 = 1 / 8 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_2_1, oddPart318_266_2, oddPart318_266_1, totient318_266_4]
theorem d2arith318_266_2_2 : d2arith 2 2 (266) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_532, disc318_266_532, disc318_266_neg_1064, disc318_266_1064, mult318_266_2, mult318_266_4, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_2_2 : arithC (266) 2 2 = 1 / 16 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_2_2, oddPart318_266_2, oddPart318_266_2, totient318_266_4]
theorem d2arith318_266_2_7 : d2arith 2 7 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_34048, disc318_266_34048, mult318_266_14, mult318_266_28, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_2_7 : arithC (266) 2 7 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_2_7, oddPart318_266_14, oddPart318_266_1, totient318_266_28]
theorem d2arith318_266_2_14 : d2arith 2 14 (266) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_34048, disc318_266_34048, mult318_266_14, mult318_266_28, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_2_14 : arithC (266) 2 14 = 1 / 672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_2_14, oddPart318_266_14, oddPart318_266_2, totient318_266_28]
theorem d2arith318_266_2_19 : d2arith 2 19 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_139460608, disc318_266_139460608, mult318_266_38, mult318_266_76, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_2_19 : arithC (266) 2 19 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_2_19, oddPart318_266_38, oddPart318_266_1, totient318_266_76]
theorem d2arith318_266_2_38 : d2arith 2 38 (266) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_139460608, disc318_266_139460608, mult318_266_38, mult318_266_76, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_2_38 : arithC (266) 2 38 = 1 / 5472 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_2_38, oddPart318_266_38, oddPart318_266_2, totient318_266_76]
theorem d2arith318_266_2_133 : d2arith 2 133 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_2896483507231028201000244658459211015913472, disc318_266_2896483507231028201000244658459211015913472, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_2_133 : arithC (266) 2 133 = 1 / 57456 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_2_133, oddPart318_266_266, oddPart318_266_1, totient318_266_532]
theorem d2arith318_266_2_266 : d2arith 2 266 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_2896483507231028201000244658459211015913472, disc318_266_2896483507231028201000244658459211015913472, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_2_266 : arithC (266) 2 266 = 1 / 114912 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_2_266, oddPart318_266_266, oddPart318_266_2, totient318_266_532]
theorem d2arith318_266_7_1 : d2arith 7 1 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_7, mult318_266_14, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_7_1 : arithC (266) 7 1 = 1 / 84 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_7_1, oddPart318_266_7, oddPart318_266_1, totient318_266_14]
theorem d2arith318_266_7_2 : d2arith 7 2 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_14, mult318_266_28, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_7_2 : arithC (266) 7 2 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_7_2, oddPart318_266_14, oddPart318_266_1, totient318_266_28]
theorem d2arith318_266_7_7 : d2arith 7 7 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_7, mult318_266_14, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_7_7 : arithC (266) 7 7 = 1 / 588 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_7_7, oddPart318_266_7, oddPart318_266_7, totient318_266_14]
theorem d2arith318_266_7_14 : d2arith 7 14 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_14, mult318_266_28, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_7_14 : arithC (266) 7 14 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_7_14, oddPart318_266_14, oddPart318_266_7, totient318_266_28]
theorem d2arith318_266_7_19 : d2arith 7 19 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_133, mult318_266_266, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_7_19 : arithC (266) 7 19 = 1 / 28728 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_7_19, oddPart318_266_133, oddPart318_266_1, totient318_266_266]
theorem d2arith318_266_7_38 : d2arith 7 38 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_7_38 : arithC (266) 7 38 = 1 / 114912 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_7_38, oddPart318_266_266, oddPart318_266_1, totient318_266_532]
theorem d2arith318_266_7_133 : d2arith 7 133 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_133, mult318_266_266, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_7_133 : arithC (266) 7 133 = 1 / 201096 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_7_133, oddPart318_266_133, oddPart318_266_7, totient318_266_266]
theorem d2arith318_266_7_266 : d2arith 7 266 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_7_266 : arithC (266) 7 266 = 1 / 804384 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_7_266, oddPart318_266_266, oddPart318_266_7, totient318_266_532]
theorem d2arith318_266_14_1 : d2arith 14 1 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_94226152134563456, disc318_266_94226152134563456, disc318_266_neg_188452304269126912, disc318_266_188452304269126912, mult318_266_14, mult318_266_28, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_14_1 : arithC (266) 14 1 = 1 / 336 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_14_1, oddPart318_266_14, oddPart318_266_1, totient318_266_28]
theorem d2arith318_266_14_2 : d2arith 14 2 (266) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_188452304269126912, disc318_266_188452304269126912, mult318_266_14, mult318_266_28, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_14_2 : arithC (266) 14 2 = 1 / 672 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_14_2, oddPart318_266_14, oddPart318_266_2, totient318_266_28]
theorem d2arith318_266_14_7 : d2arith 14 7 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_532, disc318_266_532, disc318_266_neg_1064, disc318_266_1064, mult318_266_14, mult318_266_28, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_14_7 : arithC (266) 14 7 = 1 / 2352 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_14_7, oddPart318_266_14, oddPart318_266_7, totient318_266_28]
theorem d2arith318_266_14_14 : d2arith 14 14 (266) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_532, disc318_266_532, disc318_266_neg_1064, disc318_266_1064, mult318_266_14, mult318_266_28, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_14_14 : arithC (266) 14 14 = 1 / 4704 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_14_14, oddPart318_266_14, oddPart318_266_14, totient318_266_28]
theorem d2arith318_266_14_19 : d2arith 14 19 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_94226152134563456, disc318_266_94226152134563456, disc318_266_neg_49401640850326005219328, disc318_266_49401640850326005219328, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_14_19 : arithC (266) 14 19 = 1 / 57456 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_14_19, oddPart318_266_266, oddPart318_266_1, totient318_266_532]
theorem d2arith318_266_14_38 : d2arith 14 38 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_49401640850326005219328, disc318_266_49401640850326005219328, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_14_38 : arithC (266) 14 38 = 1 / 114912 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_14_38, oddPart318_266_266, oddPart318_266_2, totient318_266_532]
theorem d2arith318_266_14_133 : d2arith 14 133 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_139460608, disc318_266_139460608, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_14_133 : arithC (266) 14 133 = 1 / 402192 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_14_133, oddPart318_266_266, oddPart318_266_7, totient318_266_532]
theorem d2arith318_266_14_266 : d2arith 14 266 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_139460608, disc318_266_139460608, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_14_266 : arithC (266) 14 266 = 1 / 804384 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_14_266, oddPart318_266_266, oddPart318_266_14, totient318_266_532]
theorem d2arith318_266_19_1 : d2arith 19 1 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_19, mult318_266_38, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_19_1 : arithC (266) 19 1 = 1 / 684 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_19_1, oddPart318_266_19, oddPart318_266_1, totient318_266_38]
theorem d2arith318_266_19_2 : d2arith 19 2 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_38, mult318_266_76, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_19_2 : arithC (266) 19 2 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_19_2, oddPart318_266_38, oddPart318_266_1, totient318_266_76]
theorem d2arith318_266_19_7 : d2arith 19 7 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_133, mult318_266_266, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_19_7 : arithC (266) 19 7 = 1 / 28728 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_19_7, oddPart318_266_133, oddPart318_266_1, totient318_266_266]
theorem d2arith318_266_19_14 : d2arith 19 14 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_19_14 : arithC (266) 19 14 = 1 / 114912 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_19_14, oddPart318_266_266, oddPart318_266_1, totient318_266_532]
theorem d2arith318_266_19_19 : d2arith 19 19 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_19, mult318_266_38, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_19_19 : arithC (266) 19 19 = 1 / 12996 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_19_19, oddPart318_266_19, oddPart318_266_19, totient318_266_38]
theorem d2arith318_266_19_38 : d2arith 19 38 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_38, mult318_266_76, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_19_38 : arithC (266) 19 38 = 1 / 51984 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_19_38, oddPart318_266_38, oddPart318_266_19, totient318_266_76]
theorem d2arith318_266_19_133 : d2arith 19 133 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_133, mult318_266_266, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_19_133 : arithC (266) 19 133 = 1 / 545832 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_19_133, oddPart318_266_133, oddPart318_266_19, totient318_266_266]
theorem d2arith318_266_19_266 : d2arith 19 266 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_19_266 : arithC (266) 19 266 = 1 / 2183328 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_19_266, oddPart318_266_266, oddPart318_266_19, totient318_266_532]
theorem d2arith318_266_38_1 : d2arith 38 1 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_11823637220585080101130704773304865991424475136, disc318_266_11823637220585080101130704773304865991424475136, disc318_266_neg_23647274441170160202261409546609731982848950272, disc318_266_23647274441170160202261409546609731982848950272, mult318_266_38, mult318_266_76, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_38_1 : arithC (266) 38 1 = 1 / 2736 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_38_1, oddPart318_266_38, oddPart318_266_1, totient318_266_76]
theorem d2arith318_266_38_2 : d2arith 38 2 (266) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_23647274441170160202261409546609731982848950272, disc318_266_23647274441170160202261409546609731982848950272, mult318_266_38, mult318_266_76, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_38_2 : arithC (266) 38 2 = 1 / 5472 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_38_2, oddPart318_266_38, oddPart318_266_2, totient318_266_76]
theorem d2arith318_266_38_7 : d2arith 38 7 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_11823637220585080101130704773304865991424475136, disc318_266_11823637220585080101130704773304865991424475136, disc318_266_neg_1513425564234890252944730210983022846902332817408, disc318_266_1513425564234890252944730210983022846902332817408, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_38_7 : arithC (266) 38 7 = 1 / 57456 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_38_7, oddPart318_266_266, oddPart318_266_1, totient318_266_532]
theorem d2arith318_266_38_14 : d2arith 38 14 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_1513425564234890252944730210983022846902332817408, disc318_266_1513425564234890252944730210983022846902332817408, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_38_14 : arithC (266) 38 14 = 1 / 114912 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_38_14, oddPart318_266_266, oddPart318_266_2, totient318_266_532]
theorem d2arith318_266_38_19 : d2arith 38 19 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_532, disc318_266_532, disc318_266_neg_1064, disc318_266_1064, mult318_266_38, mult318_266_76, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_38_19 : arithC (266) 38 19 = 1 / 51984 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_38_19, oddPart318_266_38, oddPart318_266_19, totient318_266_76]
theorem d2arith318_266_38_38 : d2arith 38 38 (266) = 8 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_532, disc318_266_532, disc318_266_neg_1064, disc318_266_1064, mult318_266_38, mult318_266_76, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_38_38 : arithC (266) 38 38 = 1 / 103968 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_38_38, oddPart318_266_38, oddPart318_266_38, totient318_266_76]
theorem d2arith318_266_38_133 : d2arith 38 133 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_34048, disc318_266_34048, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_38_133 : arithC (266) 38 133 = 1 / 1091664 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_38_133, oddPart318_266_266, oddPart318_266_19, totient318_266_532]
theorem d2arith318_266_38_266 : d2arith 38 266 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_34048, disc318_266_34048, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_38_266 : arithC (266) 38 266 = 1 / 2183328 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_38_266, oddPart318_266_266, oddPart318_266_38, totient318_266_532]
theorem d2arith318_266_133_1 : d2arith 133 1 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_133, mult318_266_266, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_133_1 : arithC (266) 133 1 = 1 / 28728 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_133_1, oddPart318_266_133, oddPart318_266_1, totient318_266_266]
theorem d2arith318_266_133_2 : d2arith 133 2 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_133_2 : arithC (266) 133 2 = 1 / 114912 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_133_2, oddPart318_266_266, oddPart318_266_1, totient318_266_532]
theorem d2arith318_266_133_7 : d2arith 133 7 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_133, mult318_266_266, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_133_7 : arithC (266) 133 7 = 1 / 201096 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_133_7, oddPart318_266_133, oddPart318_266_7, totient318_266_266]
theorem d2arith318_266_133_14 : d2arith 133 14 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_133_14 : arithC (266) 133 14 = 1 / 804384 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_133_14, oddPart318_266_266, oddPart318_266_7, totient318_266_532]
theorem d2arith318_266_133_19 : d2arith 133 19 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_133, mult318_266_266, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_133_19 : arithC (266) 133 19 = 1 / 545832 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_133_19, oddPart318_266_133, oddPart318_266_19, totient318_266_266]
theorem d2arith318_266_133_38 : d2arith 133 38 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_133_38 : arithC (266) 133 38 = 1 / 2183328 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_133_38, oddPart318_266_266, oddPart318_266_19, totient318_266_532]
theorem d2arith318_266_133_133 : d2arith 133 133 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_133, mult318_266_266, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_133_133 : arithC (266) 133 133 = 1 / 3820824 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_133_133, oddPart318_266_133, oddPart318_266_133, totient318_266_266]
theorem d2arith318_266_133_266 : d2arith 133 266 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_133_266 : arithC (266) 133 266 = 1 / 15283296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_133_266, oddPart318_266_266, oddPart318_266_133, totient318_266_532]
theorem d2arith318_266_266_1 : d2arith 266 1 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296, disc318_266_32304101929192666538294894669461743184605247541362715001788702365345279854285441522078700453601282322442394892286919620889991541943665336450009046724946915062669940110991728834154354617014195005022449138748613597233898641533794971817659906587571439533982037217077596617850139420444395597990015154566699594532837231003959296, disc318_266_neg_64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592, disc318_266_64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_266_1 : arithC (266) 266 1 = 1 / 57456 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_266_1, oddPart318_266_266, oddPart318_266_1, totient318_266_532]
theorem d2arith318_266_266_2 : d2arith 266 2 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592, disc318_266_64608203858385333076589789338923486369210495082725430003577404730690559708570883044157400907202564644884789784573839241779983083887330672900018093449893830125339880221983457668308709234028390010044898277497227194467797283067589943635319813175142879067964074434155193235700278840888791195980030309133399189065674462007918592, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_266_2 : arithC (266) 266 2 = 1 / 114912 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_266_2, oddPart318_266_266, oddPart318_266_2, totient318_266_532]
theorem d2arith318_266_266_7 : d2arith 266 7 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_11823637220585080101130704773304865991424475136, disc318_266_11823637220585080101130704773304865991424475136, disc318_266_neg_23647274441170160202261409546609731982848950272, disc318_266_23647274441170160202261409546609731982848950272, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_266_7 : arithC (266) 266 7 = 1 / 402192 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_266_7, oddPart318_266_266, oddPart318_266_7, totient318_266_532]
theorem d2arith318_266_266_14 : d2arith 266 14 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_23647274441170160202261409546609731982848950272, disc318_266_23647274441170160202261409546609731982848950272, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_266_14 : arithC (266) 266 14 = 1 / 804384 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_266_14, oddPart318_266_266, oddPart318_266_14, totient318_266_532]
theorem d2arith318_266_266_19 : d2arith 266 19 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_94226152134563456, disc318_266_94226152134563456, disc318_266_neg_188452304269126912, disc318_266_188452304269126912, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_266_19 : arithC (266) 266 19 = 1 / 1091664 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_266_19, oddPart318_266_266, oddPart318_266_19, totient318_266_532]
theorem d2arith318_266_266_38 : d2arith 266 38 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_1064, disc318_266_1064, disc318_266_neg_188452304269126912, disc318_266_188452304269126912, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_266_38 : arithC (266) 266 38 = 1 / 2183328 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_266_38, oddPart318_266_266, oddPart318_266_38, totient318_266_532]
theorem d2arith318_266_266_133 : d2arith 266 133 (266) = 2 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_532, disc318_266_532, disc318_266_neg_1064, disc318_266_1064, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_266_133 : arithC (266) 266 133 = 1 / 7641648 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_266_133, oddPart318_266_266, oddPart318_266_133, totient318_266_532]
theorem d2arith318_266_266_266 : d2arith 266 266 (266) = 4 := by
  simp only [d2arith, d2SecondArith]
  norm_num [disc318_266_neg_266, disc318_266_266, disc318_266_neg_532, disc318_266_532, disc318_266_neg_1064, disc318_266_1064, mult318_266_266, mult318_266_532, notQuartic318_266_266, notQuartic318_266_1064, Nat.odd_iff, Nat.even_iff]
theorem arithC318_266_266_266 : arithC (266) 266 266 = 1 / 15283296 := by
  rw [arithC_apply_of_ne_zero (by norm_num) (by norm_num)]
  norm_num [d2arith318_266_266_266, oddPart318_266_266, oddPart318_266_266, totient318_266_532]

theorem deltaSumOver318_266_base : deltaSumOver (266) {2, 7, 19} = 1134653 / 3820824 := by
  have hpow : ({2, 7, 19} : Finset ℕ).powerset = {∅, {2}, {7}, {19}, {2, 7}, {2, 19}, {7, 19}, {2, 7, 19}} := by decide
  unfold deltaSumOver
  rw [hpow]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  repeat rw [Finset.prod_insert (by decide)]
  repeat rw [Finset.prod_singleton]
  repeat rw [Finset.card_insert_of_notMem (by decide)]
  simp only [Finset.card_singleton, Finset.card_empty]
  norm_num [arithC318_266_1_1, arithC318_266_1_2, arithC318_266_1_7, arithC318_266_1_14, arithC318_266_1_19, arithC318_266_1_38, arithC318_266_1_133, arithC318_266_1_266, arithC318_266_2_1, arithC318_266_2_2, arithC318_266_2_7, arithC318_266_2_14, arithC318_266_2_19, arithC318_266_2_38, arithC318_266_2_133, arithC318_266_2_266, arithC318_266_7_1, arithC318_266_7_2, arithC318_266_7_7, arithC318_266_7_14, arithC318_266_7_19, arithC318_266_7_38, arithC318_266_7_133, arithC318_266_7_266, arithC318_266_14_1, arithC318_266_14_2, arithC318_266_14_7, arithC318_266_14_14, arithC318_266_14_19, arithC318_266_14_38, arithC318_266_14_133, arithC318_266_14_266, arithC318_266_19_1, arithC318_266_19_2, arithC318_266_19_7, arithC318_266_19_14, arithC318_266_19_19, arithC318_266_19_38, arithC318_266_19_133, arithC318_266_19_266, arithC318_266_38_1, arithC318_266_38_2, arithC318_266_38_7, arithC318_266_38_14, arithC318_266_38_19, arithC318_266_38_38, arithC318_266_38_133, arithC318_266_38_266, arithC318_266_133_1, arithC318_266_133_2, arithC318_266_133_7, arithC318_266_133_14, arithC318_266_133_19, arithC318_266_133_38, arithC318_266_133_133, arithC318_266_133_266, arithC318_266_266_1, arithC318_266_266_2, arithC318_266_266_7, arithC318_266_266_14, arithC318_266_266_19, arithC318_266_266_38, arithC318_266_266_133, arithC318_266_266_266]

theorem deltaSumOver318_266_primeSetUpTo_pos : 0 < deltaSumOver (266 : ℤ) (primeSetUpTo 266) := by
  have hsub : ({2, 7, 19} : Finset ℕ) ⊆ primeSetUpTo 266 := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
    · simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hunion : primeSetUpTo 266 = {2, 7, 19} ∪ (primeSetUpTo 266 \ {2, 7, 19}) := (Finset.union_sdiff_of_subset hsub).symm
  rw [hunion, deltaSumOver_union_prod Finset.disjoint_sdiff ?_ ?_ ?_]
  · refine mul_pos ?_ (Finset.prod_pos ?_)
    · rw [deltaSumOver318_266_base]; norm_num
    · intro q hq
      have hqP : q ∈ primeSetUpTo 266 := (Finset.mem_sdiff.mp hq).1
      have hqT : q ∉ ({2, 7, 19} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
      simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
      have hq2 : q ≠ 2 := by
        intro h; rw [h] at hqT; simp at hqT
      exact (localFactor_spec hqP.2 hq2).2.2
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num
  · intro q hq
    have hqP : q ∈ primeSetUpTo 266 := (Finset.mem_sdiff.mp hq).1
    have hqT : q ∉ ({2, 7, 19} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
    simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
    have hq2 : q ≠ 2 := by
      intro h; rw [h] at hqT; simp at hqT
    exact ⟨hqP.2, hq2⟩
  · intro q hq
    have hqP : q ∈ primeSetUpTo 266 := (Finset.mem_sdiff.mp hq).1
    have hqT : q ∉ ({2, 7, 19} : Finset ℕ) := (Finset.mem_sdiff.mp hq).2
    simp only [primeSetUpTo, Finset.mem_filter, Finset.mem_Icc] at hqP
    have hqprime : q.Prime := hqP.2
    have hq2 : q ≠ 2 := by
      intro h; rw [h] at hqT; simp at hqT
    have hk318 : (266 : ℤ) ≠ 0 := by norm_num
    have hqk : ¬ q ∣ 266 := by
      intro hd
      have hd2 : q ∣ 2 * 7 * 19 := by rwa [show (266 : ℕ) = 2 * 7 * 19 by norm_num] at hd
      rcases hqprime.dvd_mul.mp hd2 with h | h
      ·
        rcases hqprime.dvd_mul.mp h with h | h
        ·
          have hq : q = 2 := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h
          exact hqT (by simp [hq])
        ·
          have hq : q = 7 := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h
          exact hqT (by simp [hq])
      ·
        have hq : q = 19 := (Nat.prime_dvd_prime_iff_eq hqprime (by norm_num)).mp h
        exact hqT (by simp [hq])
    intro m n hm hn h1 h2
    exact d2InvAtPrime_of_not_dvd (m := m) (n := n) hk318 hqprime hq2 hqk hm hn h1 h2

theorem deltaBasePosFour_twohundredsixtysix : DeltaBasePosFour (266 : ℤ) := by
  refine ⟨266, by norm_num, ?_⟩
  exact deltaSumOver318_266_primeSetUpTo_pos

set_option linter.style.haveILetI false in
theorem padicValRat318_266_19 : padicValRat 19 (266 : ℚ) = 1 := by
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  have hu : padicValRat 19 (14 : ℚ) = 0 := by
    have h : (14 : ℚ) = ((14 : ℕ) : ℚ) := by norm_num
    rw [h, padicValRat.of_nat, Nat.cast_eq_zero]
    exact multiplicity_eq_zero_of_not_dvd (a := 19) (b := 14) (by norm_num)
  have hw : padicValRat 19 (19 : ℚ) = 1 := padicValRat.self (by norm_num)
  rw [show (266 : ℚ) = 19 * 14 by norm_num,
    padicValRat.mul (p := 19) (by norm_num) (by norm_num), hw, hu]
  norm_num
theorem hrOne318_266 : HrOne (266 : ℤ) := ⟨19, by norm_num, by norm_num, by norm_num, padicValRat318_266_19⟩
theorem hrAll_twohundredsixtysix : HrAll (266 : ℤ) := HrAll_of_HrOne hrOne318_266

theorem sectorSplitHypFour_twohundredsixtysix : SectorSplitHypFour (266 : ℤ) :=
  sectorSplitHypFour_of_hrAll_deltaBasePosFour_uncond (by norm_num) hrAll_twohundredsixtysix deltaBasePosFour_twohundredsixtysix

end ProofGen.Erdos479
