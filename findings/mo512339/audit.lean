import ProofGen.MO512339.Main

/-!
# Axiom Audit for ProofGen

Prints the foundational axioms depended upon by every principal definition and
theorem in the ProofGen formalization of partial results for MathOverflow
Question 512339.

Expected axioms: a subset of `{propext, Classical.choice, Quot.sound}`.
Strictly disallowed: `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`,
custom axioms.
-/

-- Defs.lean
#print axioms ProofGen.MO512339.two_mul_defect
#print axioms ProofGen.MO512339.defect_nonneg
#print axioms ProofGen.MO512339.defect_smul
#print axioms ProofGen.MO512339.defect_rev
#print axioms ProofGen.MO512339.defect_padRight
#print axioms ProofGen.MO512339.defect_eq_zero_iff
#print axioms ProofGen.MO512339.sum_conv
#print axioms ProofGen.MO512339.defect_le_sum_mul_sq
#print axioms ProofGen.MO512339.defect_eq_sum_mul_sq

-- UnfairReduction.lean
#print axioms ProofGen.MO512339.defect_eq_zero_iff_isBinaryMultiple
#print axioms ProofGen.MO512339.toPoly_conv
#print axioms ProofGen.MO512339.isBinary_of_isBinary_conv_left
#print axioms ProofGen.MO512339.unfair_zero_one_of_defect_ineq

-- AsymptoticUpperBound.lean
#print axioms ProofGen.MO512339.defect_asymTestVec
#print axioms ProofGen.MO512339.defect_asymTestVec_pos
#print axioms ProofGen.MO512339.defect_conv_asymTestVec_le
#print axioms ProofGen.MO512339.asymptotic_upper_bound
#print axioms ProofGen.MO512339.asymptotic_upper_bound_eventually

-- CaseN1.lean (Theorem 1)
#print axioms ProofGen.MO512339.muellerCubic_strictMono
#print axioms ProofGen.MO512339.muellerCubic_C1Star
#print axioms ProofGen.MO512339.eq_C1Star_of_muellerCubic_eq_zero
#print axioms ProofGen.MO512339.C1Star_bounds
#print axioms ProofGen.MO512339.case_n1_ineq
#print axioms ProofGen.MO512339.case_n1_sharp
#print axioms ProofGen.MO512339.case_n1_eight

-- CaseBinomial.lean (Theorem 2)
#print axioms ProofGen.MO512339.pointwise_regime1
#print axioms ProofGen.MO512339.pointwise_regime2
#print axioms ProofGen.MO512339.cyclic_fixed_mean_ineq
#print axioms ProofGen.MO512339.cyclic_binom_unit_ineq
#print axioms ProofGen.MO512339.cyclic_binom_ineq
#print axioms ProofGen.MO512339.defect_alternating
#print axioms ProofGen.MO512339.cyclic_binom_sharp
#print axioms ProofGen.MO512339.noncyclic_one_m_ineq

-- CaseN2.lean (Theorem 4)
#print axioms ProofGen.MO512339.unfair_deg2_of_defect_zero
#print axioms ProofGen.MO512339.case_n2_exists
