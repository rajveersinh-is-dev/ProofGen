module

public import ProofGen.Erdos479.Phase233XiChiEntireLog
public import ProofGen.Erdos479.Phase232StripL

/-!
# Phase 233b: the Xi-chi entire-log factorization, unconditional

`StripBoundL231` was proved in `Phase232StripL.lean`
(`stripBoundL231_proved232`), so the factorization
`Ξχ = exp(g)·P` of `Phase233XiChiEntireLog.lean`
(`xiChiEntireLogFactorization232_of_strip232`) holds unconditionally.
-/

@[expose] public section

namespace ProofGen.Erdos479

theorem xiChiEntireLogFactorization232_uncond233 :
    XiChiEntireLogFactorization232 :=
  xiChiEntireLogFactorization232_of_strip232 stripBoundL231_proved232

end ProofGen.Erdos479
