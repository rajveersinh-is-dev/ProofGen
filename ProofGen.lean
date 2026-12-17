-- ## Shared Utilities
import ProofGen.Basic

-- ## WOWII Conjecture 84 (tree(G) >= 2 * rad(G) / delta(G))
import ProofGen.Conjecture84
import ProofGen.Conjecture84Lemmas
import ProofGen.Conjecture84Cases
import ProofGen.Conjecture84Rad2
import ProofGen.Conjecture84Rad3
import ProofGen.Conjecture84Rad4
import ProofGen.Conjecture84Rad4Ecc5
import ProofGen.Conjecture84Ecc2rMinus3
import ProofGen.Conjecture84Ecc2rMinus4Core
import ProofGen.Conjecture84Rad5Ecc6LemmaM
import ProofGen.Conjecture84Rad4Ecc4Core
import ProofGen.Conjecture84Rad4Ecc4LemmaM
import ProofGen.Conjecture84Rad4Ecc4CaseA3
import ProofGen.Conjecture84Rad4Ecc4CaseA1
import ProofGen.Conjecture84Rad4Ecc4CaseBranchBad
import ProofGen.Conjecture84Rad4Ecc4CaseBranch
import ProofGen.Conjecture84Rad4Ecc4
import ProofGen.Conjecture84CoreHelpers
import ProofGen.Conjecture84Trees
import ProofGen.Conjecture84DiamBound
import ProofGen.Conjecture84General
import ProofGen.Conjecture84TreeBound
import ProofGen.Conjecture84CutVertex
import ProofGen.Conjecture84Main

-- ## WOWII Conjecture 199 (tree(G) - 2 <= kappa(G) -> Hamiltonian path)
import ProofGen.Conjecture199

/-!
# ProofGen — Multi-Problem Formal Verification Root

Root import barrel for all machine-verified theorems in `ProofGen`.
Each problem lives under its own namespace/module group (e.g., `ProofGen/Conjecture84*`
or `ProofGen/<Problem>/...`) and is imported here so `lake build` verifies the
`ProofGen` library modules with zero `sorry`s; standalone verification suites in
`Tests/` and `findings/` are run separately.
-/
