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
import ProofGen.Conjecture84Main

-- ## WOWII Conjecture 199 (tree(G) - 2 <= kappa(G) -> Hamiltonian path)
import ProofGen.Conjecture199

-- ## Erdős Problem 479 (infinitude of {n >= 1 : 2^n == k (mod n)})
import ProofGen.Erdos479.Statement
import ProofGen.Erdos479.PrimeAdjoining
import ProofGen.Erdos479.LocalObstructions
import ProofGen.Erdos479.SpecialCases
import ProofGen.Erdos479.NegTwoPow
import ProofGen.Erdos479.StructuralTheorems
import ProofGen.Erdos479.BoundedSupport
import ProofGen.Erdos479.MultiPrime
import ProofGen.Erdos479.Recurrences
import ProofGen.Erdos479.TwoPrimeStructure
import ProofGen.Erdos479.MultiPrimeExtensions
import ProofGen.Erdos479.StructuralBarriers
import ProofGen.Erdos479.ClosingReductions
import ProofGen.Erdos479.WeakenedReductions
import ProofGen.Erdos479.CyclotomicObstructions
import ProofGen.Erdos479.SubclassClassification
import ProofGen.Erdos479.ReductionAudit
import ProofGen.Erdos479.OrderLiftingAndShift
import ProofGen.Erdos479.TransferAndMultiplicity
import ProofGen.Erdos479.Phase6LiftingDichotomy
import ProofGen.Erdos479.Phase6PrimePowerGap
import ProofGen.Erdos479.Phase6MonomialAndAlignment
import ProofGen.Erdos479.BridgeLiftingTransfer
import ProofGen.Erdos479.TrackFAnalyticDynamics
import ProofGen.Erdos479.Phase7UnboundedLiftAndTrackE
import ProofGen.Erdos479.Phase7PrimePowerGap
import ProofGen.Erdos479.Phase7MonomialAndAlignment
import ProofGen.Erdos479.Phase8TransferGraph
import ProofGen.Erdos479.Phase8SeedAndObstructions
import ProofGen.Erdos479.Phase9ReciprocalOrders
import ProofGen.Erdos479.Phase9ReciprocalCycles
import ProofGen.Erdos479.Phase9PrimePairConstruction
import ProofGen.Erdos479.Phase9DirectSeed
import ProofGen.Erdos479.Phase9TransferExtensions
import ProofGen.Erdos479.Phase9Obstructions
import ProofGen.Erdos479.ProgrammeE
import ProofGen.Erdos479.Phase10ReciprocalNetworks
import ProofGen.Erdos479.Phase10StructuralAndObstructions
import ProofGen.Erdos479.Phase11DivisorSpectrum
import ProofGen.Erdos479.Phase12SupplyEquivalence
import ProofGen.Erdos479.Phase13FactorizedTarget
import ProofGen.Erdos479.Phase14CoherentPool
import ProofGen.Erdos479.Phase15OddSupply
import ProofGen.Erdos479.Phase15NestedTower
import ProofGen.Erdos479.Phase15HDBridge
import ProofGen.Erdos479.Phase16OddInfinitude
import ProofGen.Erdos479.Phase16HDBridgeTwo
import ProofGen.Erdos479.Phase19ABC
import ProofGen.Erdos479.Phase20AbcBridge
import ProofGen.Erdos479.Phase21ErrorBridge
import ProofGen.Erdos479.Phase21Base2Bang
import ProofGen.Erdos479.Phase22SignedEquid
import ProofGen.Erdos479.Phase23HTAD
import ProofGen.Erdos479.Phase24AvgChar
import ProofGen.Erdos479.Phase25MV
import ProofGen.Erdos479.Phase26LSQ
import ProofGen.Erdos479.Phase27BM
import ProofGen.Erdos479.Phase28BMResp
import ProofGen.Erdos479.Phase29QSide
import ProofGen.Erdos479.Phase30Split
import ProofGen.Erdos479.Phase31Dyadic
import ProofGen.Erdos479.Phase32TopBlock
import ProofGen.Erdos479.Phase33Adjoin
import ProofGen.Erdos479.Phase34TopChar
import ProofGen.Erdos479.Phase35TopT1
import ProofGen.Erdos479.Phase36Comp
import ProofGen.Erdos479.Phase37Sharp
import ProofGen.Erdos479.Phase38DivEquid
import ProofGen.Erdos479.Phase39Density
import ProofGen.Erdos479.Phase40Sector
import ProofGen.Erdos479.Phase41UB
import ProofGen.Erdos479.Phase42LargeTail
import ProofGen.Erdos479.Phase43Split
import ProofGen.Erdos479.Phase44SplitDensity
import ProofGen.Erdos479.Phase45Isolation
import ProofGen.Erdos479.Phase46Euler
import ProofGen.Erdos479.Phase47Seeds
import ProofGen.Erdos479.Phase47LargeSeeds
import ProofGen.Erdos479.Phase48Seeds
import ProofGen.Erdos479.Phase49Adjoin
import ProofGen.Erdos479.Phase50Adjoin
import ProofGen.Erdos479.Phase51Factor
import ProofGen.Erdos479.Phase52Adjoin
import ProofGen.Erdos479.Phase53LocalFactor
import ProofGen.Erdos479.Phase55Kummer
import ProofGen.Erdos479.Phase56LemmaR
import ProofGen.Erdos479.Phase57Conductor
import ProofGen.Erdos479.Phase58Split
import ProofGen.Erdos479.Phase59Cyclotomic
import ProofGen.Erdos479.Phase60Assembly
import ProofGen.Erdos479.Phase61Degree
import ProofGen.Erdos479.Phase62Injectivity
import ProofGen.Erdos479.Phase63Pairing
import ProofGen.Erdos479.Phase64Descent
import ProofGen.Erdos479.Phase65Assembly2
import ProofGen.Erdos479.Phase66OddEval
import ProofGen.Erdos479.Phase67OddProduct
import ProofGen.Erdos479.Phase68OddStep
import ProofGen.Erdos479.Phase69OddProduct
import ProofGen.Erdos479.Phase70TwoPart
import ProofGen.Erdos479.Phase71SquareTests
import ProofGen.Erdos479.Phase72Quartic
import ProofGen.Erdos479.Phase73ArithComplete
import ProofGen.Erdos479.Phase74SectorDensity
import ProofGen.Erdos479.Phase75Delta
import ProofGen.Erdos479.Phase76Capstone
import ProofGen.Erdos479.Phase77WienerIkehara
import ProofGen.Erdos479.Phase78Nonvanishing
import ProofGen.Erdos479.Phase79Continuation
import ProofGen.Erdos479.Phase80AvgUB
import ProofGen.Erdos479.Phase81GeneralMN
import ProofGen.Erdos479.Phase82MoreK
import ProofGen.Erdos479.Phase83TwoPartGeneral
import ProofGen.Erdos479.Phase84NegSq
import ProofGen.Erdos479.Phase85TwoPartAll
import ProofGen.Erdos479.Phase86LevelResiduals
import ProofGen.Erdos479.Phase88LatticeCount
import ProofGen.Erdos479.Phase89TubeBound
import ProofGen.Erdos479.Phase90IdealCounting
import ProofGen.Erdos479.Phase92SignedCapstone
import ProofGen.Erdos479.Phase93MoreHTAD
import ProofGen.Erdos479.Phase95SubfieldBridge
import ProofGen.Erdos479.Phase96Exceptions
import ProofGen.Erdos479.Phase97ExplicitConductor
import ProofGen.Erdos479.Phase98SplitUniform
import ProofGen.Erdos479.Phase99Implication
import ProofGen.Erdos479.Phase100MasterReduction
import ProofGen.Erdos479.Main

/-!
# ProofGen — Multi-Problem Formal Verification Root

Root import barrel for all machine-verified theorems in `ProofGen`.
Each problem lives under its own namespace/module group (e.g., `ProofGen/Conjecture84*`
or `ProofGen/<Problem>/...`) and is imported here so `lake build` verifies the
entire repository with zero `sorry`s and standard axioms only.
-/
