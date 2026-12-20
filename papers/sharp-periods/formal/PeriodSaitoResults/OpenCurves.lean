module

public import PeriodPureCompactPair
public import PeriodPureComplement
public import PeriodPureConstantGrades
public import PeriodPureDualBoundary
public import PeriodPureDualFlags
public import PeriodPureDualKernel
public import PeriodPureDualRows
public import PeriodPureEndpoint
public import PeriodPureExcised
public import PeriodPureFamilies
public import PeriodPureFibers
public import PeriodPureGraphBundle
public import PeriodPureGraphCurves
public import PeriodPureGraphDescent
public import PeriodPureHyperHodge
public import PeriodPureHyperScheme
public import PeriodPureHyperelliptic
public import PeriodPureIsotopy
public import PeriodPureLink
public import PeriodPureLinkDual
public import PeriodPureLinkEndpoint
public import PeriodPureLinkHodge
public import PeriodPureLinkIntegral
public import PeriodPureLinkMotion
public import PeriodPureMarks
public import PeriodPureMeridian
public import PeriodPureMoving
public import PeriodPureOpen
public import PeriodPureOpenVariation
public import PeriodPurePairLattice
public import PeriodPurePairs
public import PeriodPurePunctured
public import PeriodPureRotation
public import PeriodPureSubcover
public import PeriodPureTravel
public import PeriodPureUnordered
public import PeriodPureUnorderedStrata

@[expose] public section

/-!
# Open curves
-/

namespace SharpPeriods.SaitoResults

structure OpenCurves : Prop where
  pureCompactPair : PureCompactPair.Claims
  pureComplement : PureComplement.Claims
  pureConstantGrades : PureConstantGrades.Claims
  pureDualBoundary : PureDualBoundary.Claims
  pureDualFlags : PureDualFlags.Claims
  pureDualKernel : PureDualKernel.Claims
  pureDualRows : PureDualRows.Claims
  pureEndpoint : PureEndpoint.Claims
  pureExcised : PureExcised.Claims
  pureFamilies : PureFamilies.Claims
  pureFibers : PureFibers.Claims
  pureGraphBundle : PureGraphBundle.Claims
  pureGraphCurves : PureGraphCurves.Claims
  pureGraphDescent : PureGraphDescent.Claims
  pureHyperHodge : PureHyperHodge.Claims
  pureHyperScheme : PureHyperScheme.Claims
  pureHyperelliptic : PureHyperelliptic.Claims
  pureIsotopy : PureIsotopy.Claims
  pureLink : PureLink.Claims
  pureLinkDual : PureLinkDual.Claims
  pureLinkEndpoint : PureLinkEndpoint.Claims
  pureLinkHodge : PureLinkHodge.Claims
  pureLinkIntegral : PureLinkIntegral.Claims
  pureLinkMotion : PureLinkMotion.Claims
  pureMarks : PureMarks.Claims
  pureMeridian : PureMeridian.Claims
  pureMoving : PureMoving.Claims
  pureOpen : PureOpen.Claims
  pureOpenVariation : PureOpenVariation.Claims
  purePairLattice : PurePairLattice.Claims
  purePairs : PurePairs.Claims
  purePunctured : PurePunctured.Claims
  pureRotation : PureRotation.Claims
  pureSubcover : PureSubcover.Claims
  pureTravel : PureTravel.Claims
  pureUnordered : PureUnordered.Claims
  pureUnorderedStrata : PureUnorderedStrata.Claims

theorem openCurves : OpenCurves where
  pureCompactPair := PureCompactPair.verified
  pureComplement := PureComplement.verified
  pureConstantGrades := PureConstantGrades.verified
  pureDualBoundary := PureDualBoundary.verified
  pureDualFlags := PureDualFlags.verified
  pureDualKernel := PureDualKernel.verified
  pureDualRows := PureDualRows.verified
  pureEndpoint := PureEndpoint.verified
  pureExcised := PureExcised.verified
  pureFamilies := PureFamilies.verified
  pureFibers := PureFibers.verified
  pureGraphBundle := PureGraphBundle.verified
  pureGraphCurves := PureGraphCurves.verified
  pureGraphDescent := PureGraphDescent.verified
  pureHyperHodge := PureHyperHodge.verified
  pureHyperScheme := PureHyperScheme.verified
  pureHyperelliptic := PureHyperelliptic.verified
  pureIsotopy := PureIsotopy.verified
  pureLink := PureLink.verified
  pureLinkDual := PureLinkDual.verified
  pureLinkEndpoint := PureLinkEndpoint.verified
  pureLinkHodge := PureLinkHodge.verified
  pureLinkIntegral := PureLinkIntegral.verified
  pureLinkMotion := PureLinkMotion.verified
  pureMarks := PureMarks.verified
  pureMeridian := PureMeridian.verified
  pureMoving := PureMoving.verified
  pureOpen := PureOpen.verified
  pureOpenVariation := PureOpenVariation.verified
  purePairLattice := PurePairLattice.verified
  purePairs := PurePairs.verified
  purePunctured := PurePunctured.verified
  pureRotation := PureRotation.verified
  pureSubcover := PureSubcover.verified
  pureTravel := PureTravel.verified
  pureUnordered := PureUnordered.verified
  pureUnorderedStrata := PureUnorderedStrata.verified

end SharpPeriods.SaitoResults
