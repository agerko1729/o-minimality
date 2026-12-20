module

public import PeriodAffineArithmetic
public import PeriodApparentArcs
public import PeriodApparentComplement
public import PeriodApparentDivisor
public import PeriodApparentFrames
public import PeriodApparentLattice
public import PeriodApparentLink
public import PeriodApparentMeromorphic
public import PeriodApparentPeriods
public import PeriodArithmeticComparison
public import PeriodArithmeticOpen
public import PeriodArithmeticPullback
public import PeriodCurveComparison
public import PeriodCurveTest
public import PeriodDiagramKatz
public import PeriodIntegralModels
public import PeriodIntegralTraits
public import PeriodRationalEtale
public import PeriodRationalFunctions
public import PeriodRationalMorphism
public import PeriodRationalSections
public import PeriodRationalTransport
public import PeriodVeryGeneral
public import PeriodWeylExtension
public import PeriodWeylKatz
public import PeriodWeylLocalization

@[expose] public section

/-! # Algebraicity, regular singularities and local monodromy -/

namespace SharpPeriods.GeometricResults

structure Arithmetic : Prop where
  affineArithmetic : AffineArithmetic.Claims
  apparentArcs : ApparentArcs.Claims
  apparentComplement : ApparentComplement.Claims
  apparentDivisor : ApparentDivisor.Claims
  apparentFrames : ApparentFrames.Claims
  apparentLattice : ApparentLattice.Claims
  apparentLink : ApparentLink.Claims
  apparentMeromorphic : ApparentMeromorphic.Claims
  apparentPeriods : ApparentPeriods.Claims
  arithmeticComparison : ArithmeticComparison.Claims
  arithmeticOpen : ArithmeticOpen.Claims
  arithmeticPullback : ArithmeticPullback.Claims
  curveComparison : CurveComparison.Claims
  curveTest : CurveTest.Claims
  diagramKatz : DiagramKatz.Claims
  integralModels : IntegralModels.Claims
  integralTraits : IntegralTraits.Claims
  rationalEtale : RationalEtale.Claims
  rationalFunctions : RationalFunctions.Claims
  rationalMorphism : RationalMorphism.Claims
  rationalSections : RationalSections.Claims
  rationalTransport : RationalTransport.Claims
  veryGeneral : VeryGeneral.Claims
  weylExtension : WeylExtension.Claims
  weylKatz : WeylKatz.Claims
  weylLocalization : WeylLocalization.Claims

theorem arithmetic : Arithmetic where
  affineArithmetic := AffineArithmetic.verified
  apparentArcs := ApparentArcs.verified
  apparentComplement := ApparentComplement.verified
  apparentDivisor := ApparentDivisor.verified
  apparentFrames := ApparentFrames.verified
  apparentLattice := ApparentLattice.verified
  apparentLink := ApparentLink.verified
  apparentMeromorphic := ApparentMeromorphic.verified
  apparentPeriods := ApparentPeriods.verified
  arithmeticComparison := ArithmeticComparison.verified
  arithmeticOpen := ArithmeticOpen.verified
  arithmeticPullback := ArithmeticPullback.verified
  curveComparison := CurveComparison.verified
  curveTest := CurveTest.verified
  diagramKatz := DiagramKatz.verified
  integralModels := IntegralModels.verified
  integralTraits := IntegralTraits.verified
  rationalEtale := RationalEtale.verified
  rationalFunctions := RationalFunctions.verified
  rationalMorphism := RationalMorphism.verified
  rationalSections := RationalSections.verified
  rationalTransport := RationalTransport.verified
  veryGeneral := VeryGeneral.verified
  weylExtension := WeylExtension.verified
  weylKatz := WeylKatz.verified
  weylLocalization := WeylLocalization.verified

end SharpPeriods.GeometricResults
