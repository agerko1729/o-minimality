module

public import PeriodBettiModel
public import PeriodCompactHodge
public import PeriodCompactLimits
public import PeriodCompactMotion
public import PeriodCompactRows
public import PeriodConstantGrades
public import PeriodGraphProduct
public import PeriodIntrinsicFibers
public import PeriodIsotrivialCurves
public import PeriodLogarithmicFlags
public import PeriodLogarithmicLimit
public import PeriodLogarithmicRows
public import PeriodMarkedAdmissibility
public import PeriodMarkedDisc
public import PeriodMarkedLattice
public import PeriodMarkedLimit
public import PeriodMarkedLine
public import PeriodMarkedMotion
public import PeriodMarkedScheme
public import PeriodMarkedVariation
public import PeriodMarkedWeights
public import PeriodOrderedMarks
public import PeriodPathCocycles
public import PeriodPathHomology
public import PeriodPathIntegral
public import PeriodProjectiveMotion
public import PeriodProperPrimitives
public import PeriodPuncturePeriods
public import PeriodRegularSections
public import PeriodRelativePotential
public import PeriodSplitSymmetry
public import PeriodSymmetricFamilies
public import PeriodTateVariation
public import PeriodWeightRetractions

@[expose] public section

/-!
# Marked geometry
-/

namespace SharpPeriods.SaitoResults

structure MarkedGeometry : Prop where
  bettiModel : BettiModel.Claims
  compactHodge : CompactHodge.Claims
  compactLimits : CompactLimits.Claims
  compactMotion : CompactMotion.Claims
  compactRows : CompactRows.Claims
  constantGrades : ConstantGrades.Claims
  graphProduct : GraphProduct.Claims
  intrinsicFibers : IntrinsicFibers.Claims
  isotrivialCurves : IsotrivialCurves.Claims
  logarithmicFlags : LogarithmicFlags.Claims
  logarithmicLimit : LogarithmicLimit.Claims
  logarithmicRows : LogarithmicRows.Claims
  markedAdmissibility : MarkedAdmissibility.Claims
  markedDisc : MarkedDisc.Claims
  markedLattice : MarkedLattice.Claims
  markedLimit : MarkedLimit.Claims
  markedLine : MarkedLine.Claims
  markedMotion : MarkedMotion.Claims
  markedScheme : MarkedScheme.Claims
  markedVariation : MarkedVariation.Claims
  markedWeights : MarkedWeights.Claims
  orderedMarks : OrderedMarks.Claims
  pathCocycles : PathCocycles.Claims
  pathHomology : PathHomology.Claims
  pathIntegral : PathIntegral.Claims
  projectiveMotion : ProjectiveMotion.Claims
  properPrimitives : ProperPrimitives.Claims
  puncturePeriods : PuncturePeriods.Claims
  regularSections : RegularSections.Claims
  relativePotential : RelativePotential.Claims
  splitSymmetry : SplitSymmetry.Claims
  symmetricFamilies : SymmetricFamilies.Claims
  tateVariation : TateVariation.Claims
  weightRetractions : WeightRetractions.Claims

theorem markedGeometry : MarkedGeometry where
  bettiModel := BettiModel.verified
  compactHodge := CompactHodge.verified
  compactLimits := CompactLimits.verified
  compactMotion := CompactMotion.verified
  compactRows := CompactRows.verified
  constantGrades := ConstantGrades.verified
  graphProduct := GraphProduct.verified
  intrinsicFibers := IntrinsicFibers.verified
  isotrivialCurves := IsotrivialCurves.verified
  logarithmicFlags := LogarithmicFlags.verified
  logarithmicLimit := LogarithmicLimit.verified
  logarithmicRows := LogarithmicRows.verified
  markedAdmissibility := MarkedAdmissibility.verified
  markedDisc := MarkedDisc.verified
  markedLattice := MarkedLattice.verified
  markedLimit := MarkedLimit.verified
  markedLine := MarkedLine.verified
  markedMotion := MarkedMotion.verified
  markedScheme := MarkedScheme.verified
  markedVariation := MarkedVariation.verified
  markedWeights := MarkedWeights.verified
  orderedMarks := OrderedMarks.verified
  pathCocycles := PathCocycles.verified
  pathHomology := PathHomology.verified
  pathIntegral := PathIntegral.verified
  projectiveMotion := ProjectiveMotion.verified
  properPrimitives := ProperPrimitives.verified
  puncturePeriods := PuncturePeriods.verified
  regularSections := RegularSections.verified
  relativePotential := RelativePotential.verified
  splitSymmetry := SplitSymmetry.verified
  symmetricFamilies := SymmetricFamilies.verified
  tateVariation := TateVariation.verified
  weightRetractions := WeightRetractions.verified

end SharpPeriods.SaitoResults
