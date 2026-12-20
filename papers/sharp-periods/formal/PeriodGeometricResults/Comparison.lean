module

public import PeriodAnalyticComparison
public import PeriodAnalyticDR
public import PeriodCochains
public import PeriodDerivedImage
public import PeriodFilteredAction
public import PeriodFiniteHodge
public import PeriodHodge
public import PeriodHodgeArcs
public import PeriodHodgeBundles
public import PeriodHodgeComparison
public import PeriodHodgeCoordinates
public import PeriodHodgeCurves
public import PeriodHodgeDecomposition
public import PeriodHodgeFlags
public import PeriodHodgeRoots
public import PeriodHodgeSheaf
public import PeriodHodgeSystem
public import PeriodHodgeWeights
public import PeriodMixedComparison
public import PeriodMixedEquivalence
public import PeriodMixedFlags
public import PeriodMixedGlobal
public import PeriodMixedInverseImage
public import PeriodMixedStalks
public import PeriodMixedStrictness
public import PeriodPerverseMorphisms
public import PeriodPoincare
public import PeriodRationalHodge

@[expose] public section

/-! # The analytic de Rham complex and comparison of mixed Hodge data -/

namespace SharpPeriods.GeometricResults

structure Comparison : Prop where
  analyticComparison : AnalyticComparison.Claims
  analyticDR : AnalyticDR.Claims
  cochains : Cochains.Claims
  derivedImage : DerivedImage.Claims
  filteredAction : FilteredAction.Claims
  finiteHodge : FiniteHodge.Claims
  hodge : Hodge.Claims
  hodgeArcs : HodgeArcs.Claims
  hodgeBundles : HodgeBundles.Claims
  hodgeCoordinates : HodgeCoordinates.Claims
  hodgeCurves : HodgeCurves.Claims
  hodgeDecomposition : Hodge.Decomposition.Claims
  hodgeFlags : HodgeFlags.Claims
  hodgeRoots : HodgeRoots.Claims
  hodgeWeights : HodgeWeights.Claims
  mixedComparison : MixedComparison.Claims
  mixedEquivalence : MixedEquivalence.Claims
  mixedFlags : MixedFlags.Claims
  mixedGlobal : MixedGlobal.Claims
  mixedInverseImage : MixedInverseImage.Claims
  mixedStalks : MixedStalks.Claims
  mixedStrictness : MixedStrictness.Claims
  perverseMorphisms : PerverseMorphisms.Claims
  rationalHodge : RationalHodge.Claims

theorem comparison : Comparison where
  analyticComparison := AnalyticComparison.verified
  analyticDR := AnalyticDR.verified
  cochains := Cochains.verified
  derivedImage := DerivedImage.verified
  filteredAction := FilteredAction.verified
  finiteHodge := FiniteHodge.verified
  hodge := Hodge.verified
  hodgeArcs := HodgeArcs.verified
  hodgeBundles := HodgeBundles.verified
  hodgeCoordinates := HodgeCoordinates.verified
  hodgeCurves := HodgeCurves.verified
  hodgeDecomposition := Hodge.Decomposition.verified
  hodgeFlags := HodgeFlags.verified
  hodgeRoots := HodgeRoots.verified
  hodgeWeights := HodgeWeights.verified
  mixedComparison := MixedComparison.verified
  mixedEquivalence := MixedEquivalence.verified
  mixedFlags := MixedFlags.verified
  mixedGlobal := MixedGlobal.verified
  mixedInverseImage := MixedInverseImage.verified
  mixedStalks := MixedStalks.verified
  mixedStrictness := MixedStrictness.verified
  perverseMorphisms := PerverseMorphisms.verified
  rationalHodge := RationalHodge.verified

end SharpPeriods.GeometricResults
