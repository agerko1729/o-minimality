module

public import PeriodSaitoResults.AlgebraicBoundary
public import PeriodSaitoResults.ComparisonMaps
public import PeriodSaitoResults.CurveGeometry
public import PeriodSaitoResults.CurveVariations
public import PeriodSaitoResults.DiscTests
public import PeriodSaitoResults.Limits
public import PeriodSaitoResults.MarkedGeometry
public import PeriodSaitoResults.MixedComparison
public import PeriodSaitoResults.MixedStructures
public import PeriodSaitoResults.OpenCurves
public import PeriodSaitoResults.ProjectiveGeometry
public import PeriodSaitoResults.PureHodge

@[expose] public section

/-!
# Mixed comparison and boundary results for Paper 5
-/

namespace SharpPeriods.SaitoResults

structure Claims : Prop where
  algebraicBoundary : AlgebraicBoundary
  comparisonMaps : ComparisonMaps
  curveGeometry : CurveGeometry
  curveVariations : CurveVariations
  discTests : DiscTests
  limits : Limits
  markedGeometry : MarkedGeometry
  mixedComparison : MixedComparison
  mixedStructures : MixedStructures
  openCurves : OpenCurves
  projectiveGeometry : ProjectiveGeometry
  pureHodge : PureHodge

theorem verified : Claims where
  algebraicBoundary := algebraicBoundary
  comparisonMaps := comparisonMaps
  curveGeometry := curveGeometry
  curveVariations := curveVariations
  discTests := discTests
  limits := limits
  markedGeometry := markedGeometry
  mixedComparison := mixedComparison
  mixedStructures := mixedStructures
  openCurves := openCurves
  projectiveGeometry := projectiveGeometry
  pureHodge := pureHodge

end SharpPeriods.SaitoResults
