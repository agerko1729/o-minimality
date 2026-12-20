module

public import PeriodBoundaryBranches
public import PeriodBoundaryCartesian
public import PeriodBoundaryChartModel
public import PeriodBoundaryComponents
public import PeriodBoundaryCover
public import PeriodBoundaryCurveHodge
public import PeriodBoundaryCurveLimits
public import PeriodBoundaryCurveSystem
public import PeriodBoundaryCurves
public import PeriodBoundaryCyclic
public import PeriodBoundaryDeleting
public import PeriodBoundaryDensity
public import PeriodBoundaryDimension
public import PeriodBoundaryFamily
public import PeriodBoundaryFiberHodge
public import PeriodBoundaryFinite
public import PeriodBoundaryGeneric
public import PeriodBoundaryGenericSystem
public import PeriodBoundaryGeometricSystem
public import PeriodBoundaryIndex
public import PeriodBoundaryIsolated
public import PeriodBoundaryLefschetz
public import PeriodBoundaryLogarithms
public import PeriodBoundaryOff
public import PeriodBoundaryPinching
public import PeriodBoundaryPointBranches
public import PeriodBoundaryPointLocus
public import PeriodBoundaryPointSpread
public import PeriodBoundaryPoints
public import PeriodBoundaryRational
public import PeriodBoundaryRationalCurves
public import PeriodBoundaryRationalOpen
public import PeriodBoundaryRecognition
public import PeriodBoundarySpreadUnion
public import PeriodBoundarySpreading
public import PeriodBoundaryStrata
public import PeriodBoundaryTrace
public import PeriodBoundaryUnion

@[expose] public section

/-!
# Algebraic boundary
-/

namespace SharpPeriods.SaitoResults

structure AlgebraicBoundary : Prop where
  boundaryBranches : BoundaryBranches.Claims
  boundaryCartesian : BoundaryCartesian.Claims
  boundaryChartModel : BoundaryChartModel.Claims
  boundaryComponents : BoundaryComponents.Claims
  boundaryCover : BoundaryCover.Claims
  boundaryCurveHodge : BoundaryCurveHodge.Claims
  boundaryCurveLimits : BoundaryCurveLimits.Claims
  boundaryCurveSystem : BoundaryCurveSystem.Claims
  boundaryCurves : BoundaryCurves.Claims
  boundaryCyclic : BoundaryCyclic.Claims
  boundaryDeleting : BoundaryDeleting.Claims
  boundaryDensity : BoundaryDensity.Claims
  boundaryDimension : BoundaryDimension.Claims
  boundaryFamily : BoundaryFamily.Claims
  boundaryFiberHodge : BoundaryFiberHodge.Claims
  boundaryFinite : BoundaryFinite.Claims
  boundaryGeneric : BoundaryGeneric.Claims
  boundaryGenericSystem : BoundaryGenericSystem.Claims
  boundaryGeometricSystem : BoundaryGeometricSystem.Claims
  boundaryIndex : BoundaryIndex.Claims
  boundaryIsolated : BoundaryIsolated.Claims
  boundaryLefschetz : BoundaryLefschetz.Claims
  boundaryLogarithms : BoundaryLogarithms.Claims
  boundaryOff : BoundaryOff.Claims
  boundaryPinching : BoundaryPinching.Claims
  boundaryPointBranches : BoundaryPointBranches.Claims
  boundaryPointLocus : BoundaryPointLocus.Claims
  boundaryPointSpread : BoundaryPointSpread.Claims
  boundaryPoints : BoundaryPoints.Claims
  boundaryRational : BoundaryRational.Claims
  boundaryRationalCurves : BoundaryRationalCurves.Claims
  boundaryRationalOpen : BoundaryRationalOpen.Claims
  boundaryRecognition : BoundaryRecognition.Claims
  boundarySpreadUnion : BoundarySpreadUnion.Claims
  boundarySpreading : BoundarySpreading.Claims
  boundaryStrata : BoundaryStrata.Claims
  boundaryTrace : BoundaryTrace.Claims
  boundaryUnion : BoundaryUnion.Claims

theorem algebraicBoundary : AlgebraicBoundary where
  boundaryBranches := BoundaryBranches.verified
  boundaryCartesian := BoundaryCartesian.verified
  boundaryChartModel := BoundaryChartModel.verified
  boundaryComponents := BoundaryComponents.verified
  boundaryCover := BoundaryCover.verified
  boundaryCurveHodge := BoundaryCurveHodge.verified
  boundaryCurveLimits := BoundaryCurveLimits.verified
  boundaryCurveSystem := BoundaryCurveSystem.verified
  boundaryCurves := BoundaryCurves.verified
  boundaryCyclic := BoundaryCyclic.verified
  boundaryDeleting := BoundaryDeleting.verified
  boundaryDensity := BoundaryDensity.verified
  boundaryDimension := BoundaryDimension.verified
  boundaryFamily := BoundaryFamily.verified
  boundaryFiberHodge := BoundaryFiberHodge.verified
  boundaryFinite := BoundaryFinite.verified
  boundaryGeneric := BoundaryGeneric.verified
  boundaryGenericSystem := BoundaryGenericSystem.verified
  boundaryGeometricSystem := BoundaryGeometricSystem.verified
  boundaryIndex := BoundaryIndex.verified
  boundaryIsolated := BoundaryIsolated.verified
  boundaryLefschetz := BoundaryLefschetz.verified
  boundaryLogarithms := BoundaryLogarithms.verified
  boundaryOff := BoundaryOff.verified
  boundaryPinching := BoundaryPinching.verified
  boundaryPointBranches := BoundaryPointBranches.verified
  boundaryPointLocus := BoundaryPointLocus.verified
  boundaryPointSpread := BoundaryPointSpread.verified
  boundaryPoints := BoundaryPoints.verified
  boundaryRational := BoundaryRational.verified
  boundaryRationalCurves := BoundaryRationalCurves.verified
  boundaryRationalOpen := BoundaryRationalOpen.verified
  boundaryRecognition := BoundaryRecognition.verified
  boundarySpreadUnion := BoundarySpreadUnion.verified
  boundarySpreading := BoundarySpreading.verified
  boundaryStrata := BoundaryStrata.verified
  boundaryTrace := BoundaryTrace.verified
  boundaryUnion := BoundaryUnion.verified

end SharpPeriods.SaitoResults
