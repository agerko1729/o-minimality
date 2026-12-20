module

public import PeriodCurveAlgebraicity
public import PeriodCurveClosures
public import PeriodCurveComparisons
public import PeriodCurveDetection
public import PeriodCurveProducts
public import PeriodCurvePullbacks
public import PeriodCurveVariation
public import PeriodCurveWeights
public import PeriodFiltrationDegree
public import PeriodHodgeIncidence
public import PeriodMixedProducts
public import PeriodMixedSubobjects
public import PeriodSaitoCollections
public import PeriodSaitoCurve
public import PeriodSaitoDegree
public import PeriodSaitoDescent
public import PeriodSaitoDetection
public import PeriodSaitoDiagrams
public import PeriodSaitoDifferential
public import PeriodSaitoExact
public import PeriodSaitoInvariant
public import PeriodSaitoJoint
public import PeriodSaitoNearby
public import PeriodSaitoPolarizations
public import PeriodSaitoPreimages
public import PeriodSaitoPresentations
public import PeriodSaitoSplit
public import PeriodSaitoSubvariation
public import PeriodSaitoVanishing

@[expose] public section

/-!
# Mixed comparison
-/

namespace SharpPeriods.SaitoResults

structure MixedComparison : Prop where
  curveAlgebraicity : CurveAlgebraicity.Claims
  curveClosures : CurveClosures.Claims
  curveComparisons : CurveComparisons.Claims
  curveDetection : CurveDetection.Claims
  curveProducts : CurveProducts.Claims
  curvePullbacks : CurvePullbacks.Claims
  curveVariation : CurveVariation.Claims
  curveWeights : CurveWeights.Claims
  filtrationDegree : FiltrationDegree.Claims
  hodgeIncidence : HodgeIncidence.Claims
  mixedProducts : MixedProducts.Claims
  mixedSubobjects : MixedSubobjects.Claims
  saitoCollections : SaitoCollections.Claims
  saitoCurve : SaitoCurve.Claims
  saitoDegree : SaitoDegree.Claims
  saitoDescent : SaitoDescent.Claims
  saitoDetection : SaitoDetection.Claims
  saitoDiagrams : SaitoDiagrams.Claims
  saitoDifferential : SaitoDifferential.Claims
  saitoExact : SaitoExact.Claims
  saitoInvariant : SaitoInvariant.Claims
  saitoJoint : SaitoJoint.Claims
  saitoNearby : SaitoNearby.Claims
  saitoPolarizations : SaitoPolarizations.Claims
  saitoPreimages : SaitoPreimages.Claims
  saitoPresentations : SaitoPresentations.Claims
  saitoSplit : SaitoSplit.Claims
  saitoSubvariation : SaitoSubvariation.Claims
  saitoVanishing : SaitoVanishing.Claims

theorem mixedComparison : MixedComparison where
  curveAlgebraicity := CurveAlgebraicity.verified
  curveClosures := CurveClosures.verified
  curveComparisons := CurveComparisons.verified
  curveDetection := CurveDetection.verified
  curveProducts := CurveProducts.verified
  curvePullbacks := CurvePullbacks.verified
  curveVariation := CurveVariation.verified
  curveWeights := CurveWeights.verified
  filtrationDegree := FiltrationDegree.verified
  hodgeIncidence := HodgeIncidence.verified
  mixedProducts := MixedProducts.verified
  mixedSubobjects := MixedSubobjects.verified
  saitoCollections := SaitoCollections.verified
  saitoCurve := SaitoCurve.verified
  saitoDegree := SaitoDegree.verified
  saitoDescent := SaitoDescent.verified
  saitoDetection := SaitoDetection.verified
  saitoDiagrams := SaitoDiagrams.verified
  saitoDifferential := SaitoDifferential.verified
  saitoExact := SaitoExact.verified
  saitoInvariant := SaitoInvariant.verified
  saitoJoint := SaitoJoint.verified
  saitoNearby := SaitoNearby.verified
  saitoPolarizations := SaitoPolarizations.verified
  saitoPreimages := SaitoPreimages.verified
  saitoPresentations := SaitoPresentations.verified
  saitoSplit := SaitoSplit.verified
  saitoSubvariation := SaitoSubvariation.verified
  saitoVanishing := SaitoVanishing.verified

end SharpPeriods.SaitoResults
