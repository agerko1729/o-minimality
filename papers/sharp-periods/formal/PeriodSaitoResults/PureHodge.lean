module

public import PeriodPureActions
public import PeriodPureAnalytic
public import PeriodPureCharts
public import PeriodPureCompact
public import PeriodPureCone
public import PeriodPureCoordinates
public import PeriodPureCup
public import PeriodPureCurve
public import PeriodPureDegeneration
public import PeriodPureDiamond
public import PeriodPureDisk
public import PeriodPureDouble
public import PeriodPureDuo
public import PeriodPureExact
public import PeriodPureExtension
public import PeriodPureForms
public import PeriodPureGerms
public import PeriodPureGraded
public import PeriodPureHigher
public import PeriodPureInclusions
public import PeriodPureLaurent
public import PeriodPureLocal
public import PeriodPureLocalCurves
public import PeriodPureLogarithm
public import PeriodPureOne
public import PeriodPurePeriods
public import PeriodPurePointed
public import PeriodPurePolar
public import PeriodPurePole
public import PeriodPurePositive
public import PeriodPurePotential
public import PeriodPureReality
public import PeriodPureRelative
public import PeriodPureResidueLift
public import PeriodPureResidues
public import PeriodPureSpan
public import PeriodPureTangent
public import PeriodPureTate
public import PeriodPureThirdKind
public import PeriodPureTransfer
public import PeriodPureTwoRows
public import PeriodPureUniqueness

@[expose] public section

/-!
# Pure Hodge
-/

namespace SharpPeriods.SaitoResults

structure PureHodge : Prop where
  pureActions : PureActions.Claims
  pureAnalytic : PureAnalytic.Claims
  pureCharts : PureCharts.Claims
  pureCompact : PureCompact.Claims
  pureCone : PureCone.Claims
  pureCoordinates : PureCoordinates.Claims
  pureCup : PureCup.Claims
  pureCurve : PureCurve.Claims
  pureDegeneration : PureDegeneration.Claims
  pureDiamond : PureDiamond.Claims
  pureDisk : PureDisk.Claims
  pureDouble : PureDouble.Claims
  pureDuo : PureDuo.Claims
  pureExact : PureExact.Claims
  pureExtension : PureExtension.Claims
  pureForms : PureForms.Claims
  pureGerms : PureGerms.Claims
  pureGraded : PureGraded.Claims
  pureHigher : PureHigher.Claims
  pureInclusions : PureInclusions.Claims
  pureLaurent : PureLaurent.Claims
  pureLocal : PureLocal.Claims
  pureLocalCurves : PureLocalCurves.Claims
  pureLogarithm : PureLogarithm.Claims
  pureOne : PureOne.Claims
  purePeriods : PurePeriods.Claims
  purePointed : PurePointed.Claims
  purePolar : PurePolar.Claims
  purePole : PurePole.Claims
  purePositive : PurePositive.Claims
  purePotential : PurePotential.Claims
  pureReality : PureReality.Claims
  pureRelative : PureRelative.Claims
  pureResidueLift : PureResidueLift.Claims
  pureResidues : PureResidues.Claims
  pureSpan : PureSpan.Claims
  pureTangent : PureTangent.Claims
  pureTate : PureTate.Claims
  pureThirdKind : PureThirdKind.Claims
  pureTransfer : PureTransfer.Claims
  pureTwoRows : PureTwoRows.Claims
  pureUniqueness : PureUniqueness.Claims

theorem pureHodge : PureHodge where
  pureActions := PureActions.verified
  pureAnalytic := PureAnalytic.verified
  pureCharts := PureCharts.verified
  pureCompact := PureCompact.verified
  pureCone := PureCone.verified
  pureCoordinates := PureCoordinates.verified
  pureCup := PureCup.verified
  pureCurve := PureCurve.verified
  pureDegeneration := PureDegeneration.verified
  pureDiamond := PureDiamond.verified
  pureDisk := PureDisk.verified
  pureDouble := PureDouble.verified
  pureDuo := PureDuo.verified
  pureExact := PureExact.verified
  pureExtension := PureExtension.verified
  pureForms := PureForms.verified
  pureGerms := PureGerms.verified
  pureGraded := PureGraded.verified
  pureHigher := PureHigher.verified
  pureInclusions := PureInclusions.verified
  pureLaurent := PureLaurent.verified
  pureLocal := PureLocal.verified
  pureLocalCurves := PureLocalCurves.verified
  pureLogarithm := PureLogarithm.verified
  pureOne := PureOne.verified
  purePeriods := PurePeriods.verified
  purePointed := PurePointed.verified
  purePolar := PurePolar.verified
  purePole := PurePole.verified
  purePositive := PurePositive.verified
  purePotential := PurePotential.verified
  pureReality := PureReality.verified
  pureRelative := PureRelative.verified
  pureResidueLift := PureResidueLift.verified
  pureResidues := PureResidues.verified
  pureSpan := PureSpan.verified
  pureTangent := PureTangent.verified
  pureTate := PureTate.verified
  pureThirdKind := PureThirdKind.verified
  pureTransfer := PureTransfer.verified
  pureTwoRows := PureTwoRows.verified
  pureUniqueness := PureUniqueness.verified

end SharpPeriods.SaitoResults
