module

public import PeriodPureAdjunction
public import PeriodPureAll
public import PeriodPureAtlas
public import PeriodPureBirkhoff
public import PeriodPureBott
public import PeriodPureCech
public import PeriodPureDifferent
public import PeriodPureEmbedded
public import PeriodPureEuler
public import PeriodPureFermat
public import PeriodPureFiniteLine
public import PeriodPureIndex
public import PeriodPureIntrinsic
public import PeriodPureLogOrder
public import PeriodPureMonic
public import PeriodPureMonicProj
public import PeriodPureNormalization
public import PeriodPurePlane
public import PeriodPurePrincipal
public import PeriodPureProj
public import PeriodPureProjection
public import PeriodPureProjective
public import PeriodPureRamified
public import PeriodPureRank
public import PeriodPureRiemann
public import PeriodPureSerre
public import PeriodPureSurface
public import PeriodPureTrace
public import PeriodPureTwists
public import PeriodPureValuation

@[expose] public section

/-!
# Projective geometry
-/

namespace SharpPeriods.SaitoResults

structure ProjectiveGeometry : Prop where
  pureAdjunction : PureAdjunction.Claims
  pureAll : PureAll.Claims
  pureAtlas : PureAtlas.Claims
  pureBirkhoff : PureBirkhoff.Claims
  pureBott : PureBott.Claims
  pureCech : PureCech.Claims
  pureDifferent : PureDifferent.Claims
  pureEmbedded : PureEmbedded.Claims
  pureEuler : PureEuler.Claims
  pureFermat : PureFermat.Claims
  pureFiniteLine : PureFiniteLine.Claims
  pureIndex : PureIndex.Claims
  pureIntrinsic : PureIntrinsic.Claims
  pureLogOrder : PureLogOrder.Claims
  pureMonic : PureMonic.Claims
  pureMonicProj : PureMonicProj.Claims
  pureNormalization : PureNormalization.Claims
  purePlane : PurePlane.Claims
  purePrincipal : PurePrincipal.Claims
  pureProj : PureProj.Claims
  pureProjection : PureProjection.Claims
  pureProjective : PureProjective.Claims
  pureRamified : PureRamified.Claims
  pureRank : PureRank.Claims
  pureRiemann : PureRiemann.Claims
  pureSerre : PureSerre.Claims
  pureSurface : PureSurface.Claims
  pureTrace : PureTrace.Claims
  pureTwists : PureTwists.Claims
  pureValuation : PureValuation.Claims

theorem projectiveGeometry : ProjectiveGeometry where
  pureAdjunction := PureAdjunction.verified
  pureAll := PureAll.verified
  pureAtlas := PureAtlas.verified
  pureBirkhoff := PureBirkhoff.verified
  pureBott := PureBott.verified
  pureCech := PureCech.verified
  pureDifferent := PureDifferent.verified
  pureEmbedded := PureEmbedded.verified
  pureEuler := PureEuler.verified
  pureFermat := PureFermat.verified
  pureFiniteLine := PureFiniteLine.verified
  pureIndex := PureIndex.verified
  pureIntrinsic := PureIntrinsic.verified
  pureLogOrder := PureLogOrder.verified
  pureMonic := PureMonic.verified
  pureMonicProj := PureMonicProj.verified
  pureNormalization := PureNormalization.verified
  purePlane := PurePlane.verified
  purePrincipal := PurePrincipal.verified
  pureProj := PureProj.verified
  pureProjection := PureProjection.verified
  pureProjective := PureProjective.verified
  pureRamified := PureRamified.verified
  pureRank := PureRank.verified
  pureRiemann := PureRiemann.verified
  pureSerre := PureSerre.verified
  pureSurface := PureSurface.verified
  pureTrace := PureTrace.verified
  pureTwists := PureTwists.verified
  pureValuation := PureValuation.verified

end SharpPeriods.SaitoResults
