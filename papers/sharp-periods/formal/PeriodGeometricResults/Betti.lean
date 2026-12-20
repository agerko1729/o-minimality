module

public import PeriodDiagramCover
public import PeriodDiagramStack
public import PeriodDiscrete
public import PeriodGenericSmooth
public import PeriodHypercover
public import PeriodRelativeBetti
public import PeriodRelativeBettiAtlas
public import PeriodRelativeBettiBaseChange
public import PeriodRelativeBettiCoefficients
public import PeriodRelativeBettiComplex
public import PeriodRelativeBettiCone
public import PeriodRelativeBettiDegrees
public import PeriodRelativeBettiDescent
public import PeriodRelativeBettiDisc
public import PeriodRelativeBettiExact
public import PeriodRelativeBettiGeometric
public import PeriodRelativeBettiHyper
public import PeriodRelativeBettiImage
public import PeriodRelativeBettiLadder
public import PeriodRelativeBettiLocal
public import PeriodRelativeBettiLocalSystem
public import PeriodRelativeBettiMonodromy
public import PeriodRelativeBettiMotion
public import PeriodRelativeBettiNerve
public import PeriodRelativeBettiPerverse
public import PeriodRelativeBettiRational
public import PeriodRelativeBettiResolve
public import PeriodRelativeBettiScalar
public import PeriodRelativeBettiSingle
public import PeriodRelativeBettiStack
public import PeriodRelativeBettiStrata
public import PeriodRelativeBettiSubmersion
public import PeriodRelativeBettiTravel
public import PeriodRelativeBettiZero
public import PeriodSmoothCover
public import PeriodSmoothDescent
public import PeriodTube
public import PeriodTubeDivision
public import PeriodTubular

@[expose] public section

/-! # Relative direct images, their coefficients and stratified descent -/

namespace SharpPeriods.GeometricResults

structure Betti : Prop where
  diagramCover : DiagramCover.Claims
  diagramStack : DiagramStack.Claims
  discrete : Discrete.Claims
  genericSmooth : GenericSmooth.Claims
  hypercover : Hypercover.Claims
  relativeBetti : RelativeBetti.Claims
  relativeBettiAtlas : Hyperdescent.Pair.Atlas.Claims
  relativeBettiBaseChange : RelativeBetti.BaseChange.Claims
  relativeBettiCoefficients : RelativeBetti.Coefficients.Claims
  relativeBettiDegrees : RelativeBetti.Degrees.Claims
  relativeBettiDescent : RelativeBetti.Descent.Claims
  relativeBettiDisc : RelativeBetti.DiscMonodromy.Claims
  relativeBettiExact : RelativeBetti.LongExact.Claims
  relativeBettiGeometric : RelativeBetti.Geometric.Claims
  relativeBettiHyper : Hyperdescent.Coskeleton.Claims
  relativeBettiImage : RelativeBetti.Image.Claims
  relativeBettiLocal : RelativeBetti.Local.Claims
  relativeBettiLocalSystem : RelativeBetti.LocalSystem.Claims
  relativeBettiMonodromy : RelativeBetti.Monodromy.Claims
  relativeBettiPerverse : RelativeBetti.Perverse.Claims
  relativeBettiRational : RelativeBetti.Rational.Claims
  relativeBettiResolve : Hyperdescent.Pair.Claims
  relativeBettiScalar : RelativeBetti.Scalar.Claims
  relativeBettiSingle : Hyperdescent.Single.Claims
  relativeBettiStack : Hyperdescent.Stack.Claims
  relativeBettiStrata : RelativeBetti.Strata.Claims
  relativeBettiSubmersion : Hyperdescent.Submersion.Claims
  relativeBettiTravel : Hyperdescent.Pair.Travel.Claims
  relativeBettiZero : RelativeBetti.Zero.Claims
  smoothCover : SmoothCover.Claims
  smoothDescent : SmoothDescent.Claims
  tube : Tube.Claims
  tubeDivision : TubeDivision.Claims
  tubular : Tubular.Claims

theorem betti : Betti where
  diagramCover := DiagramCover.verified
  diagramStack := DiagramStack.verified
  discrete := Discrete.verified
  genericSmooth := GenericSmooth.verified
  hypercover := Hypercover.verified
  relativeBetti := RelativeBetti.verified
  relativeBettiAtlas := Hyperdescent.Pair.Atlas.verified
  relativeBettiBaseChange := RelativeBetti.BaseChange.verified
  relativeBettiCoefficients := RelativeBetti.Coefficients.verified
  relativeBettiDegrees := RelativeBetti.Degrees.verified
  relativeBettiDescent := RelativeBetti.Descent.verified
  relativeBettiDisc := RelativeBetti.DiscMonodromy.verified
  relativeBettiExact := RelativeBetti.LongExact.verified
  relativeBettiGeometric := RelativeBetti.Geometric.verified
  relativeBettiHyper := Hyperdescent.Coskeleton.verified
  relativeBettiImage := RelativeBetti.Image.verified
  relativeBettiLocal := RelativeBetti.Local.verified
  relativeBettiLocalSystem := RelativeBetti.LocalSystem.verified
  relativeBettiMonodromy := RelativeBetti.Monodromy.verified
  relativeBettiPerverse := RelativeBetti.Perverse.verified
  relativeBettiRational := RelativeBetti.Rational.verified
  relativeBettiResolve := Hyperdescent.Pair.verified
  relativeBettiScalar := RelativeBetti.Scalar.verified
  relativeBettiSingle := Hyperdescent.Single.verified
  relativeBettiStack := Hyperdescent.Stack.verified
  relativeBettiStrata := RelativeBetti.Strata.verified
  relativeBettiSubmersion := Hyperdescent.Submersion.verified
  relativeBettiTravel := Hyperdescent.Pair.Travel.verified
  relativeBettiZero := RelativeBetti.Zero.verified
  smoothCover := SmoothCover.verified
  smoothDescent := SmoothDescent.verified
  tube := Tube.verified
  tubeDivision := TubeDivision.verified
  tubular := Tubular.verified

end SharpPeriods.GeometricResults
