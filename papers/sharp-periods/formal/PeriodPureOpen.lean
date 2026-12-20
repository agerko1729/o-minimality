module

public import PeriodPureOpen.Polarizations

@[expose] public section

/-! # The mixed Hodge structure of an arbitrary punctured projective curve -/

noncomputable section
open CategoryTheory Function Set
open scoped Topology Classical ComplexOrder
namespace SharpPeriods.PureOpen
open PureDisk PureCup PureMarks PureTate RationalHodge PureDegeneration
open PureLogarithm (flag)
open AlgebraicGeometry PureIntrinsic
open PureCharts (Algebraic SpaceOf)
open PureRiemann (Oriented full)
open RelativeBetti (HZ)
open scoped Schemes
variable (X:Schemes.Space) [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] PureIntrinsic.proper PureIntrinsic.regular PureIntrinsic.compact PureAtlas.smooth


omit [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] in
theorem compact_curve:CompactSpace (SpaceOf X):=PureIntrinsic.points X

omit [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom] in
theorem separated_curve:T2Space (SpaceOf X):=PureCharts.hausdorff (map X)

omit [AlgebraicGeometry.IsIntegral X.left] in
theorem finite_ambient:Module.Finite ℤ (HZ (P (SpaceOf X)) 1):=
  DeligneCech.finite (map X) (DeligneCech.empty (mark X)) 1

attribute [local instance] compact_curve separated_curve finite_ambient
variable {X} {A:Atlas (SpaceOf X)} (h:Algebraic A) {M:Finset (Schemes.Point X)}
    (S:System A M)

include h in
theorem complete :Complete S:=by
  have:=PureIntrinsic.points X
  have:=PureCharts.hausdorff (map X)
  let E:=(PureThirdKind.projective X).some
  intro v
  obtain ⟨x,l,m,_⟩:=PureThirdKind.realize A h E M S v.val v.prop
  exact ⟨x,l,Subtype.ext m⟩

def Realized:=
  letI := PureComplement.finite_curve M 1
  Result S

include h in
theorem open_curve:Realized S:=by
  have:=PureComplement.finite_curve M 1
  obtain ⟨_,⟨_,e,z,_,j,_⟩,_⟩:=PureIntrinsic.curve X
  have r:Oriented (periods A) z:=by rw [←e A h];exact j
  exact result S (complete h S) r

end SharpPeriods.PureOpen
end

noncomputable section
open CategoryTheory Function Set
open scoped Topology Classical ComplexOrder
namespace SharpPeriods.PureOpen
open PureDisk PureCup PureMarks PureTate RationalHodge PureDegeneration
open PureLogarithm (flag)
open AlgebraicGeometry PureIntrinsic
open PureCharts (Algebraic SpaceOf)
open PureRiemann (Oriented full)
open RelativeBetti (HZ)
open scoped Schemes
variable (X:Schemes.Space) [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] PureIntrinsic.proper PureIntrinsic.regular PureIntrinsic.compact PureAtlas.smooth


attribute [local instance] compact_curve separated_curve finite_ambient
variable {X} {A B:Atlas (SpaceOf X)} (h:Algebraic A) (k:Algebraic B)
    (M:Finset (Schemes.Point X))

include h k in
omit [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom] in
theorem canonical (S:System A M)(T:System B M): F A M=F B M ∧ S.periods=T.periods:=by
  have s:PureLogarithm.Compatible A B:=fun i j _ p=>PureCharts.transition (h i) (k j) p
  have t:PureLogarithm.Compatible B A:=fun i j _ p=>PureCharts.transition (k i) (h j) p
  exact ⟨congrArg one (PurePole.canonical s t M),PurePole.periods s t S T⟩

variable (X)

def Conclusion:=∃g:ℕ,PureHyperHodge.Curve (map X) (mark X) g ∧
  (∃A:Atlas (SpaceOf X),Algebraic A) ∧
  ∀(A:Atlas (SpaceOf X)),Algebraic A → genus A=g ∧
    ∀M:Finset (Schemes.Point X),Nonempty (System A M) ∧ ∀S:System A M,Realized S

theorem curve :Conclusion X:=by
  obtain ⟨g,u,v⟩:=PureIntrinsic.curve X
  refine ⟨g,v,u.1,fun A a=>⟨?_,fun M=>⟨select A M,open_curve a⟩⟩⟩
  rw [genus,←u.2.1 A a,DeligneCech.F,LinearEquiv.finrank_map_eq]
  exact v.numbers.forms

structure Claims :Prop where
  curves : ∀(X:Schemes.Space)[PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left]
    [SmoothOfRelativeDimension 1 X.hom],Conclusion X
  independent :∀{X:Schemes.Space}{A B:Atlas (SpaceOf X)},Algebraic A→Algebraic B→
    ∀(M:Finset (Schemes.Point X))(S:System A M)(T:System B M),F A M=F B M ∧ S.periods=T.periods

theorem verified :Claims where
  curves:=@curve
  independent:=@canonical

end SharpPeriods.PureOpen
