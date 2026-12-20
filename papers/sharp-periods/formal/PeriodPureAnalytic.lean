module

public import PeriodPureAnalytic.Fractions

@[expose] public section

/-! # Algebraicity of the full logarithmic Hodge flag -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureAnalytic
open PureCharts (Algebraic SpaceOf parameter cm)
open PureDisk (Atlas)
open PureLogarithm PureTangent AlgebraicBundleSheet Schemes
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar

open PureThirdKind PureIntrinsic
variable [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
    (E:Presentation X)(M:Finset (Point X))(S:PureMarks.System A M)
attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve

theorem ambient {w:PureCup.V (SpaceOf X) 1}(z:w∈PureDisk.periods A):Presents A h E.D w:=by
  obtain ⟨_,o,_⟩:=PureIntrinsic.curve X
  exact charted A h E.D (map X) (DeligneCech.empty (mark X)) (v:=w) o z

end SharpPeriods.PureAnalytic
end

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureAnalytic
open PureCharts (Algebraic SpaceOf parameter cm)
open PureDisk (Atlas)
open PureLogarithm PureTangent AlgebraicBundleSheet Schemes
open AlgebraicBundleLine (Sheet)
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R J:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar

open PureThirdKind PureIntrinsic
variable [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
    (E:Presentation X)(M:Finset (Point X))(S:PureMarks.System A M)
attribute [local instance] PureIntrinsic.proper PureIntrinsic.compact PureIntrinsic.regular PureAtlas.smooth
attribute [local instance] PureOpen.compact_curve PureOpen.separated_curve

theorem logarithmic (u:PureMarks.H (X:=SpaceOf X) M) (v:Values X):
    Represents A h E M u v ↔ u∈flag A M ∧ v=coefficients M (S.periods u):=by
  have:=PureIntrinsic.points X
  have:=PureCharts.hausdorff (map X)
  constructor
  · rintro ⟨b,_,q,f,k,t⟩
    refine ⟨⟨f,k,characterization.mpr ⟨b,v,t,q⟩⟩,funext fun x=>?_⟩
    by_cases w:x∈M
    · have a:=detect S k ⟨x,w⟩ (localForm t ((q.2 x).primitive (q.1 x)))
      rw [PureThirdKind.coefficients,dite_eq_left w]
      exact (eq_div_iff PureMeridian.Disk.unitPeriod_ne_zero).mpr a.symm
    rw [PureThirdKind.coefficients,dite_eq_right w]; exact q.1 x w
  rintro ⟨a,rfl⟩
  obtain ⟨y,t,e,j⟩:=realize A h E M S _ (PureResidues.total S u)
  have k:u-y∈flag A M⊓S.periods.ker:=⟨(flag A M).sub_mem a t,by change S.periods (u-y)=0;rw [map_sub,e,sub_self]⟩
  rw [kernel S] at k
  obtain ⟨w,z,eq⟩:=k
  have d:=ambient A h E z
  have l:=add (regular (M:=M) E d) j
  rwa [eq,sub_add_cancel,zero_add] at l

structure Claims :Prop where
  algebraic :∀{X:Schemes.Space} [PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left]
    [SmoothOfRelativeDimension 1 X.hom] (A:Atlas (SpaceOf X))(h:Algebraic A)
    (E:Presentation X)(M:Finset (Point X))(S:PureMarks.System A M)
    (u:PureMarks.H (X:=SpaceOf X) M)(v:Values X),
    Represents A h E M u v ↔ u∈flag A M ∧ v=coefficients M (S.periods u)

theorem verified :Claims where
  algebraic A h E M S u v:=logarithmic A h E M S u v

end SharpPeriods.PureAnalytic
