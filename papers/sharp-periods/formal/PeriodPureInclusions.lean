module

public import PeriodPureInclusions.Graphs

@[expose] public section

/-! # Admissible variations and local products of punctured curves with relative labels -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureInclusions
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (marks)
open DeligneStrata (Structure)
open PurePunctured (Compactification)
open PureGraphCurves (system Result)
open MixedInverseImage (Stable change matching)
open scoped Schemes
variable {S T U V:Space} {A:Mark U} {B:Mark V}

open PureUnordered (Ready)
open PureGraphDescent (Models Absolute)
open Cycles.Transport (pair pair_ext)
open RelativeBetti (family)
open PureGraphCurves (Open motion missing)
open PureGraphBundle (zone surface)
open PureCharts (SpaceOf)
variable {X Y Z:Space} {n m:ℕ} (b:Fin n→(S⟶X))(c:Fin m→(S⟶X))
variable {b} (D:Open b Y)(i:Z⟶Y)
variable [Smooth S.hom][PureIntrinsic.Projective X]
   [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] ProjectiveMotion.properProj ProjectiveMotion.finite ProjectiveMotion.compact
attribute [local instance] PureOpen.separated_curve PureOpen.compact_curve PureCompactPair.pure
variable (v:Distinct b c)(t:Incidence c D i)
variable [CompactSpace S.left][IsClosedImmersion i.left]

abbrev boundary:=Schemes.pr₁ D.i (ProjectiveMotion.inclusion c)
instance closed:IsClosedImmersion (boundary c D).left:=
  inferInstanceAs (IsClosedImmersion (Limits.pullback.fst D.i.left (ProjectiveMotion.inclusion c).left))

omit [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom][CompactSpace S.left] in
theorem marks_graph:Incidence c D (boundary c D):=by
  intro y
  rw [boundary,Schemes.pull_range,ProjectiveMotion.union c]
  change along D.i y ∈ ⋃l, range (along (ProjectiveMotion.graph (c l))) ↔_
  rw [PureGraphCurves.meets]
  change (D.chart y).2∈missing c (D.chart y).1 ↔_
  rw [D.first,D.second]

abbrev marked (k:ℕ):=data c D (boundary c D) v (marks_graph c D) k
def Conclusion:=(family D.p (boundary c D)).Trivializes ∧∀k,(k=1→m≤1)→Absolute (marked c D v k)
theorem graph:Conclusion c D v:=
  ⟨trivial _ _ _ v (marks_graph c D),fun k h=>result _ _ _ v (marks_graph c D) k h⟩

end SharpPeriods.PureInclusions
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureInclusions
open Schemes (Space Point along)
open GeometricPeriods (Pair)
open DeligneMarked (Mark arrow)
open DeligneRelativeCup (marks)
open DeligneStrata (Structure)
open PurePunctured (Compactification)
open PureGraphCurves (system Result)
open MixedInverseImage (Stable change matching)
open scoped Schemes
variable {S T U V:Space} {A:Mark U} {B:Mark V}

open PureUnordered (Ready)
open PureGraphDescent (Models Absolute)
open Cycles.Transport (pair pair_ext)
open RelativeBetti (family)
open PureGraphCurves (Open motion missing)
open PureGraphBundle (zone surface)
open PureCharts (SpaceOf)
variable {X Y Z:Space} {n m:ℕ} (b:Fin n→(S⟶X))(c:Fin m→(S⟶X))
variable {b} (D:Open b Y)(i:Z⟶Y)
variable [Smooth S.hom][PureIntrinsic.Projective X]
   [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] ProjectiveMotion.properProj ProjectiveMotion.finite ProjectiveMotion.compact
attribute [local instance] PureOpen.separated_curve PureOpen.compact_curve PureCompactPair.pure
variable (v:Distinct b c)(t:Incidence c D i)
variable [CompactSpace S.left][IsClosedImmersion i.left]

structure Claims :Prop where
  relative:∀{S:Space}[Smooth S.hom](P:Pair S),Ready P.p→Allowed P→Absolute P
  products:∀{S X Y Z:Space}{n m:ℕ}{b:Fin n→(S⟶X)}(c:Fin m→(S⟶X))(D:Open b Y)(i:Z⟶Y)
    [Smooth S.hom][PureIntrinsic.Projective X][AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom],
    Distinct b c→Incidence c D i→(family D.p i).Trivializes
  graphs:∀{S X:Space}[Smooth S.hom][CompactSpace S.left][PureIntrinsic.Projective X]
    [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]{n m:ℕ}
    (b:Fin n→(S⟶X))(c:Fin m→(S⟶X))(v:Distinct b c),Conclusion c (PureGraphCurves.complement b) v

theorem verified:Claims where
  relative:=@ready
  products c D i _ _ _ _ v t:=trivial c D i v t
  graphs b c v:=graph c (PureGraphCurves.complement b) v
end SharpPeriods.PureInclusions
