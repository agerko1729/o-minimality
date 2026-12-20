module

public import PeriodPureGraphDescent.Models

@[expose] public section

/-! # Orderings and trace for admissible variations on open curves -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureGraphDescent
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

open PureGraphCurves (Open labels compactPair iso)
open ProjectiveMotion (Distinct)
open PureFamilies (Complement)
variable {X:Space} [Smooth S.hom][CompactSpace S.left][PureIntrinsic.Projective X]
   [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] ProjectiveMotion.properProj ProjectiveMotion.finite ProjectiveMotion.compact
attribute [local instance] PureOpen.separated_curve PureOpen.compact_curve PureCompactPair.pure
variable {n:ℕ}{b:Fin n→(S⟶X)} (v:Distinct b)

include v in
theorem ordered (Q:Pair S) (D:Open b Q.X) (t:D.p=Q.p) (u:IsEmpty (Point Q.Y)):Absolute Q:=by
  rcases Q with ⟨Y,Z,p,i,k,l⟩
  change Open b Y at D
  change IsEmpty (Point Z) at u
  change D.p=p at t
  subst p
  let Q:Pair S:=⟨Y,Z,D.p,i,k,l⟩
  let R:Complement (P:=compactPair v) (labels v) Q:=
    {f:=D.f,immersion:=fun s=>D.fiberOpen s,
     image:=by intro s;rw [PureGraphCurves.same];exact D.range_fiber s,
     empty:=u}
  let E:Models Q:=⟨R.model,fun s=>by rw [show marks Q s=∅ from R.noMarks s];exact finite_empty⟩
  refine ⟨E,(PureGraphCurves.result Q E.model E.finite fun a=>?_).admissible⟩
  change k=1 at a
  subst k
  exact (PureOpenVariation.result R (iso v) b (fun _ _=>rfl)).logarithmic

end SharpPeriods.PureGraphDescent
end

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology
namespace SharpPeriods.PureGraphDescent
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

open PureGraphCurves (Open labels compactPair iso)
open ProjectiveMotion (Distinct)
open PureFamilies (Complement)
variable {X:Space} [Smooth S.hom][CompactSpace S.left][PureIntrinsic.Projective X]
   [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]
attribute [local instance] ProjectiveMotion.properProj ProjectiveMotion.finite ProjectiveMotion.compact
attribute [local instance] PureOpen.separated_curve PureOpen.compact_curve PureCompactPair.pure
variable {n:ℕ}{b:Fin n→(S⟶X)} (v:Distinct b)

omit [CompactSpace S.left] in
include v in
theorem product (D:Open b U) (p:U⟶S)(t:D.p=p)(i:V⟶U)(u:IsEmpty (Point V)):
    (RelativeBetti.family p i).Trivializes:=by
  subst p
  let G:=RelativeBetti.family D.p i
  have h:range (along i)=∅:=by ext _;simp only [mem_range,mem_empty_iff_false,iff_false];rintro ⟨x,_⟩;exact u.false x
  let E:PureGraphBundle.Presentation G.bundle (PureGraphCurves.motion b) univ ∅:=
    ⟨D.points,D.presentation.first,by
      intro s w _
      change w∈range (along i) ↔(D.chart w).2∈PureGraphBundle.zone (PureGraphCurves.motion b) ∅ s
      rw [h,PureGraphBundle.zone,image_empty]
      rfl⟩
  exact PureGraphBundle.trivial (PureFamilies.atlas X) v _ E

structure Claims :Prop where
  absolute:∀{S:Space}[Smooth S.hom](P:Pair S)(D:Models P),Absolute P→ Result P D.M
  ordered:∀{S X:Space}[Smooth S.hom][CompactSpace S.left][PureIntrinsic.Projective X]
    [AlgebraicGeometry.IsIntegral X.left][SmoothOfRelativeDimension 1 X.hom]{n:ℕ}
    (b:Fin n→(S⟶X))(_v:Distinct b)(Q:Pair S)(D:Open b Q.X),D.p=Q.p→IsEmpty (Point Q.Y)→
    Q.space.Trivializes ∧Absolute Q
  descent:∀{S T:Space}[Smooth S.hom][Smooth T.hom] (P:Pair S)(g:T⟶S)
    [LocallyOfFiniteType (Schemes.pull P.p g).hom][CompactSpace (Schemes.pull P.p g).left]
    (h:Stable P g)[IsProper g.left][Etale g.left],Function.Surjective g.left →∀ i l:ℕ,
    Good (change P g h) i l →Good P i l

theorem verified :Claims where
  absolute _ D h:=h.all D
  ordered _ v Q D t u:=⟨product v D Q.p t Q.i u,ordered v Q D t u⟩
  descent P g _ _ h _ _ v _ _:=trace P g h v (BoundaryDescent.onto g v)
end SharpPeriods.PureGraphDescent
