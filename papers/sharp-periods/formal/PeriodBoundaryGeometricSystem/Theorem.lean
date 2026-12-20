module

public import PeriodBoundaryGeometricSystem.Families

@[expose] public section

/-!
# Intrinsic all-degree construction and dense-open recognition
-/

namespace SharpPeriods.BoundaryGeometricSystem

open Set Function Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Admissibility of an accepted realization matching the original two Deligne flags on a dense open
-/

section d82dense

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point along affine cut specMap inclusion fiber fiberMap origin principal)
open BoundaryAffine (map)
open BoundaryChartModel (At Rational Model model qualifies)
open BoundaryCurveSystem (Realizes Agrees Qualifies steps)
open BoundaryRestriction (Link Field Stable Fiber pair chart Served)
open BoundaryDegrees (Trivial)
open RelativeBetti.Geometric (Piece Selectable Supports Partition)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open GeometricStrata (Site Generic)
open MarkedScheme (Pt)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
  [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
  [IsAffineHom p.left][IsClosedImmersion i.left]
open AlgebraicBundle (Op)
variable {B:Schemes.Space}[Smooth B.hom]{P:Pair B}{n:ℕ}{a:C(Point B,Point S)}
    (L:Link p i n P a){l:ℕ}{w:ℕ→ℤ}(T:System P l w)
    {d:ℤ}{D:PerversePeriods.Realization P d}(t:Accepted T D)
variable {p i}

def Recognizes (x:Point B):=At p i (a x) ∧ L.Records (steps p i n false) (steps p i n true) T x

variable {Z:Schemes.Space}[LocallyOfFiniteType Z.hom][CompactSpace Z.left](f:Z⟶B)[LocallyOfFiniteType f.left]
include t
theorem serves (g:Z⟶S)(hg:points g=a.comp (points f))
    (v:∀z,Recognizes L T (along f z)):∀x∈range f.left,Served T x:=by
  let F:Family Z:={S:=S,X:=X,Y:=Y,p:=p,i:=i,g:=g}
  have h:Test F:=by
    intro z
    change At p i (points g z)
    rw [hg]
    exact (v z).1
  let K:=Selectable.closed (isClosed_univ (X:=Z.left))
  obtain ⟨C,hC⟩:=many (fun _:Unit=>F) ⊤ (fun _=>h) K
  rintro _ ⟨u,rfl⟩
  obtain ⟨U,b,y,rfl⟩:=C.covers u (mem_univ _)
  let m:=U.enter≫f
  let q:=U.enter≫g
  have r:Conclusion p i q:=(hC U b).1 ()
  obtain ⟨a',r⟩:=r
  obtain ⟨_,_,V,k,z⟩:=(r n).1
  let M:=chart p i n q a'
  let E:=PerversePeriods.canonical (pair p i n q a') 0
  have j (zz:Point U.space):L.Records (steps p i n false) (steps p i n true) T (along m zz):=by
    rw [show along m=along f ∘ along U.enter from Schemes.along_comp ..]
    exact (v _).2
  have :LocallyOfFiniteType m.left:=inferInstanceAs (LocallyOfFiniteType (U.enter.left≫f.left))
  have h':points q=a.comp (points m):=by
    rw [show points q=_ from BoundaryRestriction.comp g U.enter,hg,
      show points m=_ from BoundaryRestriction.comp f U.enter,ContinuousMap.comp_assoc]
  exact L.covers M _ _ h' j (fun zz=>(k zz).2) t (z _ E).1 (z _ E).2 _ ⟨y,rfl⟩

variable (g:B⟶S)(hg:points g=a){V:Set B.left}(op:IsOpen V)(u:∀z,origin z∈V→Recognizes L T z)
include hg op u

theorem reached:∀x∈V,Served T x:=by
  intro y hy
  let W:TopologicalSpace.Opens B.left:=⟨V,op⟩
  obtain ⟨O,e,b,h⟩:=exists_isAffineOpen_mem_and_subset (show y∈W from hy)
  let U:Op B:=⟨O,e⟩
  let m:=(Op.chart U).enter
  have :Smooth (affine (Op.chart U).ring).hom:=by rw [←m.w];infer_instance
  have a':range m.left=O:=e.range_fromSpec
  have hf (z:Point (affine (Op.chart U).ring)):Recognizes L T (along m z):=by
    apply u
    exact h (a'.le (show origin (along m z)∈range m.left from ⟨origin z,rfl⟩))
  exact serves L T t m (m≫g) (by rw [BoundaryRestriction.comp,hg]) hf y (a'.ge b)

theorem dense (hv:Dense V):Both T D:=BoundaryRestriction.dense t op hv (reached L T t g hg op u)

end d82dense

/-!
## Direct comparison for the original geometric pair
-/

section d82self

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point along affine cut specMap inclusion fiber fiberMap origin principal)
open BoundaryAffine (map)
open BoundaryChartModel (At Rational Model model qualifies)
open BoundaryCurveSystem (Realizes Agrees Qualifies steps)
open BoundaryRestriction (Link Field Stable Fiber pair chart Served)
open BoundaryDegrees (Trivial)
open RelativeBetti.Geometric (Piece Selectable Supports Partition)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open GeometricStrata (Site Generic)
open MarkedScheme (Pt)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
open BoundaryCurveSystem (Bound structureAt)
open BoundaryRestriction (identity)
open BoundaryIndex (Wt)
variable {S:Schemes.Space}[Smooth S.hom](P:Pair S)[IsAffineHom P.p.left]
    {l:ℕ}{w:ℕ→ℤ}(T:System P l w){d:ℤ}{D:PerversePeriods.Realization P d}

def Correct (x:Point S):=∃h:At P.p P.i x,∀k,
  Wt T k x=(structureAt P.p P.i x h.1 P.degree).W k ∧
    T.G k x=(structureAt P.p P.i x h.1 P.degree).F k

theorem direct (x:Point S):Correct P T x ↔ Recognizes (identity P) T x:=by
  have h (A:Submodule ℂ (Fiber P.p P.i P.degree x)):A.comap ((identity P).dual x).toLinearMap=A:=by
    ext y
    rfl
  constructor
  · rintro ⟨t,e⟩
    refine ⟨t,fun k=>?_⟩
    have a:=e k
    rw [←BoundaryCurveSystem.weight,←BoundaryCurveSystem.hodge] at a
    exact ⟨a.1.trans (h _).symm,a.2.trans (h _).symm⟩
  rintro ⟨t,e⟩
  refine ⟨t,fun k=>?_⟩
  rw [←BoundaryCurveSystem.weight,←BoundaryCurveSystem.hodge]
  exact ⟨(e k).1.trans (h _),(e k).2.trans (h _)⟩

theorem original (t:Accepted T D){V:Set S.left}(op:IsOpen V)(hv:Dense V)
    (u:∀x,origin x∈V→Correct P T x):Both T D:=by
  have eqn:points (𝟙 S)=ContinuousMap.id _:=ContinuousMap.ext (fun x=>Category.comp_id x)
  exact dense (identity P) T t (𝟙 S) eqn op (fun x e=>(direct P T x).mp (u x e)) hv

end d82self

/-!
## Intrinsic all-degree construction and dense-open recognition
-/

section d82end

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point along affine cut specMap inclusion fiber fiberMap origin principal)
open BoundaryAffine (map)
open BoundaryChartModel (At Rational Model model qualifies)
open BoundaryCurveSystem (Realizes Agrees Qualifies steps)
open BoundaryRestriction (Link Field Stable Fiber pair chart Served)
open BoundaryDegrees (Trivial)
open RelativeBetti.Geometric (Piece Selectable Supports Partition)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open GeometricStrata (Site Generic)
open MarkedScheme (Pt)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed

structure Claims:Prop where
  shrink:∀{S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
    [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
    [IsAffineHom p.left][IsClosedImmersion i.left]
    {A:Type}[CommRing A][Algebra ℂ A][Algebra.FiniteType ℂ A][IsDomain A]
    (g:affine A⟶S), (∀x:Pt A,At p i (along g x)) → Shrinks p i g
  rational:∀{B:Schemes.Space}(F:Family B), All F → Test F
  joint:∀{B:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family B)
    [LocallyOfFiniteType B.hom][CompactSpace B.left]
    (W:TopologicalSpace.Closeds B.left){H:Set B.left→Prop},
    (∀i,Test (D i)) → Selectable H → ∃P:Partition B W,∀U∈P.pieces,Every D U ∧ H U.support
  realization:∀{S:Schemes.Space}[Smooth S.hom](P:Pair S)[IsAffineHom P.p.left]
    {l:ℕ}{w:ℕ→ℤ}(T:System P l w){d:ℤ}{D:PerversePeriods.Realization P d},
    Accepted T D → ∀{V:Set S.left},IsOpen V → Dense V →
    (∀x,origin x∈V→Correct P T x) → Both T D
  recognition:∀{S X Y:Schemes.Space} (p:X⟶S)(i:Y⟶X)
    [LocallyOfFiniteType S.hom][LocallyOfFiniteType X.hom][CompactSpace X.left]
    [IsAffineHom p.left][IsClosedImmersion i.left]
    {B:Schemes.Space}[Smooth B.hom]{P:Pair B}{n:ℕ}{a:C(Point B,Point S)}
    (L:Link p i n P a){l:ℕ}{w:ℕ→ℤ}(T:System P l w)
    {d:ℤ}{D:PerversePeriods.Realization P d},
    Accepted T D → ∀(g:B⟶S),points g=a → ∀{V:Set B.left},IsOpen V →
    (∀z,origin z∈V→Recognizes L T z) → Dense V → Both T D

theorem verified:Claims:=⟨@shrinks,@All.test,@many,@original,@dense⟩

end d82end

end
end SharpPeriods.BoundaryGeometricSystem
