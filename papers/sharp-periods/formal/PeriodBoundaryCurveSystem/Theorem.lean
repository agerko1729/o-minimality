module

public import PeriodBoundaryCurveSystem.Steps

@[expose] public section

/-!
# Intrinsic identification and admissibility of the relative curve systems
-/

namespace SharpPeriods.BoundaryCurveSystem

open Set Function Filter Topology CategoryTheory AlgebraicGeometry RelativeBetti GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## Canonical filtrations on simultaneous strata of affine rational curve families
-/

section d79joint

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryPointBranches (At Ordinary Good)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]

open BoundaryDegrees (All)
open BoundaryDeleting (Stable)
open RelativeBetti.Geometric (Piece Partition Selectable)
open BoundaryOff (Family)
variable {B:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family B)

abbrev Test (t:Family B):=∀x:Point B,Qualifies t.R t.I (along t.map x)
def Every (P:Piece B):=∀i,Concludes (D i).R (D i).I (P.enter≫(D i).map)

variable [LocallyOfFiniteType B.hom][CompactSpace B.left](W:TopologicalSpace.Closeds B.left){H:Set B.left→Prop}
theorem many (q:∀i,Test (D i))(e:Selectable H):
    ∃C:Partition B W,∀P∈C.pieces,Every D P ∧ H P.support:=by
  obtain ⟨C,h⟩:=BoundaryRationalCurves.many D W (fun i x=>(q i x).2) e
  refine ⟨C,fun P hP=>⟨fun i=>conclude _ _ _ (fun x=>?_ ) ((h P hP).1 i),(h P hP).2⟩⟩
  rw [Schemes.along_comp]
  exact (q i _).1

theorem affine_pairs (J:Finset (Ideal R))(u:∀x:Pt A,Ordinary (⊤:Ideal (Q R x))):
    ∃C:Partition (affine A) univ,∀P∈C.pieces,∀I∈J,Concludes R I P.enter:=by
  let F (i:J):Family (affine A):={A:=A,R:=R,I:=i.val,map:=𝟙 _}
  have t:∀i,Test (F i):=fun i _=>ordinary R i.val _ (u _)
  obtain ⟨C,h⟩:=many F ⊤ t (Selectable.closed (isClosed_univ (X:=(affine A).left)))
  refine ⟨C,fun P hP I hI=>?_⟩
  have q:Concludes R I (P.enter≫𝟙 _):=(h P hP).1 ⟨I,hI⟩
  rwa [Category.comp_id] at q

end d79joint

/-!
## Both disc conditions in every degree from agreement on a dense open
-/

section d79dense

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryPointBranches (At Ordinary Good)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]

open BoundaryDegrees (All)
open BoundaryDeleting (Stable)
variable {S:Schemes.Space}[Smooth S.hom](R)(I:Ideal R)(g:S⟶affine A)
local notation "π" => map A R
local notation "j" => cut I
open Schemes (origin)
open AlgebraicBundle (Op)
variable {P:Pair S}{n:ℕ}(J:Link (map A R) (cut I) n P (points g)){l:ℕ}{a:ℕ→ℤ}(T:System P l a)
  {d:ℤ}{D:PerversePeriods.Realization P d}(t:Accepted T D)

def Recognizes (x:Point S):=At A R I (along g x) ∧ Agrees J T x
variable {X:Schemes.Space}[LocallyOfFiniteType X.hom][CompactSpace X.left](f:X⟶S)[LocallyOfFiniteType f.left]
include t
theorem serves (v:∀z,Recognizes R I g J T (along f z)):∀x∈range f.left,Served T x:=by
  let F:BoundaryOff.Family X:={A:=A,R:=R,I:=I,map:=f≫g}
  have h:Test F:=by
    intro z
    change Qualifies R I (along (f≫g) z)
    rw [Schemes.along_comp]
    exact ⟨(v z).2.1,(v z).1⟩
  let K:=RelativeBetti.Geometric.Selectable.closed (isClosed_univ (X:=X.left))
  obtain ⟨C,hC⟩:=many (fun _:Unit=>F) ⊤ (fun _=>h) K
  rintro _ ⟨u,rfl⟩
  obtain ⟨B,b,w,rfl⟩:=C.covers u (mem_univ _)
  let m:=B.enter≫f
  have p:Concludes R I (m≫g):=by
    rw [show m≫g=B.enter≫(f≫g) from Category.assoc ..]
    exact (hC B b).1 ()
  obtain ⟨a',r⟩:=p
  obtain ⟨_,_,U,k,q⟩:=(r n).1
  let L:=chart π j n (m≫g) a'
  let E:=PerversePeriods.canonical (BoundaryDegrees.pair R (m≫g) I a' n) 0
  have z (zz:Point B.space):J.Records (steps π j n false) (steps π j n true) T (along m zz):=by
    rw [show along m=along f ∘ along B.enter from Schemes.along_comp ..]
    exact (v _).2.2
  have :LocallyOfFiniteType m.left:=inferInstanceAs (LocallyOfFiniteType (B.enter.left≫f.left))
  exact J.covers L _ _ (BoundaryRestriction.comp g m) z
    (fun zz=>(k zz).2) t (q _ E).1 (q _ E).2 _ ⟨w,rfl⟩

variable {V:Set S.left}(op:IsOpen V)(w:∀z,origin z∈V→Recognizes R I g J T z)
include op w

theorem reached:∀x∈V,Served T x:=by
  intro v hv
  let W:TopologicalSpace.Opens S.left:=⟨V,op⟩
  obtain ⟨Z,e,b,h⟩:=exists_isAffineOpen_mem_and_subset (show v∈W from hv)
  let U:Op S:=⟨Z,e⟩
  let f:=(Op.chart U).enter
  have :Smooth (affine (Op.chart U).ring).hom:=by rw [←f.w];infer_instance
  have a':range f.left=Z:=e.range_fromSpec
  have hf (z:Point (affine (Op.chart U).ring)):Recognizes R I g J T (along f z):=by
    apply w
    exact h (a'.le (show origin (along f z)∈range f.left from ⟨origin z,rfl⟩))
  exact serves R I g J T t f hf v (a'.ge b)

theorem dense (hv:Dense V):Both T D:=BoundaryRestriction.dense t op hv (reached R I g J T t op w)

end d79dense

/-!
## Intrinsic identification and admissibility of the relative curve systems
-/

section d79cert

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryPointBranches (At Ordinary Good)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]

open BoundaryDegrees (All)
open BoundaryDeleting (Stable)
open RelativeBetti.Geometric (Piece Partition Selectable)
open BoundaryOff (Family)
variable {B:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family B)

structure Claims:Prop where
  joint:∀{B:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family B)[LocallyOfFiniteType B.hom][CompactSpace B.left]
    (W:TopologicalSpace.Closeds B.left){H:Set B.left→Prop},(∀i,Test (D i)) → Selectable H →
    ∃P:Partition B W,∀U∈P.pieces,Every D U ∧ H U.support
  affine:∀{A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R](J:Finset (Ideal R)),
    (∀x:Pt A, Ordinary (⊤:Ideal (Q R x)))→∃C:Partition (affine A) univ,∀P∈C.pieces,∀I∈J,Concludes R I P.enter
  agreement:∀{A:Type}(R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
    {S:Schemes.Space}[Smooth S.hom](I:Ideal R)(g:S⟶Schemes.affine A)
    {P:Pair S}{n:ℕ}(J:Link (map A R) (cut I) n P (points g)){l:ℕ}{a:ℕ→ℤ}(T:System P l a)
    {d:ℤ}{D:PerversePeriods.Realization P d}, Accepted T D →
    ∀{V:Set S.left},IsOpen V → (∀z,Schemes.origin z∈V→Recognizes R I g J T z) → Dense V → Both T D

theorem verified:Claims:=⟨@many,@affine_pairs,@dense⟩

end d79cert

end
end SharpPeriods.BoundaryCurveSystem
