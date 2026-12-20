module

public import PeriodBoundaryRecognition.Fibers

@[expose] public section

/-!
# A smooth realization is admissible whenever it has the indicated mixed structure on a dense open
-/

namespace SharpPeriods.BoundaryRecognition

open Set Function Filter Topology CategoryTheory AlgebraicGeometry GeometricPeriods RelativeBetti

set_option autoImplicit false

noncomputable section

/-!
## Stable models on strata without a priori mixed flags
-/

section d66des

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryOff (At)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
variable {S:Schemes.Space}[Smooth S.hom](R)(I:Ideal R)(g:S⟶affine A)
  {P:Pair S}(J:Link (map A R) (cut I) 1 P (points g))
  {l:ℕ}{a:ℕ→ℤ}(T:System P l a)(x:Point S)
local notation "y" => along g x
variable {d:ℤ}{D:PerversePeriods.Realization P d}(t:Accepted T D)
  {X:Schemes.Space}[LocallyOfFiniteType X.hom][CompactSpace X.left](f:X⟶S)[LocallyOfFiniteType f.left]
include t
theorem serves (v:∀z,Recognizes R I g J T (along f z)):∀x∈range f.left,Served T x:=by
  let F:BoundaryOff.Family X:={A:=A,R:=R,I:=I,map:=f≫g}
  have h:F.Test:=by
    intro z
    change At A R I (along (f≫g) z)
    rw [Schemes.along_comp]
    exact (v z).1
  let K:=RelativeBetti.Geometric.Selectable.closed (isClosed_univ (X:=X.left))
  obtain ⟨C,hC⟩:=BoundaryIntrinsic.many (fun _:Unit=>F) ⊤ (fun _=>h) K
  rintro _ ⟨u,rfl⟩
  obtain ⟨B,b,w,rfl⟩:=C.covers u (mem_univ _)
  let m:=B.enter≫f
  have p:BoundaryIntrinsic.Realized R (m≫g) I:=by
    rw [show m≫g=B.enter≫(f≫g) from Category.assoc ..]
    exact (hC B b).1 ()
  obtain ⟨a',U,q,k⟩:=p
  let L:=chart (map A R) (cut I) 1 (m≫g) a'
  let E:=PerversePeriods.canonical (BoundaryDeleting.pair R (m≫g) I a') 0
  have z (zz:Point B.space):J.Records (steps R I false) (steps R I true) T (along m zz):=by
    rw [show along m=along f ∘ along B.enter from Schemes.along_comp ..]
    exact ((read_iff _ _ _ _ _ _).mp (v _)).2
  have :LocallyOfFiniteType m.left:=inferInstanceAs (LocallyOfFiniteType (B.enter.left≫f.left))
  exact J.covers L _ _ (BoundaryRestriction.comp g m) z
    (fun zz=>recorded R I (m≫g) a' zz U k) t (q _ E).1 (q _ E).2 _ ⟨w,rfl⟩

end d66des

/-!
## Agreement on generic points suffices on the entire smooth stratum
-/

section d66dense

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryOff (At)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
variable {S:Schemes.Space}[Smooth S.hom](R)(I:Ideal R)(g:S⟶affine A)
  {P:Pair S}(J:Link (map A R) (cut I) 1 P (points g))
  {l:ℕ}{a:ℕ→ℤ}(T:System P l a)(x:Point S)
local notation "y" => along g x
open Schemes (origin)
open AlgebraicBundle (Op)
variable {d:ℤ}{D:PerversePeriods.Realization P d}(t:Accepted T D)
  {V:Set S.left}(op:IsOpen V)(w:∀z,origin z∈V→Recognizes R I g J T z)
include t op w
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

end d66dense

/-!
## A smooth realization is admissible whenever it has the indicated mixed structure on a dense open
-/

section d66result

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryOff (At)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
variable {S:Schemes.Space}[Smooth S.hom](R)(I:Ideal R)(g:S⟶affine A)
  {P:Pair S}(J:Link (map A R) (cut I) 1 P (points g))
  {l:ℕ}{a:ℕ→ℤ}(T:System P l a)(x:Point S)
local notation "y" => along g x

def Result:Prop:=(∀x,Recognizes R I g J T x ↔ At A R I (along g x) ∧
    J.Records (steps R I false) (steps R I true) T x) ∧
  ∀{d:ℤ}(D:PerversePeriods.Realization P d),Accepted T D→
    ∀V:Set S.left,IsOpen V→(∀z,Schemes.origin z∈V→Recognizes R I g J T z) →
    (∀x∈V,Served T x) ∧ (Dense V→Both T D)

theorem result:Result R I g J T:=
  ⟨read_iff R I g J T,fun _ t _ op w=>⟨reached _ _ _ _ _ t op w,dense _ _ _ _ _ t op w⟩⟩

def Claims:Prop:=∀{A:Type}(R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
  {S:Schemes.Space}[Smooth S.hom](I:Ideal R)(g:S⟶affine A)
  {P:Pair S}(J:Link (map A R) (cut I) 1 P (points g))
  {l:ℕ}{a:ℕ→ℤ}(T:System P l a), Result R I g J T

theorem verified:Claims:=fun R _ _ _ _ _ _ _ _ _ _ I g _ J _ _ T=>result R I g J T

end d66result

end
end SharpPeriods.BoundaryRecognition
