module

public import PeriodBoundaryPointSpread.Theorem

@[expose] public section

/-!
# The affine rational curve theorem with point components
-/

namespace SharpPeriods.BoundaryRationalCurves

open Set Function Topology CategoryTheory AlgebraicGeometry RelativeBetti GeometricPeriods

set_option autoImplicit false

noncomputable section

/-!
## All cohomological degrees on a common frontier partition
-/

section d75near

open scoped Classical Schemes AffineRings AlgebraicGeometry RelativeBetti.Geometric
open BoundaryAffine (T map inc)
open BoundarySupport (Off support mark retained)
open BoundaryLefschetz (restrictR)
open BoundaryAffine.Fiber (Q quot)
open Schemes (Point affine along principal specMap)
open MarkedScheme (Pt atPt)
open RelativeBetti.Geometric (Supports Selectable Piece Partition)
open BoundaryGeneric (FieldOf)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] (I:Ideal R)
attribute [local instance] BoundaryDeleting.finite_tensor DeligneNormalization.affine_type DeligneNormalization.cut_closed
open BoundaryDegrees (All Vanishing)
open BoundaryDeleting (Stable)
open BoundaryIntrinsic (Realized)
open BoundaryPointBranches (At Good add)
open BoundaryVanish (Higher)
open Schemes (cut)
variable [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A]
open BoundaryOff (Family)
open BoundaryDegrees (Every)
open BoundaryPointSpread (openAt points)
open GeometricStrata (Site Generic)

variable {S:Schemes.Space}(f:S⟶affine A)(X:Site S)

def On:=∀x:Point S,At A R I (along f x)

theorem near (h:On A R I f):
    ∃r:X.R,r≠0 ∧ ∀s,r∣s → s≠0 → ∃(_:Smooth (affine (Localization.Away s)).hom),
      All R ((principal s ≫ X.enter) ≫ f) I:=by
  let g:=Schemes.algebraMapOf (X.enter≫f)
  let _:=g.toRingHom.toAlgebra
  have :IsScalarTower ℂ A X.R:=IsScalarTower.of_algebraMap_eq fun x=>(g.commutes x).symm
  have d:map A X.R=X.enter≫f:=Schemes.spec_recover (X.enter≫f)
  have h' (y:Pt X.R):At A R I (along (map A X.R) y):=by
    rw [d,Schemes.along_comp];exact h _
  obtain ⟨r,hr,e⟩:=openAt A R I X.R (points A R I X.R h')
  refine ⟨r,hr,fun s hs ht=>?_⟩
  obtain ⟨hu,hb⟩:=e s hs ht
  exact ⟨hu,by rw [Category.assoc,←d];exact hb⟩


abbrev Test (t:Family S):=On t.A t.R t.I t.map
variable {ι:Type}[Fintype ι](D:ι→Family S)
theorem generic [Nonempty ι](h:∀i,Test (D i)):Generic (Every D) (fun _=>True):=by
  intro X _
  choose r hr hs using fun i=>near _ _ _ (D i).map X (h i)
  let s:=∏i,r i
  have hn:s≠0:=Finset.prod_ne_zero_iff.mpr fun i _=>hr i
  have e (i):=hs i s (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) hn
  let Y:=X.shrink s hn
  have :Smooth Y.space.hom:=(e (Classical.arbitrary ι)).choose
  exact ⟨Y.piece,fun i=>(e i).choose_spec,X.shrink_open s hn⟩

variable [LocallyOfFiniteType S.hom][CompactSpace S.left]
  (W:TopologicalSpace.Closeds S.left){H:Set S.left→Prop}
theorem many (h:∀i,Test (D i))(e:Selectable H):
    ∃P:Partition S W,∀U∈P.pieces,Every D U ∧ H U.support:=by
  rcases isEmpty_or_nonempty ι with a|a
  · obtain ⟨P,hP⟩:=RelativeBetti.Geometric.partition W e
    exact ⟨P,fun t ht=>⟨fun i=>isEmptyElim i,hP t ht⟩⟩
  obtain ⟨P,hP⟩:=(generic D h).partition (e.mono fun _ _=>trivial) W e
  exact ⟨P,fun t ht=>⟨(hP t ht).1,(hP t ht).2.2⟩⟩

end d75near

/-!
## Ordinary relative affine families with arbitrary algebraic markings
-/

section d75aff

open scoped Classical Schemes AffineRings AlgebraicGeometry RelativeBetti.Geometric
open BoundaryAffine (T map inc)
open BoundarySupport (Off support mark retained)
open BoundaryLefschetz (restrictR)
open BoundaryAffine.Fiber (Q quot)
open Schemes (Point affine along principal specMap)
open MarkedScheme (Pt atPt)
open RelativeBetti.Geometric (Supports Selectable Piece Partition)
open BoundaryGeneric (FieldOf)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] (I:Ideal R)
attribute [local instance] BoundaryDeleting.finite_tensor DeligneNormalization.affine_type DeligneNormalization.cut_closed
open BoundaryDegrees (All Vanishing)
open BoundaryDeleting (Stable)
open BoundaryIntrinsic (Realized)
open BoundaryPointBranches (At Good add)
open BoundaryVanish (Higher)
open Schemes (cut)
variable [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A]
open BoundaryOff (Family)
open BoundaryDegrees (Every)
open BoundaryPointSpread (openAt points)
open GeometricStrata (Site Generic)
open BoundaryPointBranches (ordinary Ordinary)
variable (J:Finset (Ideal R))
theorem affine_pairs (h:∀I∈J,∀x:Pt A,Ordinary (I.map (quot R x).toRingHom)):
    ∃P:Partition (affine A) univ,∀U∈P.pieces,∀I∈J,All R U.enter I:=by
  let F (i:J):Family (affine A):={A:=A,R:=R,I:=i.val,map:=𝟙 _}
  let a:=Selectable.closed (isClosed_univ (X:=(affine A).left))
  obtain ⟨P,hP⟩:=many F ⊤ (fun i _=>(ordinary _).mpr (h _ i.prop _)) a
  refine ⟨P,fun t ht I hi=>?_⟩
  have hb:All R (t.enter≫𝟙 _) I:=(hP t ht).1 ⟨I,hi⟩
  rwa [Category.comp_id] at hb

end d75aff

/-!
## Intrinsic filtrations can be recognized functorially
-/

section d75rec

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryPointBranches (At)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
open BoundaryRecognition (Reproduces mark steps recorded)
variable {S:Schemes.Space}[Smooth S.hom](R)(I:Ideal R)(g:S⟶affine A)
  {P:Pair S}(J:Link (map A R) (cut I) 1 P (points g))
  {l:ℕ}{a:ℕ→ℤ}(T:System P l a)(x:Point S)
local notation "y" => along g x

def Recognizes:Prop:=At A R I y ∧
  ∃s:Structure (mark R I y),Functorial s ∧ Reproduces R I g J T x s

theorem read_iff:Recognizes R I g J T x ↔ At A R I y ∧
    J.Records (steps R I false) (steps R I true) T x:=by
  apply and_congr_right
  intro e
  let t:=I.map (quot R y).toRingHom
  let v:=(BoundaryPointLocus.single t e).1
  constructor
  · rintro ⟨s,hs,hg⟩
    have h:=BoundaryDeligne.identifies (show Closed (mark R I y) from ⟨t,rfl⟩) s hs v
    rw [h] at hg
    exact hg
  exact fun z=>⟨v.mixed,BoundaryPointLocus.exists' t e,z⟩

end d75rec

/-!
## Serving a realization by its algebraic relative family
-/

section d75serv

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryPointBranches (At)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
open BoundaryRecognition (Reproduces mark steps recorded)
variable {S:Schemes.Space}[Smooth S.hom](R)(I:Ideal R)(g:S⟶affine A)
  {P:Pair S}(J:Link (map A R) (cut I) 1 P (points g))
  {l:ℕ}{a:ℕ→ℤ}(T:System P l a)(x:Point S)
local notation "y" => along g x

variable {d:ℤ}{D:PerversePeriods.Realization P d}(t:Accepted T D)
  {X:Schemes.Space}[LocallyOfFiniteType X.hom][CompactSpace X.left](f:X⟶S)[LocallyOfFiniteType f.left]
include t
theorem serves (v:∀z,Recognizes R I g J T (along f z)):∀x∈range f.left,Served T x:=by
  let F:BoundaryOff.Family X:={A:=A,R:=R,I:=I,map:=f≫g}
  have h:Test F:=by
    intro z
    change At A R I (along (f≫g) z)
    rw [Schemes.along_comp]
    exact (v z).1
  let K:=RelativeBetti.Geometric.Selectable.closed (isClosed_univ (X:=X.left))
  obtain ⟨C,hC⟩:=many (fun _:Unit=>F) ⊤ (fun _=>h) K
  rintro _ ⟨u,rfl⟩
  obtain ⟨B,b,w,rfl⟩:=C.covers u (mem_univ _)
  let m:=B.enter≫f
  have p:BoundaryIntrinsic.Realized R (m≫g) I:=by
    rw [show m≫g=B.enter≫(f≫g) from Category.assoc ..]
    obtain ⟨a,U,v,r,_⟩:=(hC B b).1 ()
    exact ⟨a,U,v,r⟩
  obtain ⟨a',U,q,k⟩:=p
  let L:=chart (map A R) (cut I) 1 (m≫g) a'
  let E:=PerversePeriods.canonical (BoundaryDeleting.pair R (m≫g) I a') 0
  have z (zz:Point B.space):J.Records (steps R I false) (steps R I true) T (along m zz):=by
    rw [show along m=along f ∘ along B.enter from Schemes.along_comp ..]
    exact ((read_iff _ _ _ _ _ _).mp (v _)).2
  have :LocallyOfFiniteType m.left:=inferInstanceAs (LocallyOfFiniteType (B.enter.left≫f.left))
  exact J.covers L _ _ (BoundaryRestriction.comp g m) z
    (fun zz=>recorded R I (m≫g) a' zz U k) t (q _ E).1 (q _ E).2 _ ⟨w,rfl⟩

end d75serv

/-!
## Both conditions everywhere from dense-open recognition
-/

section d75reach

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryPointBranches (At)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
open BoundaryRecognition (Reproduces mark steps recorded)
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

end d75reach

/-!
## Any accepted realization of the specified filtrations
-/

section d75res

open scoped Classical Schemes AlgebraicGeometry RelativeBetti.Geometric AffineRings
open Schemes (Point affine cut along specMap)
open BoundaryAffine (map site)
open BoundaryAffine.Fiber (Q quot homeo)
open MarkedScheme (Pt)
open DeligneRationalCurves (locus Points)
open BoundaryRelative (Ready Closed intrinsic)
open BoundaryPointBranches (At)
open BoundaryRestriction (Link Field Fiber chart Served)
open RelativeBetti.DiscMonodromy (points)
open MixedFlags (System Accepted)
open BoundaryMixed (Both)
open BoundaryIndex (Wt)
open BoundaryDeligne (Structure Functorial)
attribute [local instance] DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable {A R:Type}[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
open BoundaryRecognition (Reproduces mark steps recorded)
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

def Recognition:Prop:=∀{A:Type}(R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
  {S:Schemes.Space}[Smooth S.hom](I:Ideal R)(g:S⟶affine A)
  {P:Pair S}(J:Link (map A R) (cut I) 1 P (points g))
  {l:ℕ}{a:ℕ→ℤ}(T:System P l a), Result R I g J T

theorem recognition:Recognition:=fun R _ _ _ _ _ _ _ _ _ _ I g _ J _ _ T=>result R I g J T

end d75res

/-!
## The affine rational curve theorem with point components
-/

section d75cert

open scoped Classical Schemes AffineRings AlgebraicGeometry RelativeBetti.Geometric
open BoundaryAffine (T map inc)
open BoundarySupport (Off support mark retained)
open BoundaryLefschetz (restrictR)
open BoundaryAffine.Fiber (Q quot)
open Schemes (Point affine along principal specMap)
open MarkedScheme (Pt atPt)
open RelativeBetti.Geometric (Supports Selectable Piece Partition)
open BoundaryGeneric (FieldOf)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] (I:Ideal R)
attribute [local instance] BoundaryDeleting.finite_tensor DeligneNormalization.affine_type DeligneNormalization.cut_closed
open BoundaryDegrees (All Vanishing)
open BoundaryDeleting (Stable)
open BoundaryIntrinsic (Realized)
open BoundaryPointBranches (At Good add)
open BoundaryVanish (Higher)
open Schemes (cut)
variable [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A]
open BoundaryOff (Family)
open BoundaryDegrees (Every)
open BoundaryPointSpread (openAt points)
open GeometricStrata (Site Generic)
structure Claims:Prop where
  realize:Recognition
  joint:∀{S:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family S)[LocallyOfFiniteType S.hom][CompactSpace S.left]
    (W:TopologicalSpace.Closeds S.left){H:Set S.left→Prop},(∀i,Test (D i)) → Selectable H →
    ∃P:Partition S W,∀U∈P.pieces,Every D U ∧ H U.support
  affine: ∀(A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A](J:Finset (Ideal R)),
    (∀I∈J,∀x:Pt A,BoundaryPointBranches.Ordinary (I.map (quot R x).toRingHom)) → ∃P:Partition (Schemes.affine A) univ,∀U∈P.pieces,∀I∈J,All R U.enter I

theorem verified:Claims:=⟨recognition,@many,@affine_pairs⟩

end d75cert

end
end SharpPeriods.BoundaryRationalCurves
