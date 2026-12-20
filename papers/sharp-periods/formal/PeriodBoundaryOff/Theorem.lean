module

public import PeriodBoundaryDeleting.Theorem

@[expose] public section

/-!
# A common frontier stratification for arbitrary markings and rational open components
-/

namespace SharpPeriods.BoundaryOff

open Set Function Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Testing a geometric generic fiber on complex points in the specified base image
-/

section d60test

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
def At (x:Pt A):=Off ℂ (I.map (quot R x).toRingHom)
variable [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R]
  (C:Type)[CommRing C][Algebra ℂ C][Algebra.FiniteType ℂ C]
    [Algebra A C][IsScalarTower ℂ A C]

theorem test (e:∀y:Pt C,At A R I (along (map A C) y))
    (E:Type)[Field E][Algebra ℂ E][Algebra A E][Algebra C E]
    [IsScalarTower ℂ A E][IsScalarTower ℂ C E][IsScalarTower A C E][IsAlgClosed E]
    (he:Cardinal.mk E=Cardinal.mk ℂ):Off E (I.map (restrictR A R E)):=by
  obtain ⟨X,hX⟩:=BoundaryLefschetz.determines A
  obtain ⟨Z,hZ⟩:=BoundaryLefschetz.permits C (X.image (algebraMap A C))
  obtain ⟨x,a,b,hb,ha,hu,_,hd⟩:=BoundaryLefschetz.closed A R E he X ∅ Z {I}
  obtain ⟨f,hf,ef⟩:=hZ ℂ (a.symm.toRingHom.comp (algebraMap C E)) (RingHom.id ℂ) (fun c hc=>by
    change a.symm (algebraMap C E (algebraMap ℂ C c))=c
    rw [←IsScalarTower.algebraMap_apply,←ha c hc,a.symm_apply_apply])
  let z:C→ₐ[ℂ]ℂ:={f with commutes':=hf}
  have h:z.comp (inc A C)=atPt x:=by
    have g:=hX ℂ (z.comp (inc A C)).toRingHom (atPt x).toRingHom
      (fun c=>((z.comp (inc A C)).commutes c).trans ((atPt x).commutes c).symm)
      (fun v hv=>by
        change f (algebraMap A C v)=atPt x v
        rw [ef _ (Finset.mem_image_of_mem _ hv)]
        change a.symm (algebraMap C E (algebraMap A C v))=_
        rw [←IsScalarTower.algebraMap_apply,←hu _ hv,a.symm_apply_apply])
    exact AlgHom.ext fun r=>congrArg (fun t:A→+*ℂ=>t r) g
  have u:along (map A C) (specMap z)=x:=
    (Schemes.spec_comp z (inc A C)).symm.trans ((congrArg specMap h).trans ((Schemes.affineHomeo A).apply_symm_apply _))
  have t:=(show At A R I x from u ▸ e _).transfer a b hb
  rw [hd I (Finset.mem_singleton_self _)] at t
  exact t

end d60test

/-!
## Explaining the transferred system on the actual base change
-/

section d60prep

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
open BoundaryDeleting (Stable Admissible System Computed)
attribute [local instance] BoundaryDeleting.finite_tensor DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable [Algebra.FiniteType ℂ R]
variable {S:Schemes.Space}[Smooth S.hom][CompactSpace S.left][IsSeparated S.hom](f:S⟶affine A)
def Prepared:Prop:=∃(C:Type)(_ :CommRing C)(_ :Algebra ℂ C)(_ :Algebra.FiniteType ℂ C)
    (_ :Algebra A C)(_ :IsScalarTower ℂ A C)(g:S⟶affine C),g≫map A C=f ∧
    BoundaryAtlas.Ready (support (mark A R C I)) g (retained (T A R C) (mark A R C I))

def Explained (a:Stable R f I)(U:System R f I a):Prop:=
    ∃(C:Type)(_ :CommRing C)(_ :Algebra ℂ C)(_ :Algebra.FiniteType ℂ C)
      (_ :Algebra A C)(_ :IsScalarTower ℂ A C)(g:S⟶affine C)(_:g≫map A C=f),
    ∃(b:Stable R (g≫map A C) I)(V:System R (g≫map A C) I b), Computed g I b V ∧ HEq V U

def Ready:Prop:=∃(a:Stable R f I)(U:System R f I a),Admissible R f I a U ∧ Explained A R I f a U

theorem finish (t:Prepared A R I f)(h:Supports (map A R) (Schemes.cut I) (range f.left)):Ready A R I f:=by
  obtain ⟨C,_,_,_,_,_,g,rfl,q⟩:=t
  have v:=h.restricted _ _ (g≫map A C) Subset.rfl
  have a:Stable R (g≫map A C) I:=RelativeBetti.Local.stable _ _ v
  obtain ⟨U,u,w⟩:=BoundaryDeleting.descends g I a q
  exact ⟨a,U,w,C,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,g,rfl,a,U,u,HEq.rfl⟩

end d60prep

/-!
## Preparation of the unmarked locus on a dense principal open
-/

section d60dense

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
open BoundaryDeleting (Stable Admissible System Computed)
attribute [local instance] BoundaryDeleting.finite_tensor DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable [Algebra.FiniteType ℂ R]
variable [Algebra.FiniteType ℂ A](C:Type)[CommRing C][Algebra ℂ C][Algebra.FiniteType ℂ C]
    [Algebra A C][IsScalarTower ℂ A C][IsDomain C]
local notation "V" => mark A R C I
local notation "Z" => support V
local notation "J" => retained (T A R C) V

theorem openAt (e:∀y:Pt C,At A R I (along (map A C) y)):
    ∃r:C,r≠0 ∧ ∀s,r∣s → s≠0 → ∃(_:Smooth (affine (Localization.Away s)).hom),
    Prepared A R I (principal s≫map A C):=by
  let E:=FieldOf C
  have :Module.Flat C (FractionRing C):=IsLocalization.flat _ (nonZeroDivisors C)
  have :Module.Flat C E:=Module.Flat.trans C (FractionRing C) E
  have v:=test A R I C e E (BoundaryLefschetz.field C)
  have t:=BoundarySupport.generic A R E I C v
  obtain ⟨r,hr,k⟩:=BoundarySpreadUnion.openAt (C:=C) J t
  refine ⟨r,hr,fun s hs ht=>?_⟩
  obtain ⟨u,q⟩:=k s hs ht
  have a:map C C=𝟙 _:=by
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  rw [a,Category.comp_id] at q
  exact ⟨u,C,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,principal s,rfl,q⟩

end d60dense

/-!
## Working only over the specified parameter family
-/

section d60fam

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
open BoundaryDeleting (Stable Admissible System Computed)
attribute [local instance] BoundaryDeleting.finite_tensor DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable [Algebra.FiniteType ℂ R]
open GeometricStrata (Site Generic)
variable {S:Schemes.Space}(f:S⟶affine A)(X:Site S)

def On:=∀x:Point S,At A R I (along f x)

theorem near [Algebra.FiniteType ℂ A](h:On A R I f):
    ∃r:X.R,r≠0 ∧ ∀s,r∣s → s≠0 → ∃(_:Smooth (affine (Localization.Away s)).hom),
      Prepared A R I ((principal s ≫ X.enter) ≫ f):=by
  let g:=Schemes.algebraMapOf (X.enter≫f)
  let _:=g.toRingHom.toAlgebra
  have :IsScalarTower ℂ A X.R:=IsScalarTower.of_algebraMap_eq fun x=>(g.commutes x).symm
  have d:map A X.R=X.enter≫f:=Schemes.spec_recover (X.enter≫f)
  have h' (y:Pt X.R):At A R I (along (map A X.R) y):=by
    rw [d,Schemes.along_comp];exact h _
  obtain ⟨r,hr,e⟩:=openAt A R I X.R h'
  refine ⟨r,hr,fun s hs ht=>?_⟩
  obtain ⟨hu,hb⟩:=e s hs ht
  exact ⟨hu,by rw [Category.assoc,←d];exact hb⟩

theorem image {U W:Type}[TopologicalSpace U][TopologicalSpace W]{v:U→W}(hv:Continuous v)
    {D:Set W→Prop}(h:Selectable D):Selectable (fun Y=>D (v '' Y)):=by
  intro X hx
  obtain ⟨V,ho,⟨_,hm,a,ha,rfl⟩,hh⟩:=h _ (hx.image v)
  exact ⟨v ⁻¹' V,ho.preimage hv,⟨a,hm,ha⟩,fun _ e=>hh _ (fun _ ⟨b,hb,g⟩=>g ▸ ⟨(e hb).1,b,(e hb).2,rfl⟩)⟩

variable (S) in
structure Family where
  A:Type
  R:Type
  [base:CommRing A]
  [ring:CommRing R]
  [scalars:Algebra ℂ A]
  [complex:Algebra ℂ R]
  [project:Algebra A R]
  [tower:IsScalarTower ℂ A R]
  [base_finite:Algebra.FiniteType ℂ A]
  [finite:Algebra.FiniteType ℂ R]
  I:Ideal R
  map:S⟶affine A

attribute [instance] Family.base Family.ring Family.scalars Family.complex Family.project Family.tower Family.base_finite Family.finite
namespace Family
variable (t:Family S)
abbrev Test:=On t.A t.R t.I t.map
abbrev Has (U:Piece S):=Ready t.A t.R t.I (U.enter≫t.map)
abbrev PreparedAt (U:Piece S):=Prepared t.A t.R t.I (U.enter≫t.map)
def SupportsAt (U:Set S.left):=Supports (BoundaryAffine.map t.A t.R) (Schemes.cut t.I) (t.map.left '' U)

theorem select:Selectable t.SupportsAt:=image t.map.left.continuous (RelativeBetti.Geometric.selectable _ _)
theorem finish (U:Piece S)(h:t.PreparedAt U)(e:t.SupportsAt U.support):t.Has U:=by
  apply BoundaryOff.finish _ _ _ _ h
  rw [RelativeBetti.Geometric.range_comp_left]
  exact e
end Family

end d60fam

/-!
## A common frontier stratification for arbitrary markings and rational open components
-/

section d60summary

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
open BoundaryDeleting (Stable Admissible System Computed)
attribute [local instance] BoundaryDeleting.finite_tensor DeligneNormalization.affine_type DeligneNormalization.cut_closed
variable [Algebra.FiniteType ℂ R]
open GeometricStrata (Site Generic)
variable {S:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family S)
def ReadyAll (U:Piece S):=∀i,(D i).Has U
def OpenAll (U:Piece S):=∀i,(D i).PreparedAt U
def SupportsAll (U:Set S.left):=∀i,(D i).SupportsAt U

theorem select:Selectable (SupportsAll D):=(Selectable.many Finset.univ (fun i _=>(D i).select)).mono
  fun _ h i=>h i (Finset.mem_univ i)

theorem generic [Nonempty ι](h:∀i,(D i).Test):Generic (OpenAll D) (fun _=>True):=by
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
theorem many (h:∀i,(D i).Test)(e:Selectable H):
    ∃P:Partition S W,∀U∈P.pieces,ReadyAll D U ∧ H U.support:=by
  rcases isEmpty_or_nonempty ι with a|a
  · obtain ⟨P,hP⟩:=RelativeBetti.Geometric.partition W e
    exact ⟨P,fun t ht=>⟨fun i=>isEmptyElim i,hP t ht⟩⟩
  obtain ⟨P,hP⟩:=(generic D h).partition (e.mono fun _ _=>trivial) W ((select D).both e)
  refine ⟨P,fun t ht=>?_⟩
  obtain ⟨v,_,r,q⟩:=hP t ht
  exact ⟨fun i=>(D i).finish t (v i) (r i),q⟩

variable [Algebra.FiniteType ℂ A](J:Finset (Ideal R))
theorem affine_pairs (h:∀I∈J,∀x,At A R I x):
    ∃P:Partition (affine A) univ,∀U∈P.pieces,∀I∈J,Ready A R I U.enter:=by
  let F (i:J):Family (affine A):={A:=A,R:=R,I:=i.val,map:=𝟙 _}
  let a:=Selectable.closed (isClosed_univ (X:=(affine A).left))
  obtain ⟨P,hP⟩:=many F ⊤ (fun i _=>h _ i.prop _) a
  refine ⟨P,fun t ht I hi=>?_⟩
  have hb:Ready A R I (t.enter≫𝟙 _):=(hP t ht).1 ⟨I,hi⟩
  rwa [Category.comp_id] at hb

structure Claims:Prop where
  joint:∀{S:Schemes.Space}{ι:Type}[Fintype ι](D:ι→Family S)[LocallyOfFiniteType S.hom][CompactSpace S.left]
    (W:TopologicalSpace.Closeds S.left){H:Set S.left→Prop},(∀i,(D i).Test) → Selectable H →
    ∃P:Partition S W,∀U∈P.pieces,ReadyAll D U ∧ H U.support
  affine: ∀(A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
    [Algebra A R][IsScalarTower ℂ A R][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A](J:Finset (Ideal R)),
    (∀I∈J,∀x,At A R I x) → ∃P:Partition (Schemes.affine A) univ,∀U∈P.pieces,∀I∈J,Ready A R I U.enter

theorem verified:Claims:=⟨@many,@affine_pairs⟩

end d60summary

end
end SharpPeriods.BoundaryOff
