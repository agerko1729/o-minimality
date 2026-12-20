module

public import PeriodBoundaryAtlas.Branches

@[expose] public section

/-!
# A labeled finite cover of the geometric pair
-/

namespace SharpPeriods.BoundaryAtlas

open Set Function Filter Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Character of the common image
-/

section d54pt

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
open BoundaryAffine (T map h k marked right p j second relative bijective)
open BoundaryAffine.Data (arrow projects over_base)
open BoundaryFamily (Mark)
variable {A R B:Type}[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
open BoundaryComponents (Label models put line dot domain)
open BoundarySum (Line)
variable {ι:Type}(I:Ideal R)(L:ι→Line B)
variable (u:∀k,T A R B →ₐ[B](L k).P.Ring)

open Branch (point fiber)
variable {S:Schemes.Space}(g:S⟶affine A)(f:affine B⟶S)(e:f≫g=map A B)
local notation "b" => pr₂ (p R g) f
local notation "l" => pullMap (p R g) f (j R g I)
local notation "F" => models L
abbrev every:=fun i=>fiber I (L i).M (u i) g f e
abbrev whole:BoundaryPinching.Hom (BoundaryComponents.bundle F) (RelativeBetti.family b l).bundle:=
  BoundaryComponents.merge F (every I L u g f e)
abbrev atLabel (x:Pt B)(i:ι)(z:line F x i):=point (L i).M x z
abbrev test (x:Pt B)(z:domain F x):T A R B→ₐ[ℂ]ℂ:=
  (atPt (atLabel L x z.val.1 ⟨z.val.2,z.prop⟩)).comp (h (u z.val.1))
local notation "q" => whole I L u g f e
variable (x:Pt B)
theorem spec (z:domain F x):(q x z).val=along (second R g f e) (specMap (test L u x z)):=by
  change along (specMap _ ≫ second R g f e) _=_
  rw [Schemes.along_comp,Function.comp_apply]
  apply congrArg
  unfold test
  rw [Schemes.spec_comp]
  exact congrArg (along _) ((Schemes.affineHomeo _).apply_symm_apply _).symm

theorem same_iff (z w:domain F x):q x z=q x w ↔ test L u x z=test L u x w:=by
  rw [Subtype.ext_iff,spec,spec,(bijective _).1.eq_iff]
  exact (Schemes.affineHomeo _).injective.eq_iff

omit [Algebra ℂ R][IsScalarTower ℂ A R] in
theorem at_dot (a:Index L)(v:T A R B):test L u x (dot F x a) v=atPt x (val L u a v):=by
  let M:=(L a.1).M
  let z:=((model M).distinct x).mark a.2
  have ha:Mark M (point M x z) a.2:=(Branch.mark _ _ _).mpr rfl
  change atPt (point M x z) (u _ v)=_
  rw [BoundaryFamily.marked _ _ ha,show base _ (point M x z)=x from MarkedScheme.base_lift _ _]

end d54pt

/-!
## All identifications are detected by collision of labels
-/

section d54same

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
open BoundaryAffine (T map h k marked right p j second relative bijective)
open BoundaryAffine.Data (arrow projects over_base)
open BoundaryFamily (Mark)
variable {A R B:Type}[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
open BoundaryComponents (Label models put line dot domain)
open BoundarySum (Line)
variable {ι:Type}(I:Ideal R)(L:ι→Line B)
variable (u:∀k,T A R B →ₐ[B](L k).P.Ring)

open Branch (point fiber)
variable {S:Schemes.Space}(g:S⟶affine A)(f:affine B⟶S)(e:f≫g=map A B)
local notation "b" => pr₂ (p R g) f
local notation "l" => pullMap (p R g) f (j R g I)
local notation "F" => models L
variable {I L u}(D:Data I L u)
namespace Data
local notation "q" => whole I L u g f e
variable (x:Pt B)
include D
theorem identical (a b':Index L):test L u x (dot F x a)=test L u x (dot F x b') ↔ collision L u a b':=by
  constructor
  · intro ha
    rcases D.separates a b' with hu|⟨v,hv⟩
    · exact hu
    exact ((hv.map (atPt x)).ne_zero (by rw [map_sub,←at_dot,←at_dot,ha,sub_self])).elim
  intro ha
  exact AlgHom.ext fun v=>by rw [at_dot,at_dot,ha]

theorem detected (i:ι)(z:line F x i):
    test L u x (put F x i z) (D.branch i).c=0 ↔ ∃a,put F x i z=dot F x a:=by
  change atPt (atLabel L x i z) (u i _)=0 ↔ _
  rw [(D.branch i).hits]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨⟨i,a⟩,congrArg (put F x i) ((Branch.mark _ _ _).mp ha)⟩
  rintro ⟨⟨j',a⟩,ha⟩
  have h':i=j':=congrArg (fun z=>z.val.1) ha
  subst j'
  exact ⟨a,(Branch.mark _ _ _).mpr (Subtype.ext (congrArg (fun z=>z.val.2) ha))⟩

theorem only (i j':ι)(z:line F x i)(w:line F x j')
    (he:test L u x (put F x i z)=test L u x (put F x j' w))
    (hn:¬∃a,put F x i z=dot F x a):put F x i z=put F x j' w:=by
  have hu:=mt (D.detected x i z).mp hn
  have h':i=j':=by
    by_contra hi
    apply hu
    rw [he]
    change atPt (atLabel L x j' w) (u j' _)=0
    rw [D.avoids _ _ hi,map_zero]
  subst j'
  let d:=(D.branch i)
  have hv (t):atPt (atLabel L x i z) (u i t)=atPt (atLabel L x i w) (u i t):=DFunLike.congr_fun he t
  obtain ⟨v,hv'⟩:=d.conductor (L i).P.t
  have ht:=hv v
  rw [hv',map_mul,map_mul,←hv d.c] at ht
  have ht':coord (L i).P (atLabel L x i z)=coord (L i).P (atLabel L x i w):=mul_left_cancel₀ hu ht
  change coord (L i).P (MarkedScheme.lift _ _)=coord (L i).P (MarkedScheme.lift _ _) at ht'
  rw [MarkedScheme.coord_lift,MarkedScheme.coord_lift] at ht'
  exact congrArg (put F x i) (Subtype.ext ht')

theorem same (z w:domain F x): q x z=q x w ↔ z=w ∨
    ∃a b',z=dot F x a ∧ w=dot F x b' ∧ collision L u a b':=by
  rw [same_iff]
  constructor
  · intro he
    by_cases hz:∃a,z=dot F x a
    · by_cases hw:∃a,w=dot F x a
      · obtain ⟨a,rfl⟩:=hz
        obtain ⟨a',rfl⟩:=hw
        exact .inr ⟨a,a',rfl,rfl,(D.identical _ _ _).mp he⟩
      exact .inl (D.only x w.val.1 z.val.1 ⟨w.val.2,w.prop⟩ ⟨z.val.2,z.prop⟩ he.symm hw).symm
    exact .inl (D.only x z.val.1 w.val.1 ⟨z.val.2,z.prop⟩ ⟨w.val.2,w.prop⟩ he hz)
  rintro (rfl|⟨_,_,rfl,rfl,h₁⟩)
  · rfl
  exact (D.identical _ _ _).mpr h₁
end Data

end d54same

/-!
## A labeled finite cover of the geometric pair
-/

section d54cover

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
open BoundaryAffine (T map h k marked right p j second relative bijective)
open BoundaryAffine.Data (arrow projects over_base)
open BoundaryFamily (Mark)
variable {A R B:Type}[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
open BoundaryComponents (Label models put line dot domain)
open BoundarySum (Line)
variable {ι:Type}(I:Ideal R)(L:ι→Line B)
variable (u:∀k,T A R B →ₐ[B](L k).P.Ring)

open Branch (point fiber)
variable {S:Schemes.Space}(g:S⟶affine A)(f:affine B⟶S)(e:f≫g=map A B)
local notation "b" => pr₂ (p R g) f
local notation "l" => pullMap (p R g) f (j R g I)
local notation "F" => models L
variable {I L u}(D:Data I L u)
namespace Data
local notation "q" => whole I L u g f e
variable (x:Pt B)
include D in
theorem picks (z:domain F x):(q x z).val∈range (along l) ↔ ∃a,z=dot F x a ∧ retained I L u a:=by
  constructor
  · intro hz
    rcases z with ⟨⟨i,t⟩,ht⟩
    obtain ⟨v,hv,hM⟩:=((D.branch i).selects g f e x ⟨t,ht⟩).mp hz
    exact ⟨⟨i,v⟩,congrArg (put F x i) hv,hM⟩
  rintro ⟨⟨i,v⟩,rfl,h⟩
  exact ((D.branch i).selects g f e x _).mpr ⟨v,rfl,h⟩

variable [Fintype ι][Smooth (affine B).hom]
include D in
theorem surjective:Surjective (q x):=by
  intro z
  obtain ⟨t,ht⟩:=(bijective (second R g f e)).2 z.val
  obtain ⟨i,v,hv⟩:=D.onto t
  let M:=(L i).M
  have hd:along (arrow (u:=u i) g f e) v=z.val:=by
    rw [arrow,Schemes.along_comp,comp_apply,hv,ht]
  have hk:base (L i).P v=x:=by rw [←Branch.base_eq (u i) g f e,hd];exact z.prop
  let w:(MarkedScheme.actual M).bundle.space x:=⟨v,hk⟩
  refine ⟨put F x i (MarkedScheme.homeo M x w),Subtype.ext ?_⟩
  change along (arrow (u:=u i) g f e) ((MarkedScheme.homeo M x).symm (MarkedScheme.homeo M x w)).val=_
  rw [Homeomorph.symm_apply_apply]
  exact hd

variable [TopologicalSpace ι][DiscreteTopology ι]

def cover:BoundaryComponents.Cover L b l where
  f:=q
  proper:=BoundaryComponents.proper F (every I L u g f e) (fun i=>(D.branch i).proper g f e)
  onto x:=D.surjective g f e x
  collision _:=collision L u
  retained _:=retained I L u
  constant _:=.of_forall fun _=>⟨rfl,rfl⟩
  same:=D.same g f e
  picks:=D.picks g f e
end Data

end d54cover

end
end SharpPeriods.BoundaryAtlas
