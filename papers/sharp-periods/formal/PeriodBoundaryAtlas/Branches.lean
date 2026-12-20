module

public import PeriodBoundaryAffine.Theorem
public import PeriodBoundaryUnion.Sites

@[expose] public section

/-!
# Proper local normalizations and the inverse image of the relative set
-/

namespace SharpPeriods.BoundaryAtlas

open Set Function Filter Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Conductor and auxiliary marks on a single branch
-/

section d54branch

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
open BoundaryAffine (T map h k marked right p j second relative bijective)
open BoundaryAffine.Data (arrow projects over_base)
open BoundaryFamily (Mark)
variable {A R B:Type}[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
variable (I:Ideal R){n m:ℕ}{P:Poles B n}(M:Marks P m)(u:T A R B →ₐ[B]P.Ring)
structure Branch where
  finite:u.toRingHom.Finite
  c:T A R B
  conductor:∀v,∃b,u b=u c*v
  small:∃v∈I,k u v ∣ u c
  divides:MarkedScheme.polynomial M ∣ u c
  power:∃d:ℕ,u c ∣ MarkedScheme.polynomial M ^ d
  tests:∀i,marked I M u i ∨ ∃v∈I,IsUnit (M.eval (k u v) i)

variable {I M u}(D:Branch I M u)
open BoundaryFamily (Mark)
namespace Branch
theorem hits (z:Pt P.Ring):atPt z (u D.c)=0 ↔ ∃i,Mark M z i:=by
  rw [←BoundaryFamily.hits]
  constructor
  · intro hz
    obtain ⟨d,hd⟩:=D.power
    have he:=map_dvd (atPt z) hd
    rw [hz,map_pow,zero_dvd_iff] at he
    exact eq_zero_of_pow_eq_zero he
  intro hz
  have he:=map_dvd (atPt z) D.divides
  rw [hz,zero_dvd_iff] at he
  exact he

variable (x y:Pt P.Ring)
include D in
theorem picks:along (specMap (k u)) x ∈ range (along (Schemes.cut I)) ↔
    ∃i,Mark M x i ∧ marked I M u i:=by
  have h: along (specMap (k u)) x=specMap ((atPt x).comp (k u)):=by
    rw [Schemes.spec_comp (atPt x) (k u),show specMap (atPt x)=x from (Schemes.affineHomeo _).apply_symm_apply x];rfl
  rw [h]
  change specMap _∈DeligneModification.mark _ ↔ _
  rw [DeligneNormalization.cut_iff]
  constructor
  · intro e
    obtain ⟨v,hv,ha⟩:=D.small
    have b:=map_dvd (atPt x) ha
    rw [show atPt x (k u v)=0 from e hv, zero_dvd_iff] at b
    obtain ⟨i,hi⟩:=(D.hits _).mp b
    refine ⟨i,hi,?_⟩
    rcases D.tests i with a|⟨w,hw,he⟩
    · exact a
    exact ((he.map (atPt (base P x))).ne_zero ((BoundaryFamily.marked _ _ hi _).symm.trans (e hw))).elim
  rintro ⟨i,hi,h'⟩ v hv
  change atPt x (k u v)=0
  rw [BoundaryFamily.marked _ _ hi,h' v hv,map_zero]
end Branch

end d54branch

/-!
## Lifting a point of the image by integrality
-/

section d54lying

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
open BoundaryAffine (T map h k marked right p j second relative bijective)
open BoundaryAffine.Data (arrow projects over_base)
open BoundaryFamily (Mark)
variable {A R B:Type}[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
theorem lying {C D:Type}[CommRing C][CommRing D][Algebra ℂ C][Algebra ℂ D]
    [Algebra.FiniteType ℂ D](f:C→ₐ[ℂ]D)(g:C→ₐ[ℂ]ℂ)(hi:RingHom.ker f≤RingHom.ker g)(h:f.toRingHom.Finite) :
    specMap g∈range (along (specMap f)):=by
  let _:=f.toRingHom.toAlgebra
  let _ : Module.Finite C D:=h
  let J:=RingHom.ker g
  let _ : J.IsPrime:=RingHom.ker_isPrime g
  obtain ⟨Q,_,hQ,eQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral J (⊥ : Ideal D)
    hi
  obtain ⟨K,hK,s⟩:=Q.exists_le_maximal hQ.ne_top
  obtain ⟨v,hv⟩:=AlgebraicBundleFree.complex_quotient K
  have zero {r:C}(hr:g r=0) : v (f r)=0 := by
    change f r∈RingHom.ker v
    rw [hv]
    apply s
    change r∈Ideal.under C Q
    rw [eQ];exact hr
  have he:v.comp f=g:=by
    apply AlgHom.ext
    intro r
    have a:=zero (r:=r-algebraMap ℂ C (g r)) (by rw [map_sub,g.commutes];exact sub_self _)
    rw [map_sub,map_sub,f.commutes,v.commutes] at a
    exact sub_eq_zero.mp a
  exact ⟨specMap v,(Schemes.spec_comp v f).symm.trans (congrArg specMap he)⟩

end d54lying

/-!
## Finite maps detecting the reduced support and all marking collisions
-/

section d54data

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
abbrev Index := Label (fun k=>(L k).m)
abbrev val (l:Index L)(v:T A R B):=(L l.1).M.eval (u l.1 v) l.2
abbrev collision (a b:Index L):=∀v,val L u a v=val L u b v
abbrev retained (l:Index L):=marked I (L l.1).M (u l.1) l.2

/-- Algebraic data on all the components of a normalization simultaneously. -/
structure Data where
  branch:∀i,Branch I (L i).M (u i)
  nil:(⨅i,RingHom.ker (u i))≤(⊥:Ideal (T A R B)).radical
  avoids:∀i j,i≠j→u j (branch i).c=0
  separates:∀i j,collision L u i j ∨ ∃v,IsUnit (val L u i v-val L u j v)

variable {L I u}(D:Data I L u)
namespace Data
include D in
theorem onto [Fintype ι][Smooth (affine B).hom](y:Pt (T A R B)):
    ∃i,y∈range (along (specMap (h (u i)))):=by
  obtain ⟨s,rfl⟩:=(Schemes.affineHomeo _).surjective y
  let J:=RingHom.ker s
  let _ : J.IsPrime:=RingHom.ker_isPrime s
  have ha:(⊥:Ideal (T A R B)).radical≤J:=
    (Ideal.radical_mono bot_le).trans (Ideal.IsPrime.radical (inferInstance:J.IsPrime)).le
  obtain ⟨i,h'⟩:=BoundaryUnion.contains _ J (D.nil.trans ha)
  have:=(L i).P.smooth
  have :Algebra.FiniteType ℂ (L i).P.Ring:=Algebra.FiniteType.trans (MarkedVariation.finite_base (B:=B)) inferInstance
  exact ⟨i,lying (h (u i)) s h' (D.branch i).finite⟩
end Data

end d54data

/-!
## Proper local normalizations and the inverse image of the relative set
-/

section d54fiber

open scoped Classical TensorProduct Schemes AlgebraicGeometry AffineRings RelativeBetti.Geometric
open Schemes (affine specMap along Point Character pr₁ pr₂ pullMap)
open DeligneKummer (Poles Marks)
open MarkedScheme (Pt atPt model base coord)
open BoundaryAffine (T map h k marked right p j second relative bijective)
open BoundaryAffine.Data (arrow projects over_base)
open BoundaryFamily (Mark)
variable {A R B:Type}[CommRing A][CommRing R][CommRing B][Algebra ℂ A][Algebra ℂ R][Algebra ℂ B]
  [Algebra A R][Algebra A B][IsScalarTower ℂ A R][IsScalarTower ℂ A B]
variable (I:Ideal R){n m:ℕ}{P:Poles B n}(M:Marks P m)(u:T A R B →ₐ[B]P.Ring)
open BoundaryCurves (source target)
open MarkedScheme (lift insert)
variable {S:Schemes.Space}(g:S⟶affine A)(f:affine B⟶S)(e:f≫g=map A B)
local notation "a" => arrow (u:=u) g f e
local notation "b" => pr₂ (p R g) f
local notation "l" => pullMap (p R g) f (j R g I)
variable [Smooth (affine B).hom]
namespace Branch
omit [Smooth (affine B).hom] in
theorem base_eq (x:Pt P.Ring):along b (along a x)=base P x:=
  (congrFun (Schemes.along_comp a b).symm x).trans (congrArg (fun s=>along s x) (over_base (u:=u) g f e))

abbrev point (x:Pt B)(z:(model M).bundle.space x):=lift M (MarkedScheme.insert M x z)

def fiber:BoundaryPinching.Hom (model M).bundle (RelativeBetti.family b l).bundle:=
  fun x z=>⟨along a (point M x z),(base_eq u g f e _).trans (MarkedScheme.base_lift M _)⟩

variable {I M u}(D:Branch I M u)
include D in
theorem proper:IsProperMap (BoundaryPinching.total (fiber I M u g f e)):=by
  let _:=MarkedScheme.finite (P:=P)
  have hb:BoundaryPinching.total (fiber I M u g f e)=target b l ∘ along a ∘ source M:=by
    funext z
    apply (target b l).symm.injective
    rfl
  have :IsFinite (specMap (h u)).left:=(IsFinite.SpecMap_iff _).mpr D.finite
  have :UniversallyClosed (a).left:=by
    change UniversallyClosed ((specMap (h u)).left ≫ (second R g f e).left)
    infer_instance
  rw [hb]
  exact (target b l).isProperMap.comp ((RelativeBetti.BaseChange.Ultra.proper a).comp (source M).isProperMap)

omit [Smooth (affine B).hom] in
theorem mark (x:Pt B)(z:(model M).bundle.space x)(v:Fin (m+1)):
    Mark M (point M x z) v ↔ z=((model M).distinct x).mark v:=by
  rw [Subtype.ext_iff]
  unfold Mark point
  rw [MarkedScheme.coord_lift,MarkedScheme.base_lift]
  rfl

omit [Smooth (affine B).hom] in
include D in
theorem selects (x:Pt B)(z:(model M).bundle.space x):
    (fiber I M u g f e x z).val∈range (along l) ↔ ∃v,z=((model M).distinct x).mark v ∧ marked I M u v:=by
  rw [relative,show j R g I=pullMap (map A R) g (Schemes.cut I) from rfl,relative]
  have h₁:=congrArg (fun s=>along s (point M x z)) (projects (u:=u) g f e)
  rw [Schemes.along_comp (arrow (u:=u) g f e), Schemes.along_comp (pr₁ (p R g) f),comp_apply,comp_apply] at h₁
  change along _ (along _ (along a _))∈_ ↔ _
  rw [h₁,D.picks]
  simp only [mark]
end Branch

end d54fiber

end
end SharpPeriods.BoundaryAtlas
