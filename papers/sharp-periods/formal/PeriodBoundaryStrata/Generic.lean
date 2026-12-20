module

public import PeriodBoundaryStrata.BaseChange

@[expose] public section

/-!
# A simultaneous open in every integral test base
-/

namespace SharpPeriods.BoundaryStrata

open Set Function Filter Topology DeligneKummer BoundarySpreading

set_option autoImplicit false

noncomputable section

/-!
## A smooth dense open in any integral test scheme over the base
-/

section d45packet

open scoped Classical TensorProduct
open BoundaryAffine (T right)
variable {A E R:Type}[CommRing A][Field E][CommRing R]
   [Algebra ℂ A][Algebra ℂ E][Algebra ℂ R][Algebra A E][Algebra A R]
   [IsScalarTower ℂ A E][IsScalarTower ℂ A R]
variable {C:Type}[CommRing C][Algebra A C][Algebra ℂ C][IsScalarTower ℂ A C]
   [Algebra C E][IsScalarTower A C E][IsScalarTower ℂ C E]
open BoundarySpreading (test)
open AlgebraicGeometry CategoryTheory
open scoped Schemes
open Schemes (affine specMap principal)
open BoundaryAffine (map Ready)
variable [IsDomain C][Algebra (FractionRing C) E][IsScalarTower C (FractionRing C) E]
  [Algebra.IsAlgebraic (FractionRing C) E][Algebra.FiniteType ℂ C][Algebra.FiniteType ℂ R](I:Ideal R)

def On (s:C):=∃(_:Smooth (affine (Localization.Away s)).hom),Ready R (principal s≫map A C) I

theorem openAt (h:BoundaryParameter.Presentation A R E I):
    ∃r:C,r≠0 ∧ ∀s,r∣s → s≠0 → On (A:=A) I s:=by
  obtain ⟨w,hw⟩:=spread I h
  have:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ A R
  have :Algebra.FiniteType ℂ (T A R C):=Algebra.FiniteType.trans (S:=C) inferInstance inferInstance
  have:=Algebra.FiniteType.isNoetherianRing ℂ (T A R C)
  obtain ⟨d,hd,hd'⟩:=BoundarySpreading.clear C (T A R C)
  obtain ⟨r,hr,e⟩:=BoundaryGeneric.packet (A:=C) w
  refine ⟨d*r,mul_ne_zero hd hr,fun s hs ht=>?_⟩
  obtain ⟨U⟩:=e s ((dvd_mul_left _ _).trans hs) ht
  let B:=U.U.B
  let L:=lower A U.U
  have hdv:IsUnit (algebraMap C B d):=by
    have eqn:U.f.comp (Schemes.localize s)=BoundaryAffine.inc C B:=by
      apply Schemes.spec_inj
      rw [Schemes.spec_comp]
      exact U.diagram
    change IsUnit (BoundaryAffine.inc C B d)
    rw [←eqn,AlgHom.comp_apply]
    exact (IsLocalization.Away.isUnit_of_dvd (S:=Localization.Away s) s ((dvd_mul_right _ _).trans hs)).map U.f
  have:=U.flat
  have v:=lift_tensor A R U.U (injects _ U.U.inj hd' hdv)
  obtain ⟨_,_,_,_,_,⟨D⟩⟩:=hw L U.contains v
  have :Smooth (affine L.B).hom:=U.source
  have:=U.target
  let F:affine L.B ⟶ affine (Localization.Away s):=specMap U.f
  have :IsFinite F.left:=U.cover.finite
  have :AlgebraicGeometry.Etale F.left:=U.cover.etale
  have a:specMap U.f≫principal s≫map A C=map A L.B:=by
    rw [←Category.assoc,U.diagram]
    exact (Schemes.spec_comp _ _).symm
  exact ⟨U.target,BoundaryAffine.ready (B:=L.B) (principal s≫map A C) F a U.cover.onto D⟩

end d45packet

/-!
## A simultaneous open in every integral test base
-/

section d45joint

open scoped Schemes Classical AlgebraicGeometry TensorProduct
open AlgebraicGeometry CategoryTheory
open Schemes (affine specMap principal)
open BoundaryAffine (T map Ready)
open BoundaryGeneric (FieldOf)
variable (A R:Type)[CommRing A][CommRing R][Algebra ℂ A][Algebra ℂ R]
  [Algebra A R][IsScalarTower ℂ A R] (J:Finset (Ideal R))

def Tests : Prop:=∀(C:Type)[CommRing C][Algebra ℂ C][IsDomain C][Algebra.FiniteType ℂ C]
    [Algebra A C][IsScalarTower ℂ A C],
    BoundaryParameter.Rational A R (FieldOf C) ∧ ∀I∈J,BoundaryParameter.Proper A R (FieldOf C) I

variable [Algebra.FiniteType ℂ R]{C:Type}[CommRing C][Algebra ℂ C][IsDomain C][Algebra.FiniteType ℂ C]
    [Algebra A C][IsScalarTower ℂ A C]

def Works {S:Schemes.Space}[Smooth S.hom][CompactSpace S.left](f:S⟶affine A):Prop:=
  Ready R f ⊤ ∧ ∀I∈J,Ready R f I

theorem jointly (h:Tests A R J):∃r:C,r≠0 ∧ ∀s,r∣s → s≠0 →
    ∃(_:Smooth (affine (Localization.Away s)).hom),Works A R J (principal s≫map A C):=by
  obtain ⟨h₁,h₂⟩:=h C
  let U:=insert (⊤:Ideal R) J
  have hp (v:U):BoundaryParameter.Proper A R (FieldOf C) v.val:=by
    rcases Finset.mem_insert.mp v.prop with a|a
    · rw [a];exact BoundaryParameter.absolute A R _ h₁
    exact h₂ _ a
  choose d hd e using fun v:U=>openAt (C:=C) v.val (BoundaryParameter.certificate A R _ v.val h₁ (hp v))
  refine ⟨∏v,d v,Finset.prod_ne_zero_iff.mpr (fun v _=>hd v),fun s hs ht=>?_⟩
  have p (v:U):On (A:=A) v.val s:=e v s ((Finset.dvd_prod_of_mem _ (Finset.mem_univ v)).trans hs) ht
  obtain ⟨m,t⟩:=p ⟨⊤,Finset.mem_insert_self ..⟩
  exact ⟨m,t,fun v hv=>(p ⟨v,Finset.mem_insert_of_mem hv⟩).choose_spec⟩

end d45joint

end
end SharpPeriods.BoundaryStrata
