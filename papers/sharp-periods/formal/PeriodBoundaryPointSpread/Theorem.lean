module

public import PeriodBoundaryPointSpread.Transfer

@[expose] public section

/-!
# Generic construction from the geometric fiber alone
-/

namespace SharpPeriods.BoundaryPointSpread

open Set Function Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## The generic rational components on the complement of the marking
-/

section d74remove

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

variable [IsDomain A]
local notation "Y" => T A R A
local notation "K" => mark A R A I
local notation "P" => support K
local notation "J" => retained Y K
local notation "E" => FieldOf A
def Local (s:A):Prop:=∃(_:Smooth (affine (Localization.Away s)).hom),Result A R I (principal s)

theorem remove (v:Off E (mark A R E I)):∃d:A,d≠0 ∧ ∀s,d∣s→s≠0→Local A R I s:=by
  have :Module.Flat A (FractionRing A):=IsLocalization.flat _ (nonZeroDivisors A)
  have :Module.Flat A E:=Module.Flat.trans A (FractionRing A) E
  have w:=BoundarySupport.reindex A R E I A v
  have h:=BoundarySupport.obtain_data A Y E K w
  obtain ⟨d,hd,t⟩:=augmented (C:=A) J h
  obtain ⟨c,hc,k⟩:=stable A R I (map A A)
  refine ⟨d*c,mul_ne_zero hd hc,fun s hs ht=>?_⟩
  obtain ⟨u,z⟩:=t s ((dvd_mul_right ..).trans hs) ht
  have e:map A A=𝟙 _:=by
    apply Over.OverMorphism.ext
    exact Spec.map_id _
  rw [e,Category.comp_id] at z
  have l:=realize A R I A (principal s) (k s ((dvd_mul_left ..).trans hs)) z.1 z.2
  refine ⟨u,?_⟩
  rwa [e,Category.comp_id] at l

end d74remove

/-!
## Generic construction from the geometric fiber alone
-/

section d74gen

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
variable (C:Type)[CommRing C][Algebra ℂ C][Algebra.FiniteType ℂ C][IsDomain C]
    [Algebra A C][IsScalarTower ℂ A C]
local notation "Z" => T A R C
local notation "V" => mark A R C I
local notation "E" => FieldOf C
local notation "J" => add C Z E V

def Generic:Prop:=Good E (mark A R E I)
def Prepared:Prop:=∃r:C,r≠0 ∧ ∀s,r∣s → s≠0 → ∃(_:Smooth (affine (Localization.Away s)).hom),
  All R (principal s≫map A C) I

theorem openAt (v:Generic A R I C):Prepared A R I C:=by
  have :Module.Flat C (FractionRing C):=IsLocalization.flat _ (nonZeroDivisors C)
  have :Module.Flat C E:=Module.Flat.trans C (FractionRing C) E
  have w:=BoundaryPointBranches.remove C Z E V (BoundaryPointBranches.reindex A R E I C v)
  obtain ⟨d,hd,h⟩:=remove C Z J w
  have a (v:E):IsAlgebraic C v:=(IsFractionRing.isAlgebraic_iff C (FractionRing C) E).mpr (Algebra.IsAlgebraic.isAlgebraic v)
  obtain ⟨c,hc,e⟩:=BoundaryPointLocus.extra C Z E a
  obtain ⟨u,hu,k⟩:=stable A R I (map A C)
  obtain ⟨l,hl,t⟩:=stable C Z V (𝟙 _)
  refine ⟨(d*c)*(u*l),mul_ne_zero (mul_ne_zero hd hc) (mul_ne_zero hu hl),fun s hs ht=>?_⟩
  have p:d*c∣s:=(dvd_mul_right ..).trans hs
  have q:u*l∣s:=(dvd_mul_left ..).trans hs
  obtain ⟨r,hr⟩:=h s ((dvd_mul_right ..).trans p) ht
  have m:=intrinsic A R I (map A C) s (k s ((dvd_mul_right ..).trans q))
  have n:=intrinsic C Z V (𝟙 _) s (t s ((dvd_mul_left ..).trans q))
  rw [Category.comp_id] at n
  have y:BoundaryRebase.Extras Z (principal s) V J:=fun z=>e _ (nonzero ((dvd_mul_left ..).trans p) z) V
  exact ⟨r,result _ _ _ _ (descend A R I C (principal s) J m n y hr)⟩

theorem points (h:∀y:Pt C,At A R I (along (map A C) y)):Generic A R I C:=by
  have t:=BoundaryPointBranches.test A R I C h E (BoundaryLefschetz.field C)
  rw [←BoundarySupport.right_eq] at t
  exact BoundaryPointBranches.of_reduce t

def Claims:Prop:=∀(A R C:Type)[CommRing A][CommRing R][CommRing C][Algebra ℂ A][Algebra ℂ R][Algebra ℂ C]
  [Algebra A R][Algebra A C][IsScalarTower ℂ A R][IsScalarTower ℂ A C]
  [Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ C][IsDomain C](I:Ideal R),
  ((∀y:Pt C,At A R I (along (map A C) y))→Generic A R I C) ∧
    (Generic A R I C→Prepared A R I C)

theorem verified:Claims:=by
  intro A R C _ _ _ _ _ _ _ _ _ _ _ _ _ _ I
  exact ⟨points A R I C,openAt A R I C⟩

end d74gen

end
end SharpPeriods.BoundaryPointSpread
