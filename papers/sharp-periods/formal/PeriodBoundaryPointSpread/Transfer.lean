module

public import PeriodBoundaryDegrees.Theorem
public import PeriodBoundaryRebase.Theorem

@[expose] public section

/-!
# The intrinsic comparison and vanishing through all the modifications
-/

namespace SharpPeriods.BoundaryPointSpread

open Set Function Topology CategoryTheory AlgebraicGeometry

set_option autoImplicit false

noncomputable section

/-!
## Simultaneous Betti stability over every smaller principal open
-/

section d74st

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

variable {C:Type}[CommRing C][Algebra ℂ C][IsDomain C][Algebra.FiniteType ℂ C]
theorem choose {H:Set (affine C).left→Prop}(h:Selectable H):
    ∃r:C,r≠0 ∧ ∀s,r∣s → H (range (principal s).left):=by
  have:=Algebra.FiniteType.isNoetherianRing ℂ C
  obtain ⟨W,hW,⟨z,hz,_⟩,v⟩:=h univ ⟨(⟨⊥,inferInstance⟩:PrimeSpectrum C),mem_univ _⟩
  obtain ⟨K,e⟩:=Schemes.finite_basic (show IsOpen (W:Set (PrimeSpectrum C)) from hW)
  obtain ⟨a,ha,h'⟩:=(e z).mp hz
  refine ⟨a,fun b=>h' (b.symm ▸ z.asIdeal.zero_mem),fun s t=>v _ (fun x hx=>⟨?_ ,mem_univ _⟩)⟩
  rw [Schemes.principal_range] at hx
  refine (e x).mpr ⟨a,ha,fun hv=>hx ?_⟩
  obtain ⟨b,rfl⟩:=t
  exact x.asIdeal.mul_mem_right _ hv

def SupportsOver (f:affine C⟶affine A) (s:C):=Supports (map A R) (cut I) (range (principal s≫f).left)
theorem stable (f:affine C⟶affine A):∃r:C,r≠0 ∧ ∀s,r∣s → SupportsOver A R I f s:=by
  obtain ⟨r,hr,t⟩:=choose (BoundaryOff.image f.left.continuous (RelativeBetti.Geometric.selectable (map A R) (cut I)))
  exact ⟨r,hr,fun s hs=>by rw [SupportsOver,RelativeBetti.Geometric.range_comp_left];exact t s hs⟩

omit [Algebra.FiniteType ℂ R][Algebra.FiniteType ℂ A][IsDomain C] in
theorem intrinsic (f:affine C⟶affine A)(s:C)[Smooth (affine (Localization.Away s)).hom](h:SupportsOver A R I f s):
    Stable R (principal s≫f) I:=RelativeBetti.Local.stable _ _ (h.restricted _ _ _ Subset.rfl)

omit [IsDomain C][Algebra.FiniteType ℂ C] in
theorem nonzero {a s:C}(h:a∣s)(z:Pt (Localization.Away s)):atPt (along (principal s) z) a≠0:=by
  change atPt (along (specMap (Schemes.localize s)) z) a≠0
  rw [MarkedScheme.along]
  exact ((IsLocalization.Away.isUnit_of_dvd (S:=Localization.Away s) s h).map (atPt z)).ne_zero

end d74st

/-!
## Higher cohomology under geometric generic specialization
-/

section d74aug

open BoundarySpreading
open BoundarySpreadUnion (spread)
open BoundaryVanish (Higher)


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
open BoundaryAffine (map)
open BoundaryAtlas (Ready)
open BoundaryStrata (lower lift_tensor)
variable [IsDomain C][Algebra (FractionRing C) E][IsScalarTower C (FractionRing C) E]
  [Algebra.IsAlgebraic (FractionRing C) E][Algebra.FiniteType ℂ C][Algebra.FiniteType ℂ R](I:Ideal R)

def On (s:C):=∃(_:Smooth (affine (Localization.Away s)).hom),
  Ready R (principal s≫map A C) I ∧ ∀x,Higher (BoundaryAffine.site R (principal s≫map A C) I x).marking

theorem augmented (h:BoundaryBranches.Presentation A R E I):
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
  obtain ⟨ι,a',_,_,⟨D⟩⟩:=hw L U.contains v
  let _:=a'
  have :Smooth (affine L.B).hom:=U.source
  have:=U.target
  let F:affine L.B ⟶ affine (Localization.Away s):=specMap U.f
  have :IsFinite F.left:=U.cover.finite
  have :AlgebraicGeometry.Etale F.left:=U.cover.etale
  have a:specMap U.f≫principal s≫map A C=map A L.B:=by
    rw [←Category.assoc,U.diagram]
    exact (Schemes.spec_comp _ _).symm

  refine ⟨U.target,BoundaryAtlas.ready (B:=L.B) (principal s≫map A C) F a U.cover.onto D,?_⟩
  let _ : TopologicalSpace ι:=⊥
  let _ : DiscreteTopology ι:=⟨rfl⟩
  intro y
  obtain ⟨x,rfl⟩:=BoundaryDescent.onto F U.cover.onto y
  let z:=D.actual (principal s≫map A C) F a x
  exact BoundaryVanish.covered z.cover BoundaryUnion.Model.inside

end d74aug

/-!
## The intrinsic comparison and vanishing through all the modifications
-/

section d74res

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
open BoundaryAffine (site)
variable {S:Schemes.Space}[Smooth S.hom][CompactSpace S.left][IsSeparated S.hom](g:S⟶affine A)

def Result:Prop:=Realized R g I ∧ ∀y,Higher (site R g I y).marking

omit [IsSeparated S.hom] in
theorem result (h:Result A R I g):All R g I:=by
  apply BoundaryDegrees.assemble R g I h.1
  intro x k
  have t:(site R g I x).marking=BoundaryRecognition.mark R I (along g x):=BoundaryIntrinsic.marking ..
  have v:Higher (BoundaryRecognition.mark R I (along g x)):=t ▸ h.2 x
  have:=v k
  exact (RelativeBetti.backward (k+2) (BoundaryRecognition.iso R I (along g x))).symm.injective.subsingleton

variable (C:Type)[CommRing C][Algebra ℂ C][Algebra.FiniteType ℂ C][Algebra A C][IsScalarTower ℂ A C](f:S⟶affine C)
local notation "Z" => T A R C
local notation "V" => mark A R C I
local notation "P" => support V
local notation "K" => retained Z V
local notation "G" => f≫map A C

omit [Algebra.FiniteType ℂ A] in
theorem realize (h:Supports (map A R) (cut I) (range (f≫map A C).left))(v:BoundaryAtlas.Ready P f K)
    (u:∀y,Higher (site P f K y).marking):Result A R I G:=by
  have q:BoundaryOff.Prepared A R I G:=
    ⟨C,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,f,rfl,v⟩
  refine ⟨BoundaryIntrinsic.computes R G I (BoundaryOff.finish A R I G q h),?_⟩
  intro y
  exact BoundaryVanish.peel (R:=Q R (along G y)) (S:=Q P (along f y)) (BoundaryIntrinsic.peel (A:=A) f I y) (u y)

theorem descend (J:Ideal Z)(t:Stable R G I)(u:Stable Z f V)
    (v:BoundaryRebase.Extras Z f V J)(h:Result C Z J f):Result A R I G:=by
  refine ⟨BoundaryRebase.verified f I J t u v h.1,?_⟩
  intro y
  exact BoundaryVanish.peel (R:=Q R (along G y)) (S:=Q Z (along f y)) (BoundaryRebase.peel (A:=A) f I y) ((BoundaryRebase.more Z f V J v y).smaller (h.2 y))

end d74res

end
end SharpPeriods.BoundaryPointSpread
