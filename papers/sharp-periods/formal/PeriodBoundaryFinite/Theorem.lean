module

public import PeriodBoundaryFinite.Open

@[expose] public section

/-!
# Generically finite maps tested in a common algebraic field extension
-/

namespace SharpPeriods.BoundaryFinite

open Set Function Filter Topology

set_option autoImplicit false

noncomputable section

/-!
## Generic finite covers on an integral affine base
-/

section d40scheme

open AlgebraicGeometry CategoryTheory GeometricPeriods
open scoped Schemes Classical
open Schemes (affine specMap)
variable {A B:Type}[CommRing A][CommRing B][Algebra ℂ A][Algebra ℂ B](g:A→ₐ[ℂ]B)

structure Cover : Prop where
  finite : IsFinite (specMap g).left
  etale : AlgebraicGeometry.Etale (specMap g).left
  onto : Function.Surjective (specMap g).left

theorem surjective (h:Injective g)(hg:g.toRingHom.Finite):Function.Surjective (specMap g).left:=by
  let _:=g.toRingHom.toAlgebra
  have : Module.Finite A B:=hg
  intro x
  change PrimeSpectrum A at x
  have he:(⊥:Ideal B).comap (algebraMap A B)≤x.asIdeal:=by
    intro b hb
    exact (map_eq_zero_iff g h).mp hb ▸ x.asIdeal.zero_mem
  obtain ⟨Q,_,hQ,eQ⟩:=Ideal.exists_ideal_over_prime_of_isIntegral x.asIdeal (⊥:Ideal B) he
  exact ⟨(⟨Q,hQ⟩:PrimeSpectrum B),PrimeSpectrum.ext eQ⟩

theorem covers (h:Injective g)(hg:g.toRingHom.Finite)(he:g.toRingHom.Etale): Cover g:=
  ⟨(IsFinite.SpecMap_iff _).mpr hg,(HasRingHomProperty.Spec_iff (P:=@AlgebraicGeometry.Etale)).mpr he,
    surjective g h hg⟩

abbrev restrict (r:A):=Localization.awayMapₐ g r
def Algebraic:=letI:=g.toRingHom.toAlgebra;Algebra.IsAlgebraic A B

variable [IsDomain A][IsDomain B][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ B]
theorem open_cover (hi:Injective g)(ha:Algebraic g):
    ∃r:A,r≠0 ∧ ∀s:A,r∣s → s≠0 → Cover (restrict g s):=by
  let _:=g.toRingHom.toAlgebra
  have : IsScalarTower ℂ A B:=IsScalarTower.of_algebraMap_eq fun x=>(g.commutes x).symm
  have : FaithfulSMul A B:=(faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have:=Algebra.FiniteType.isNoetherianRing ℂ A
  have:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ A B
  have : Algebra.FinitePresentation A B:=Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.IsAlgebraic A B:=ha
  have : CharZero A:=⟨fun m n e=>Nat.cast_injective ((algebraMap ℂ A).injective (by simpa only [map_natCast] using e) : (m:ℂ)=n)⟩
  obtain ⟨r,hr,h⟩:=above A B
  refine ⟨r,hr,fun s hs ht=>?_⟩
  obtain ⟨a,b,c⟩:=h s hs ht
  exact covers _ c a b

end d40scheme

/-!
## A single open independent of the pairs and mixed systems
-/

section d40univ

open AlgebraicGeometry CategoryTheory GeometricPeriods
open scoped Schemes Classical
open Schemes (affine specMap)
variable {A B:Type}[CommRing A][CommRing B][Algebra ℂ A][Algebra ℂ B](g:A→ₐ[ℂ]B)

def All : Prop:= ∀ [Smooth (affine A).hom][Smooth (affine B).hom]
    {P:Pair (affine A)}{Q:Pair (affine B)}{l:ℕ}{k:ℕ→ℤ}
    (C:GeometricComparison.Compatible P Q (specMap g))(T:MixedFlags.System Q l k)
    {d s:ℤ}(D:PerversePeriods.Realization P d)(E:PerversePeriods.Realization Q s),
    MixedInverseImage.Rational C → MixedFlags.Accepted T E →
      (BoundaryDescent.Invariant C T ↔ ∃S,BoundaryTrace.Result C T D E S)

theorem universal (hg:Cover g):All g:=by
  have:=hg.etale
  have:=hg.finite
  intro _ _ _ _ _ _ C T _ _ D E a b
  exact BoundaryTrace.criterion C T D E hg.onto a b

variable [IsDomain A][IsDomain B][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ B]

def DenseCover (r:A):=r≠0 ∧ ∀s:A,r∣s → s≠0 →
  Cover (restrict g s) ∧ Smooth (affine (Localization.Away s)).hom ∧
    Smooth (affine (Localization.Away (g s))).hom ∧ All (restrict g s)

theorem generic_cover (hi:Injective g)(ha:Algebraic g):∃r,DenseCover g r:=by
  obtain ⟨r,hr,t⟩:=open_cover g hi ha
  obtain ⟨b,hb,z⟩:=SpecializationStrata.generic_smooth A
  refine ⟨r*b,mul_ne_zero hr hb,fun s hs ht=>?_⟩
  have e:=t s ((dvd_mul_right _ _).trans hs) ht
  have:=e.etale
  have :Algebra.IsStandardSmooth ℂ (Localization.Away s):=by
    obtain ⟨d,rfl⟩:=(dvd_mul_left b r).trans hs
    exact SmoothProj.Pair.Good.product z d
  have : Smooth (affine (Localization.Away s)).hom:=(HasRingHomProperty.Spec_iff (P:=@Smooth)).mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  have : Smooth (affine (Localization.Away (g s))).hom:=by rw [←(specMap (restrict g s)).w];infer_instance
  exact ⟨e,inferInstance,inferInstance,universal _ e⟩

end d40univ

/-!
## Generically finite maps tested in a common algebraic field extension
-/

section d40theorem

open AlgebraicGeometry CategoryTheory GeometricPeriods
open scoped Schemes Classical
open Schemes (affine specMap)
variable {A B:Type}[CommRing A][CommRing B][Algebra ℂ A][Algebra ℂ B](g:A→ₐ[ℂ]B)

variable [IsDomain A]{E:Type}[Field E][Algebra A E][Algebra (K A) E][IsScalarTower A (K A) E]
  [Algebra.IsAlgebraic (K A) E](t:B→+*E)(hi:Injective t)(ht:∀x,t (g x)=algebraMap A E x)
include t hi ht in
theorem in_field : Injective g ∧ Algebraic g:=by
  have h:Injective (algebraMap A E):=by
    rw [IsScalarTower.algebraMap_eq A (K A) E]
    exact (algebraMap (K A) E).injective.comp (IsFractionRing.injective _ _)
  refine ⟨fun _ _ e=>h (by rw [←ht,←ht,e]),?_⟩
  let _:=g.toRingHom.toAlgebra
  let F:B→ₐ[A]E:=⟨t,ht⟩
  refine ⟨fun b=>?_⟩
  have hb:IsAlgebraic A (F b):=(IsFractionRing.isAlgebraic_iff A (K A) E).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨p,hp,e⟩:=hb
  exact ⟨p,hp,hi (by change F (Polynomial.aeval b p)=F 0;rw [←Polynomial.aeval_algHom_apply,map_zero,e])⟩

structure Claims : Prop where
  general : ∀{A B:Type}[CommRing A][CommRing B][Algebra ℂ A][Algebra ℂ B](g:A→ₐ[ℂ]B)
    [IsDomain A][IsDomain B][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ B],
    Injective g → Algebraic g → ∃r,DenseCover g r
  field : ∀{A B:Type}[CommRing A][CommRing B][Algebra ℂ A][Algebra ℂ B](g:A→ₐ[ℂ]B)
    [IsDomain A][Algebra.FiniteType ℂ A][Algebra.FiniteType ℂ B]
    {E:Type}[Field E][Algebra A E][Algebra (K A) E][IsScalarTower A (K A) E]
    [Algebra.IsAlgebraic (K A) E](t:B→+*E),Injective t → (∀x,t (g x)=algebraMap A E x) → ∃r,DenseCover g r

theorem verified : Claims where
  general:=@generic_cover
  field _ _ _ _ _ _ _ _ _ _ g hi ht:=by
    have:=hi.isDomain g
    obtain ⟨a,b⟩:=in_field _ g hi ht
    exact generic_cover _ a b

end d40theorem

end
end SharpPeriods.BoundaryFinite
