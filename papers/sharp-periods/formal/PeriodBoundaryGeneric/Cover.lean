module

public import PeriodBoundarySpreading.Theorem

@[expose] public section

/-!
# Embedding prescribed coefficients into a finite étale ring over a dense open
-/

namespace SharpPeriods.BoundaryGeneric

open Set Function CategoryTheory AlgebraicGeometry DeligneKummer

set_option autoImplicit false

noncomputable section

/-!
## Flat coefficients on the smooth principal locus
-/

section d44loc

variable (A B:Type)[CommRing A][CommRing B][Algebra ℂ A][Algebra ℂ B][Algebra A B][IsScalarTower ℂ A B] (r:A)
open BoundaryFinite (restrict Cover)
open BoundaryAffine (inc map)
open Schemes (affine specMap principal)
open scoped Classical Schemes

abbrev loc:=Localization.Away (inc A B r)
abbrev res:=restrict (inc A B) r

theorem res_eq (x:A):res A B r (algebraMap A (Localization.Away r) x)=algebraMap A (loc A B r) x:=
  (BoundaryFinite.loc A B r).commutes x
theorem over_base:specMap (res A B r)≫principal r=map A (loc A B r):=by
  change specMap _≫specMap _=_
  rw [←Schemes.spec_comp]
  exact congrArg specMap (AlgHom.ext (res_eq A B r))

theorem flat (h:Cover (res A B r)):Module.Flat A (loc A B r):=by
  let C:=Localization.Away r
  let D:=loc A B r
  let _ :Algebra C D:=(res A B r).toRingHom.toAlgebra
  have :IsScalarTower A C D:=IsScalarTower.of_algebraMap_eq fun x=>(res_eq A B r x).symm
  have :Algebra.Etale C D:=(HasRingHomProperty.Spec_iff (P:=@AlgebraicGeometry.Etale)).mp h.etale
  exact Module.Flat.trans A C D

variable {E:Type}[Field E][Algebra A E](j:B→ₐ[A]E)(hi:Injective j)(hu:IsUnit (j (inc A B r)))
def lift:loc A B r →ₐ[A]E:=IsLocalization.Away.liftAlgHom (inc A B r) hu
theorem lift_eq (b:B):lift A B r j hu (algebraMap B (loc A B r) b)=j b:=IsLocalization.Away.lift_eq _ hu b
include hi in
theorem faithful:Injective (lift A B r j hu):=by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨n,v,hv⟩:=IsLocalization.Away.surj (inc A B r) x
  have e:v=0:=hi (by rw [←lift_eq A B r j hu,←hv,map_mul,hx,zero_mul,map_zero])
  exact ((IsLocalization.Away.algebraMap_isUnit (inc A B r)).pow n).mul_left_eq_zero.mp (by rw [hv,e,map_zero])

end d44loc

/-!
## Embedding prescribed coefficients into a finite étale ring over a dense open
-/

section d44field

open scoped Classical Schemes TensorProduct AffineRings
open Schemes (affine principal specMap)
open BoundaryAffine (T Ready inc map)
open BoundaryFinite (restrict Cover DenseCover)
open BoundaryParameter (Rational Proper)
open BoundarySpreading (Base HasData)
variable {A R E:Type}[CommRing A][CommRing R][Field E]
  [Algebra ℂ A][Algebra ℂ R][Algebra ℂ E][Algebra A E][Algebra A R][IsScalarTower ℂ A E][IsScalarTower ℂ A R]
  [IsDomain A][Algebra (FractionRing A) E][IsScalarTower A (FractionRing A) E]
  [Algebra.IsAlgebraic (FractionRing A) E]

omit [Algebra ℂ A][Algebra ℂ E][IsScalarTower ℂ A E][Algebra.IsAlgebraic (FractionRing A) E] in
theorem incl :Injective (algebraMap A E):=by
  rw [IsScalarTower.algebraMap_eq A (FractionRing A) E]
  exact (algebraMap (FractionRing A) E).injective.comp (IsFractionRing.injective A _)

variable [Algebra.FiniteType ℂ A] (w:Finset E)
structure Packet (r:A) where
  U:Base A E
  contains:(w:Set E)⊆range U.f
  flat:Module.Flat A U.B
  f:Localization.Away r→ₐ[ℂ]U.B
  cover:Cover f
  target:Smooth (affine (Localization.Away r)).hom
  source:Smooth (affine U.B).hom
  diagram:specMap f≫principal r=map A U.B

theorem packet:∃r:A,r≠0 ∧ ∀s,r∣s → s≠0 → Nonempty (Packet w s):=by
  let B:=Algebra.adjoin A (w:Set E)
  have hf:Algebra.FiniteType A B:=B.fg_iff_finiteType.mp ⟨w,rfl⟩
  have : Algebra.FiniteType ℂ B:=Algebra.FiniteType.trans (S:=A) inferInstance hf
  let g:=inc A B
  let j:=B.val
  obtain ⟨r,hr,h⟩:=BoundaryFinite.verified.field g j.toRingHom Subtype.val_injective j.commutes
  refine ⟨r,hr,fun s hs ht=>?_⟩
  obtain ⟨h₁,h₂,h₃,_⟩:=h s hs ht
  have hu:IsUnit (j (inc A B s)):=isUnit_iff_ne_zero.mpr (show algebraMap A E s≠0 from (map_ne_zero_iff _ incl).mpr ht)
  let U:Base A E:={B:=loc A B s,f:=lift A B s j hu,inj:=faithful A B s j Subtype.val_injective hu}
  refine ⟨⟨U,?_,flat _ _ _ h₁,res A B s,h₁,h₂,h₃,over_base A B s⟩⟩
  intro a ha
  exact ⟨_,lift_eq A B s j hu (⟨a,Algebra.subset_adjoin ha⟩:B)⟩

end d44field

end
end SharpPeriods.BoundaryGeneric
