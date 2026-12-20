module

public import PeriodDeligneSmoothCompletion
public import Mathlib.AlgebraicGeometry.Normalization

@[expose] public section

/-! # A generic affine chart of the actual scheme normalization -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGenericNormalization
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable (X:Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
abbrev field := X.functionField
abbrev source : Spec (field X)⟶X := X.fromSpecStalk (genericPoint X)
abbrev norm := (source X).normalization
abbrev map : norm X⟶X := (source X).fromNormalization
variable (U:X.Opens)
abbrev R := Γ(X,U)
abbrev B := Γ(Spec (field X),source X ⁻¹ᵁ U)
@[instance_reducible] def algebra : Algebra (R X U) (B X U) := ((source X).app U).hom.toAlgebra
attribute [local instance] algebra
abbrev ring := integralClosure (R X U) (B X U)
variable [Nonempty U]
theorem generic : genericPoint X∈U := (genericPoint_specializes (Classical.arbitrary U).val).mem_open
  U.isOpen (Classical.arbitrary U).prop
theorem whole : source X ⁻¹ᵁ U=⊤ := by
  have : Subsingleton (Spec (field X)) := inferInstanceAs (Subsingleton (PrimeSpectrum (field X)))
  refine top_unique fun x _ => ?_
  change X.fromSpecStalk (genericPoint X) x∈U
  rw [Subsingleton.elim x (IsLocalRing.closedPoint (field X)),Scheme.fromSpecStalk_closedPoint]
  exact generic X U

def iso : field X≅B X U :=
  (Scheme.ΓSpecIso _).symm ≪≫ (Spec (field X)).presheaf.mapIso (eqToIso (whole X U)).op

theorem commutes : X.germToFunctionField U≫(iso X U).hom=(source X).app U := by
  rw [Scheme.fromSpecStalk_app (generic X U)]
  rfl

def identify : field X≃ₐ[R X U]B X U :=
  AlgEquiv.ofRingEquiv (f:=(iso X U).commRingCatIsoToRingEquiv) fun x =>
    congrArg (fun g => g x) (commutes X U)

theorem fraction (h:IsAffineOpen U) : IsFractionRing (R X U) (B X U) := by
  have := functionField_isFractionRing_of_isAffineOpen X U h
  exact IsFractionRing.of_algEquiv (identify X U)
end SharpPeriods.DeligneGenericNormalization


end

/-! ## Normalized sections are the intrinsic integral closure of affine sections -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGenericNormalization
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable (X:Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
attribute [local instance] algebra
variable (U:X.Opens) (h:IsAffineOpen U)
abbrev sectionRing := Γ(norm X,map X ⁻¹ᵁ U)
@[instance_reducible] def overSections : Algebra (R X U) (sectionRing X U) := ((map X).app U).hom.toAlgebra
attribute [local instance] overSections
def sectionEquiv : ring X U≃ₐ[R X U]sectionRing X U := by
  let e := ((source X).normalizationObjIso h).symm
  refine AlgEquiv.ofRingEquiv (f:=e.commRingCatIsoToRingEquiv) fun y => ?_
  exact congrArg (fun g => g y) ((source X).fromNormalization_app h).symm

variable [Nonempty U]
def affineEquiv : DeligneNormalAlgebra.closure (R X U)≃ₐ[R X U]sectionRing X U := by
  have := fraction X U h
  let g := IsLocalization.algEquiv (nonZeroDivisors (R X U)) (FractionRing (R X U)) (B X U)
  exact ((g.subalgebraMap _).trans (Subalgebra.equivOfEq _ _ (integralClosure_map_algEquiv g))).trans
    (sectionEquiv X U h)
theorem closed_ring (R:Type) [CommRing R] [IsDomain R] : IsIntegrallyClosed (DeligneNormalAlgebra.closure R) := by
  let K := FractionRing R
  let S := integralClosure R K
  have : IsFractionRing S K := IsIntegralClosure.isFractionRing_of_finite_extension R K K S
  apply (isIntegrallyClosed_iff K).mpr
  intro x hx
  exact ⟨⟨x,isIntegral_trans x hx⟩,rfl⟩

include h in
theorem closed : IsIntegrallyClosed (sectionRing X U) := by
  have := closed_ring (R X U)
  exact IsIntegrallyClosed.of_equiv (affineEquiv X U h).toRingEquiv
end SharpPeriods.DeligneGenericNormalization


end

/-! ## Finiteness of the normalization for every integral complex scheme locally of finite type -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneGenericNormalization
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry
variable (X:Scheme.{0}) [AlgebraicGeometry.IsIntegral X]
variable {S:Space} [AlgebraicGeometry.IsIntegral S.left] [LocallyOfFiniteType S.hom]
theorem finite : IsFinite (map S.left) := by
  constructor
  intro U h
  cases isEmpty_or_nonempty (↥(U:Set S.left))
  · have : U=⊥ := bot_unique fun x hx => isEmptyElim (⟨x,hx⟩:U)
    subst U
    have : Subsingleton (sectionRing S.left ⊥) := by unfold sectionRing;rw [Scheme.Hom.preimage_bot];infer_instance
    exact RingHom.Finite.of_surjective _ (fun y => ⟨0,Subsingleton.elim _ y⟩)
  have : Nonempty U := ‹Nonempty (↥(U:Set S.left))›
  let C := Chart.fromOpen U h (X:=S)
  let _ : Algebra ℂ (R S.left U) := C.algebra
  have : Algebra.FiniteType ℂ (R S.left U) := inferInstanceAs (Algebra.FiniteType ℂ C.ring)
  have : Module.Finite (R S.left U) (DeligneNormalAlgebra.closure (R S.left U)) :=
    DeligneNormalAlgebra.finite _
  let _ := overSections S.left U
  exact Module.Finite.equiv (affineEquiv S.left U h).toLinearEquiv

structure Claims : Prop where
  finite : ∀(X:Space) [AlgebraicGeometry.IsIntegral X.left] [LocallyOfFiniteType X.hom],
    IsFinite (map X.left)
  normal : ∀(X:Scheme.{0}) [AlgebraicGeometry.IsIntegral X] (U:X.Opens) [Nonempty U]
    (_:IsAffineOpen U),IsIntegrallyClosed (sectionRing X U)
theorem verified : Claims := ⟨@finite,fun _ _ _ _ h => closed _ _ h⟩
end SharpPeriods.DeligneGenericNormalization
