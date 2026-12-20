module

public import PeriodDeligneNormalCurve
public import PeriodDelignePunctures

@[expose] public section

/-! # The integral closures on both sides of a function field parameter -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveField
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry IntermediateField.algebraAdjoinAdjoin
variable {L:Type} [Field L] [Algebra ℂ L] (z:L)
abbrev ground := Algebra.adjoin ℂ ({z}:Set L)
abbrev field := IntermediateField.adjoin ℂ ({z}:Set L)
abbrev ring : Subalgebra ℂ L := (integralClosure (ground z) L).restrictScalars ℂ
structure Parameter : Prop where
  independent : Transcendental ℂ z
  finite : Module.Finite (field z) L

namespace Parameter
variable {z} (s:Parameter z)
include s in
theorem ne : z≠0 := fun h => s.independent (h.symm ▸ isAlgebraic_zero)
theorem inv_eq (z:L) : field z⁻¹=field z := by
  apply le_antisymm
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      ((field z).inv_mem (IntermediateField.subset_adjoin _ _ (mem_singleton _)))
  have : (z⁻¹)⁻¹∈field z⁻¹ := (field z⁻¹).inv_mem (IntermediateField.subset_adjoin _ _ (mem_singleton _))
  rw [inv_inv] at this
  exact IntermediateField.adjoin_simple_le_iff.mpr this
include s in
theorem inv : Parameter z⁻¹ :=
  ⟨fun h => s.independent (inv_inv z ▸ h.inv),by rw [inv_eq];exact s.finite⟩

include s in
theorem base : IsDedekindDomain (ground z) ∧ Algebra.FiniteType ℂ (ground z) ∧
    Algebra.trdeg ℂ (ground z)=1 := by
  let e := Polynomial.algEquivOfTranscendental ℂ z s.independent
  have : IsPrincipalIdealRing (ground z) := IsPrincipalIdealRing.of_surjective _ e.surjective
  refine ⟨inferInstance,Algebra.FiniteType.of_surjective e.toAlgHom e.surjective,?_⟩
  rw [←e.trdeg_eq];simp

include s in
theorem finiteRing : Algebra.FiniteType ℂ (ring z) ∧ IsDedekindDomain (ring z) ∧
    Algebra.trdeg ℂ (ring z)=1 := by
  let P := ground z
  let K := field z
  let B := integralClosure P L
  obtain ⟨d,b,t⟩ := s.base
  have : Module.Finite K L := s.finite
  have : IsFractionRing P K := by unfold P K ground field;infer_instance
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℂ K).injective
  have : Module.Finite P B := IsIntegralClosure.finite P K L B
  have : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain P K L B
  have : Algebra.FiniteType ℂ B := Algebra.FiniteType.trans (S:=P) inferInstance inferInstance
  have : FaithfulSMul P B := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun _ _ h => Subtype.ext (congrArg (fun u:B => (u:L)) h))
  have e : Algebra.trdeg ℂ B=1 := by rw [←trdeg_add_eq ℂ P,trdeg_eq_zero (R:=P),add_zero,t]
  exact ⟨inferInstanceAs (Algebra.FiniteType ℂ B),inferInstanceAs (IsDedekindDomain B),e⟩
end Parameter
end SharpPeriods.DeligneCurveField


end

/-! ## A finite separating parameter for any affine integral curve -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveField
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry IntermediateField.algebraAdjoinAdjoin
variable {L:Type} [Field L] [Algebra ℂ L] (z:L)
variable (A:Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDomain A]
abbrev P := Polynomial ℂ
theorem projection (s:Algebra.trdeg ℂ A=1) :
    ∃a:A,Injective (Polynomial.aeval a : P→ₐ[ℂ]A) ∧ (Polynomial.aeval a : P→ₐ[ℂ]A).toRingHom.Finite := by
  obtain ⟨n,f,i,t⟩ := exists_finite_inj_algHom_of_fg ℂ A
  let R := MvPolynomial (Fin n) ℂ
  let _ := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ R A := .of_algebraMap_eq fun x => (f.commutes x).symm
  have : Module.Finite R A := t
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr i
  have b : n=1 := by
    rw [←trdeg_add_eq ℂ R,trdeg_eq_zero (R:=R),add_zero] at s
    simpa [R,MvPolynomial.trdeg_of_isDomain] using s
  subst n
  let e := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm
  let g := f.comp e.toAlgHom
  refine ⟨g Polynomial.X,?_⟩
  rw [show Polynomial.aeval (g Polynomial.X)=g by ext;simp]
  exact ⟨i.comp e.injective,t.comp (RingHom.Finite.of_surjective e.toRingHom e.surjective)⟩

variable {A} [Algebra A L] [IsScalarTower ℂ A L] [IsFractionRing A L]
omit [Algebra.FiniteType ℂ A] in
theorem function_field (a:A) (hi:Injective (Polynomial.aeval a : P→ₐ[ℂ]A))
    (t:(Polynomial.aeval a : P→ₐ[ℂ]A).toRingHom.Finite) : Parameter (algebraMap A L a) := by
  let z := algebraMap A L a
  let g := IsScalarTower.toAlgHom ℂ A L
  let K := field z
  let _ : Algebra P A := (Polynomial.aeval a).toRingHom.toAlgebra
  let _ : Algebra P L := (Polynomial.aeval z).toRingHom.toAlgebra
  have : IsScalarTower P A L := .of_algebraMap_eq (Polynomial.aeval_algHom_apply g a)
  have : FaithfulSMul P A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hi
  have : Module.Finite P A := t
  have hz : Transcendental ℂ z := transcendental_iff_injective.mpr (by
    change Injective (algebraMap P L)
    rw [IsScalarTower.algebraMap_eq P A L]
    exact (IsFractionRing.injective A L).comp hi)
  let _ : Algebra P K := CurveTest.simpleAlgebra z
  have : IsFractionRing P K := CurveTest.simple_fraction hz
  have : IsScalarTower P K L := .of_algebraMap_eq (Polynomial.aeval_algHom_apply K.val (CurveTest.variableOf z))
  exact ⟨hz,Module.Finite.of_isLocalization P A (nonZeroDivisors P)⟩
end SharpPeriods.DeligneCurveField


end

/-! ## Recovering the given normal chart from a function field -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneCurveField
open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AlgebraicGeometry IntermediateField.algebraAdjoinAdjoin
variable {L:Type} [Field L] [Algebra ℂ L] (z:L)
variable (A:Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] [IsDomain A]
    [IsIntegrallyClosed A] [Algebra A L] [IsScalarTower ℂ A L] [IsFractionRing A L]

theorem model (s:Algebra.trdeg ℂ A=1) :
    ∃x:L,Parameter x ∧ Nonempty (A≃ₐ[ℂ]ring x) := by
  obtain ⟨a,hi,t⟩ := projection A s
  let z := algebraMap A L a
  have h : Parameter z := function_field a hi t
  let g := IsScalarTower.toAlgHom ℂ A L
  let e := Polynomial.algEquivOfTranscendental ℂ z h.independent
  let _ : Algebra P A := (Polynomial.aeval a).toRingHom.toAlgebra
  let _ : Algebra P L := (Polynomial.aeval z).toRingHom.toAlgebra
  let _ : Algebra P (ground z) := e.toRingHom.toAlgebra
  have : IsScalarTower P A L := .of_algebraMap_eq (Polynomial.aeval_algHom_apply g a)
  have : IsScalarTower P (ground z) L := .of_algebraMap_eq (fun y => by
    change Polynomial.aeval z y=(e y:L)
    simp [e])
  have : Module.Finite P A := t
  have : Module.Finite P (ground z) := RingHom.Finite.of_surjective e.toRingHom e.surjective
  have r : g.range=ring z := by
    ext y
    change (∃x,algebraMap A L x=y) ↔ IsIntegral (ground z) y
    constructor
    · rintro ⟨x,rfl⟩
      exact ((Algebra.IsIntegral.isIntegral (R:=P) x).algebraMap (B:=L)).tower_top
    intro hy
    exact IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_trans (R:=P) y hy).tower_top (A:=A))
  refine ⟨z,h,?_⟩
  rw [←r]
  exact ⟨AlgEquiv.ofInjective g (IsFractionRing.injective A L)⟩

structure Claims : Prop where
  equation : ∀(L:Type) [Field L] [Algebra ℂ L] (z:L),Parameter z →
    Parameter z⁻¹ ∧ Algebra.FiniteType ℂ (ring z) ∧ IsDedekindDomain (ring z) ∧ Algebra.trdeg ℂ (ring z)=1
  existence : ∀(A L:Type) [CommRing A] [Field L] [Algebra ℂ A] [Algebra ℂ L] [Algebra.FiniteType ℂ A]
    [IsDomain A] [IsIntegrallyClosed A] [Algebra A L] [IsScalarTower ℂ A L] [IsFractionRing A L],
    Algebra.trdeg ℂ A=1 → ∃x:L,Parameter x ∧ Nonempty (A≃ₐ[ℂ]ring x)

theorem verified : Claims :=
  ⟨fun _ _ _ _ s => ⟨s.inv,s.finiteRing⟩,fun A _ _ _ _ _ _ _ _ _ _ _ => model A⟩
end SharpPeriods.DeligneCurveField
