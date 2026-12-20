module

public import PeriodRelativeBettiCoefficients.Stalk
public import PeriodRelativeBettiCoefficients.Integer

@[expose] public section

/-!
# Cohomology and its intrinsic rational and integral structures in the solution space
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite AlgebraicGeometry
open HodgeComparison (Fibre)
open scoped Schemes TensorProduct
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [Smooth S.hom] {P : GeometricPeriods.Pair S}
  (D : GeometricPeriods.Image P) (x : Schemes.Point S)

theorem rational_range : Set.range (toDR D x) = MixedComparison.rational D x := by
  ext v
  rw [rational_iff]
  constructor
  · rintro ⟨a,rfl⟩
    change (D.identify.toDR x).symm (D.identify.toDR x (atFiber P x a).val) ∈ _
    rw [LinearEquiv.symm_apply_apply]
    exact (atFiber P x a).2
  intro h
  obtain ⟨a,ha⟩ := (atFiber P x).surjective ⟨(D.identify.toDR x).symm v,h⟩
  refine ⟨a,?_⟩
  change D.identify.toDR x (atFiber P x a).val = v
  rw [ha]
  exact (D.identify.toDR x).apply_symm_apply v

abbrev fiber (P : GeometricPeriods.Pair S) (x : Schemes.Point S) :=
  LocalSystem.fiber P.p P.i P.degree P.stable x

theorem representative (v : stalk P x) :
    Scalar.includeQ (P.space.pair x) P.degree (fiber P x v) = (atFiber P x v).val := by
  let q := Scalar.identify ℚ (P.space.pair x) P.degree
  let e := LinearEquiv.ofInjective _ (Scalar.injective (P.space.pair x) P.degree)
  change (e (q (q.symm (e.symm (atFiber P x v))))).val = _
  rw [q.apply_symm_apply,e.apply_symm_apply]

theorem integral_factor (u : integralClasses P x) :
    toDR D x ((fiber P x).symm ((Scalar.identify ℚ _ _).symm
      (Scalar.fromIntegral (P.space.pair x) P.degree u))) = fromIntegers D x u := by
  change D.identify.toDR x (atFiber P x _).val = _
  rw [← representative, LinearEquiv.apply_symm_apply]
  unfold Scalar.includeQ
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply,Scalar.factors]
  rfl

def complexified : ℂ ⊗[ℚ] stalk P x →ₗ[ℂ] Fibre D.M x := (toDR D x).liftBaseChange ℂ

theorem bijective : Function.Bijective (complexified D x) := by
  let _ := finite_fibers P.p P.i P.degree x
  let f := LinearEquiv.baseChange ℚ ℂ _ _ (fiber P x)
  let g := Scalar.compare (P.space.pair x) P.degree
  have h : complexified D x = (D.identify.toDR x).toLinearMap.comp (g.comp f.toLinearMap) := by
    apply LinearMap.ext
    intro v
    induction v using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add,map_add,hu,hv]
    | tmul c v =>
      change complexified D x (c ⊗ₜ v) = D.identify.toDR x (g (f (c ⊗ₜ v)))
      rw [complexified,LinearMap.liftBaseChange_tmul,show f (c ⊗ₜ v) = c ⊗ₜ fiber P x v from LinearEquiv.baseChange_tmul ℚ ℂ _ _ _ _,
        show g = Scalar.compare _ _ from rfl,Scalar.compare,LinearMap.liftBaseChange_tmul, map_smul,representative]
      rfl
  rw [h]
  exact (D.identify.toDR x).bijective.comp ((Scalar.bijective _ _).comp f.bijective)

def extension : ℂ ⊗[ℚ] stalk P x ≃ₗ[ℂ] Fibre D.M x :=
  LinearEquiv.ofBijective _ (bijective D x)

end SharpPeriods.RelativeBetti.Coefficients
