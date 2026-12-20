module

public import PeriodSmoothBase.Equations
public import Mathlib.RingTheory.Unramified.Basic

@[expose] public section

/-!
# Algebraicity of all chart coordinates over the values of an exact coframe
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.DiscMonodromy

open scoped BigOperators

open Module Set KaehlerDifferential Variation
open scoped TensorProduct

variable {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ}
  {t : Fin n → B} {d : Fin n → Derivation ℂ B B} (hc : Coordinates t d)

include hc

theorem unramified (A : Type) [CommRing A] [Algebra ℂ A] [Algebra A B] [IsScalarTower ℂ A B]
    (h : ∀ i, t i ∈ Set.range (algebraMap A B)) : Algebra.FormallyUnramified A B := by
  have he : KaehlerDifferential.map ℂ A B B = 0 := by
    apply hc.basis.ext
    intro i
    obtain ⟨u,hu⟩ := h i
    rw [hc.basis_apply,map_D,Algebra.algebraMap_self_apply,← hu,Derivation.map_algebraMap,LinearMap.zero_apply]
  refine ⟨subsingleton_of_forall_eq 0 fun x => ?_⟩
  have hd : Submodule.span B (Set.range (D A B)) ≤ ⊥ := by
    rw [Submodule.span_le]
    rintro _ ⟨b,rfl⟩
    exact (map_D ℂ A B B b).symm.trans (by rw [he,LinearMap.zero_apply])
  rw [span_range_derivation] at hd
  exact hd (Submodule.mem_top : x ∈ ⊤)

/-- No dominance or algebraic independence of the specialized coordinates is required. -/
theorem coframe [Algebra.FiniteType ℂ B] {L : Type} [Field L] [Algebra ℂ L]
    (F : IntermediateField ℂ L) (f : B →ₐ[ℂ] L) (h : ∀ i, f (t i) ∈ F) (b : B) : IsIntegral F (f b) := by
  let A := MvPolynomial (Fin n) ℂ
  let u : A →ₐ[ℂ] B := MvPolynomial.aeval t
  let v : A →ₐ[ℂ] F := MvPolynomial.aeval (fun i => ⟨f (t i),h i⟩)
  have he : f.comp u = F.val.comp v := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [u,v]
  let _ : Algebra A B := u.toRingHom.toAlgebra
  let _ : Algebra A F := v.toRingHom.toAlgebra
  let _ : Algebra A L := (F.val.comp v).toRingHom.toAlgebra
  let _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq (fun x => (u.commutes x).symm)
  let _ : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let _ : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType ℂ A B
  let _ := unramified hc A (fun i => ⟨MvPolynomial.X i,MvPolynomial.aeval_X _ _⟩)
  let T := ↥F ⊗[A] B
  let q : B →ₐ[A] L := { f.toRingHom with commutes' := fun x => DFunLike.congr_fun he x }
  let p : T →ₐ[F] L := Algebra.TensorProduct.lift (Algebra.ofId F L) q (fun _ _ => Commute.all _ _)
  let _ : Module.Free F T := Module.Free.of_basis (Basis.ofVectorSpace F T)
  let _ := Algebra.FormallyUnramified.finite_of_free F T
  have hp : IsIntegral F (p (1 ⊗ₜ[A] b)) := IsIntegral.map p (IsIntegral.of_finite _ _)
  unfold p at hp
  rw [Algebra.TensorProduct.lift_tmul,map_one,one_mul] at hp
  exact hp

end SharpPeriods.RelativeBetti.DiscMonodromy
