module

public import PeriodRationalEtale.Basis
public import PeriodRationalFunctions.Theorem

@[expose] public section

/-!
# Specializing an affine algebra over an arbitrary base
-/

namespace SharpPeriods.RationalEtale

open Set Function

set_option autoImplicit false

noncomputable section

/-!
## The algebra of functions on a discrete geometric fiber
-/

section ePoint

open scoped Classical TensorProduct
open Algebra.FormallyEtale
variable (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R] [Algebra.FormallyUnramified ℂ R]

abbrev Pt := R →ₐ[ℂ] ℂ

def functions : R ≃ₐ[ℂ] (PrimeSpectrum R → ℂ) :=
  have := of_formallyUnramified_of_field ℂ R
  equivPiOfIsSepClosed ℂ R

def point (p : PrimeSpectrum R) : Pt R :=
  (Pi.evalAlgHom ℂ (fun _ => ℂ) p).comp (functions R).toAlgHom

def prime (x : Pt R) := PrimeSpectrum.comap x.toRingHom (⟨⊥,inferInstance⟩ : PrimeSpectrum ℂ)

theorem point_prime (x : Pt R) : point R (prime R x) = x := by
  have := of_formallyUnramified_of_field ℂ R
  apply AlgHom.ext
  intro a
  exact (equivPiOfIsSepClosed_comap x a _).trans (equivPiOfIsSepClosed_self_apply _ _)

theorem finite : Finite (Pt R) := by
  have := Algebra.FormallyUnramified.finite_of_free ℂ R
  have : IsArtinianRing R := IsArtinianRing.of_finite ℂ R
  exact Finite.of_injective (prime R) (LeftInverse.injective (point_prime R))

theorem evaluation : Bijective (fun (a : R) (x : Pt R) => x a) := by
  constructor
  · intro a b h
    exact (functions R).injective (funext fun p => congrFun h (point R p))
  · intro v
    obtain ⟨a,ha⟩ := (functions R).surjective (v ∘ point R)
    refine ⟨a,funext fun x => ?_⟩
    have he : point R (prime R x) a = v (point R (prime R x)) := congrFun ha (prime R x)
    rwa [point_prime] at he

end ePoint

/-!
## Specializing an affine algebra over an arbitrary base
-/

section eGeo

open scoped Classical TensorProduct
variable (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Algebra A ℂ]
abbrev Fiber := ℂ ⊗[A] R
abbrev Points := R →ₐ[A] ℂ

def lift (x : Points A R) : Pt (Fiber A R) :=
  Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) x (fun _ _ => Commute.all _ _)

def down (x : Pt (Fiber A R)) : Points A R :=
  (x.restrictScalars A).comp Algebra.TensorProduct.includeRight

def homes : Points A R ≃ Pt (Fiber A R) where
  toFun := lift A R
  invFun := down A R
  left_inv x := by
    apply AlgHom.ext
    intro r
    change lift A R x (1 ⊗ₜ[A] r) = x r
    simp [lift]
  right_inv x := by
    apply AlgHom.ext
    intro r
    induction r using TensorProduct.inductionOn with
    | add _ _ hs ht => rw [map_add,map_add,hs,ht]
    | tmul a r =>
      rw [lift,Algebra.TensorProduct.lift_tmul]
      change a * x (1 ⊗ₜ[A] r) = x (a ⊗ₜ[A] r)
      rw [← smul_eq_mul,← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]

variable [Algebra.FiniteType A R] [Algebra.FormallyUnramified A R]

theorem finite_points : Finite (Points A R) := by
  have := finite (Fiber A R)
  exact Finite.of_injective _ (homes A R).injective

variable {A R}

theorem Basis.interpolate (B : Basis A R) (h : algebraMap A ℂ B.det ≠ 0) :
    Bijective (fun (u : Fin B.degree → ℂ) (x : Points A R) => ∑ i, u i * x (B.elem i)) := by
  let f := (TensorProduct.mk A ℂ R) 1
  have he := B.change h f (TensorProduct.isBaseChange A R ℂ)
  let e := Equiv.arrowCongr (homes A R).symm (Equiv.refl ℂ)
  have hv := e.bijective.comp ((evaluation (Fiber A R)).comp he)
  convert hv using 1
  funext u x
  change _ = lift A R x (∑ i, u i • (1 ⊗ₜ[A] B.elem i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [map_smul,lift]

end eGeo

end
end SharpPeriods.RationalEtale
