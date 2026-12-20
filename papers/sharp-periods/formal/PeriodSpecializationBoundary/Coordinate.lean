module

public import Mathlib.RingTheory.RingHom.Etale
public import PeriodSpecializationBoundary.Ascent
public import PeriodSpecializationModules.Theorem

@[expose] public section

/-!
# The derivative in an étale coordinate is canonical
-/

namespace SharpPeriods.SpecializationBoundary

open FormalConnection SharpPeriods.Lattice Nearby SpecializationModules SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## A finite module over a principal localization has a finite full lattice
-/

section Finite

variable {A U N : Type} [CommRing A] [CommRing U] [Algebra A U]
  [AddCommGroup N] [Module A N] [Module U N] [IsScalarTower A U N]
  (g : A) [IsLocalization.Away g U]

theorem saturate_mul (P : Submodule A N) (c : U) {x : N} (hx : x ∈ saturate g P) :
    c • x ∈ saturate g P := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨⟨a,t⟩,ht⟩ := IsLocalization.surj (Submonoid.powers g) c
  obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp t.prop
  refine ⟨k+n,?_⟩
  rw [pow_add,mul_smul,smul_comm (g^n),← IsScalarTower.algebraMap_smul U,smul_smul,
    hk,mul_comm,ht,IsScalarTower.algebraMap_smul]
  exact P.smul_mem a hn

include U in
theorem finite_on [Module.Finite U N] : Specialization.FiniteOn g N := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := U) (M := N)
  let P := Submodule.span A (Set.range v)
  refine ⟨P,Submodule.fg_span (Set.finite_range v),fun x => ?_⟩
  change x ∈ saturate g P
  have hx : x ∈ Submodule.span U (Set.range v) := hv.symm ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem _ h => exact ⟨0,by rw [pow_zero,one_smul]; exact Submodule.subset_span h⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h h' => exact Submodule.add_mem _ h h'
  | smul a _ _ h => exact saturate_mul g P a h

end Finite

/-!
## The derivative in an étale coordinate is canonical
-/

section Curve

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

def Coordinate (g : A) : Prop := (Polynomial.aeval g : Polynomial ℂ →ₐ[ℂ] A).toRingHom.Etale

namespace Coordinate

variable {g : A} (h : Coordinate g)

def frame : Frame ℂ A Unit := (Frame.line ℂ).transport (Polynomial.aeval g) h

theorem units (i : Unit) : h.frame.u i = g := Polynomial.aeval_X g

def derivative : Derivation ℂ A A := h.frame.dual ()

theorem normal : h.derivative g = 1 := by simpa only [derivative,units,ite_true] using h.frame.acts () ()

include h in
theorem smooth : Algebra.Smooth ℂ A := by
  have : Algebra.Smooth ℂ (Polynomial ℂ) := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv ℂ Unit)
  exact Frame.smooth (Polynomial.aeval g) h

include h in
theorem away : Coordinate (algebraMap A (Localization.Away g) g) := by
  let f := IsScalarTower.toAlgHom ℂ A (Localization.Away g)
  have he : f.comp (Polynomial.aeval g) = Polynomial.aeval (f g) := by ext; simp
  change (Polynomial.aeval (f g) : Polynomial ℂ →ₐ[ℂ] _).toRingHom.Etale
  rw [← he]
  exact RingHom.Etale.stableUnderComposition _ _ h
    (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway g))

theorem chain (f : A →ₐ[ℂ] B) (v : Derivation ℂ B B) (x : A) :
    v (f x) = v (f g) * f (h.derivative x) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower ℂ A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  let u := v.compAlgebraMap A
  let w := (Algebra.linearMap A B).compDer h.derivative
  have he : u = v (f g) • w := h.frame.unique (fun i => by
    rw [h.units]
    change v (f g) = v (f g) * f (h.derivative g)
    rw [h.normal,map_one,mul_one])
  exact DFunLike.congr_fun he x

theorem related (x : A) :
    algebraMap A (Localization.Away g) (h.derivative x) = h.away.derivative (algebraMap A _ x) := by
  have he := h.chain (IsScalarTower.toAlgHom ℂ A (Localization.Away g)) h.away.derivative x
  change h.away.derivative (algebraMap A _ x) = h.away.derivative (algebraMap A _ g) * _ at he
  rw [h.away.normal,one_mul] at he
  exact he.symm

theorem expand (d : Derivation ℂ A A) : d = d g • h.derivative := by
  ext x
  exact h.chain (AlgHom.id ℂ A) d x

end Coordinate

end Curve

end
end SharpPeriods.SpecializationBoundary
