module

public import PeriodSpecializationCategory.Diagram

@[expose] public section

/-!
# Ordinary nearby cycles and extension on punctured affine curves
-/

namespace SharpPeriods.SpecializationCategory

open CategoryTheory Limits SpecializationModules SpecializationCycles SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## The differential-module part of the specialization operations
-/

section Ops

open scoped TensorProduct
open SpecializationBoundary

/-- The differential-module operations used from the definition
of algebraic mixed Hodge modules. All occur on smooth affines,
including the direct image across a smooth curve divisor. -/
structure Operations (D : Family) where
  filtration : ∀ {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    (P : (D A).objects), Filtrations ((D A).underlying P)
  product : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B] [Algebra.Smooth ℂ (B ⊗[ℂ] A)]
    (P : (D A).objects), ∃ Q : (D (B ⊗[ℂ] A)).objects,
      Pullback Algebra.TensorProduct.includeRight ((D A).underlying P) ((D (B ⊗[ℂ] A)).underlying Q)
  principal : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B] (f : A →ₐ[ℂ] B), Principal f →
    ∀ P : (D A).objects, ∃ Q : (D B).objects, Pullback f ((D A).underlying P) ((D B).underlying Q)
  cycles : ∀ {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    (P : (D A).objects) (g : A) [Algebra.Smooth ℂ (Cut g)]
    (d : Derivation ℂ A A) (hd : d g = 1), g ∈ nonZeroDivisors A →
      Nonempty (Diagram (filtration P) g d hd (D (Cut g)))
  extend : ∀ {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] [Algebra.Smooth ℂ A]
    (g : A) [Algebra.Smooth ℂ (Open g)], Coordinate g → ∀ P : (D (Open g)).objects,
    ∃ Q : (D A).objects, Pullback (into g) ((D A).underlying Q) ((D (Open g)).underlying P)

end Ops

/-!
## Ordinary nearby cycles and extension on punctured affine curves
-/

section Rules

open scoped TensorProduct
open SpecializationBoundary

variable {D : Family} (H : Operations D)
include H

theorem Operations.ordinary : SpecializationModules.Operations (Member D) where
  product {A B} _ _ _ _ _ _ P _ hp := by
    have : Algebra.Smooth ℂ (B ⊗[ℂ] A) := Algebra.Smooth.comp ℂ B _
    obtain ⟨_,p,rfl⟩ := hp
    obtain ⟨q,h⟩ := H.product (B := B) p
    exact ⟨_,member D q,h⟩
  principal f _ _ hp hf := by
    obtain ⟨_,p,rfl⟩ := hp
    obtain ⟨q,h⟩ := H.principal f hf p
    exact ⟨_,member D q,h⟩
  nearby _ _ hp g d hd hg := by
    have := cut_smooth d hd
    obtain ⟨_,p,rfl⟩ := hp
    obtain ⟨W⟩ := H.cycles p g d hd hg
    exact ⟨_,member D W.nearby,W.ordinary⟩

theorem Operations.boundary : Boundary (Member D) where
  extend {A} _ _ _ g h P _ hp := by
    have := h.smooth
    have := h.away.smooth
    have := cut_smooth h.derivative h.normal
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
    obtain ⟨_,p,rfl⟩ := hp
    obtain ⟨q,hq⟩ := H.extend g h p
    obtain ⟨W⟩ := H.cycles q g h.derivative h.normal (cartier g h.derivative h.normal)
    exact ⟨_,hq,⟨W.graph⟩⟩

end Rules

end
end SharpPeriods.SpecializationCategory
