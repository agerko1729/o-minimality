module

public import PeriodSpecializationCategory.Operations

@[expose] public section

/-!
# Pullback of singular objects along arbitrary maps from smooth affines
-/

namespace SharpPeriods.SpecializationCategory

open CategoryTheory Limits SpecializationModules SpecializationCycles SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Restriction of any object to a smooth principal hypersurface
-/

section Restrict

variable {D : Family} (H : Operations D) {A : Type} [CommRing A] [Algebra ℂ A]
  [Algebra.Smooth ℂ A] {P : Differential A}

include H in
theorem Operations.slice (hp : Member D P) (g : A) (d : Derivation ℂ A A) (hd : d g = 1) :
    ∃ L Q : Differential (Cut g), Member D L ∧ Member D Q ∧
      Nonempty (TorOne P g L) ∧ Pullback (project ℂ g) P Q := by
  have := cut_smooth d hd
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  obtain ⟨_,p,rfl⟩ := hp
  obtain ⟨W⟩ := H.cycles p g d hd (cartier g d hd)
  exact ⟨_,_,member D (kernel W.variation),member D (cokernel W.variation),⟨W.supportedPart⟩,W.restriction⟩

end Restrict

/-!
## Pullback of singular objects along arbitrary maps from smooth affines
-/

section Pull

open scoped TensorProduct

variable {D : Family} (H : Operations D) {A B : Type} [CommRing A] [Algebra ℂ A]
  [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B] {P : Differential A} {k : ℕ}
include H

theorem Operations.sequence (hp : Member D P) {f : A →ₐ[ℂ] B} (s : Sequence f k) :
    ∃ Q, Member D Q ∧ Pullback f P Q := by
  induction s with
  | principal f hf =>
    obtain ⟨_,p,rfl⟩ := hp
    obtain ⟨q,hq⟩ := H.principal f hf p
    exact ⟨_,member D q,hq⟩
  | slice g d hd _ f s ih =>
    obtain ⟨_,Q,_,hq,_,he⟩ := H.slice hp g d hd
    obtain ⟨T,ht,hf⟩ := ih hq
    exact ⟨T,ht,he.comp hf⟩

/-- The module on the original smooth affine chart need not be
ordinary or have finite rank over its ring of functions. -/
theorem Operations.pullback [Algebra.Smooth ℂ A] (hp : Member D P) (F : Frame ℂ A (Fin k))
    (f : A →ₐ[ℂ] B) : ∃ Q, Member D Q ∧ Pullback f P Q := by
  have : Algebra.Smooth ℂ (B ⊗[ℂ] A) := Algebra.Smooth.comp ℂ B _
  obtain ⟨_,p,rfl⟩ := hp
  obtain ⟨q,hq⟩ := H.product (B := B) p
  obtain ⟨T,ht,hf⟩ := H.sequence (member D q) (graph_sequence f F)
  refine ⟨T,ht,?_⟩
  rw [← graph_comp f]
  exact hq.comp hf

end Pull

end
end SharpPeriods.SpecializationCategory
