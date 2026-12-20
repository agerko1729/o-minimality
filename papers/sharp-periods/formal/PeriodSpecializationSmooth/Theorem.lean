module

public import PeriodSpecializationSmooth.Action

@[expose] public section

/-!
# Unipotent nearby sections for a nonsingular algebraic connection
-/

namespace SharpPeriods.SpecializationSmooth

open SharpPeriods.Lattice Nearby Specialization Submodule Function

set_option autoImplicit false

noncomputable section

/-!
## Horizontal comparison with any reduction modulo the hypersurface equation
-/

section Compare

variable {R N M : Type} [CommRing R] [AddCommGroup N] [Module R N]
  [AddCommGroup M] [Module R M] {E : EulerOp R N} (G : Graph E)
  (h : G.Admissible) (ht : G.source 1 = ⊤)
  (f : N →ₗ[R] M) (hf : Surjective f) (hk : f.ker = lower ⊤ E.t)

/-- The canonical map from reduction modulo the equation to sections
of the nearby D-module, with an arbitrary chosen model of the reduction. -/
def compare : M ≃ₗ[R] nearby G :=
  (f.quotKerEquivOfSurjective hf).symm.trans
    ((Submodule.quotEquivOfEq _ _ hk).trans (restriction G h ht))

theorem compare_apply (x : N) : compare G h ht f hf hk (f x) = sectionMap G ht x := by
  have he : f.quotKerEquivOfSurjective hf (f.ker.mkQ x) = f x := rfl
  rw [← he,compare,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rfl

theorem intertwines (u : N →+ N) (hu : Tangential G u) (v : M →+ M)
    (hv : ∀ x, f (u x) = v (f x)) (y : M) :
    compare G h ht f hf hk (v y) = action G u hu ht (compare G h ht f hf hk y) := by
  obtain ⟨x,rfl⟩ := hf y
  rw [← hv,compare_apply,compare_apply,action_section]

end Compare

/-!
## Unipotent nearby sections for a nonsingular algebraic connection
-/

section Theorem

structure Claims : Prop where
  sections :
    ∀ (R N : Type) [CommRing R] [AddCommGroup N] [Module R N] [Module.Finite R N]
      (E : EulerOp R N) (G : Graph E), G.Admissible → Steps G.V →
      G.source 1 = ⊤ ∧ (assign G).range = nearby G ∧ (assign G).ker = lower ⊤ E.t
  horizontal :
    ∀ (R N M : Type) [CommRing R] [AddCommGroup N] [Module R N]
      [AddCommGroup M] [Module R M] (E : EulerOp R N) (G : Graph E)
      (h : G.Admissible) (ht : G.source 1 = ⊤) (f : N →ₗ[R] M)
      (hf : Surjective f) (hk : f.ker = lower ⊤ E.t)
      (u : N →+ N) (hu : Tangential G u) (v : M →+ M),
      (∀ x, f (u x) = v (f x)) →
      ∀ y, compare G h ht f hf hk (v y) = action G u hu ht (compare G h ht f hf hk y)

theorem verified : Claims where
  sections _ _ _ _ _ _ _ G h s :=
    let ht := source_top G h s
    ⟨ht,image G ht,kernel G h ht⟩
  horizontal _ _ _ _ _ _ _ _ _ G h ht f hf hk u hu v hv y :=
    intertwines G h ht f hf hk u hu v hv y

end Theorem

end
end SharpPeriods.SpecializationSmooth
