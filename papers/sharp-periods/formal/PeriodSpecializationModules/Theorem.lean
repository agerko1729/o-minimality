module

public import PeriodSpecializationModules.Operations

@[expose] public section

/-!
# Algebraic pullback from the unipotent nearby operation
-/

namespace SharpPeriods.SpecializationModules

open FormalConnection SharpPeriods.Lattice SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Transitivity of horizontal tensor pullback
-/

section Composite

variable {A B D : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B] [CommRing D] [Algebra ℂ D]
  {f : A →ₐ[ℂ] B} {g : B →ₐ[ℂ] D} {P : Differential A} {Q : Differential B} {T : Differential D}

theorem Pullback.finite (h : Pullback f P Q) [Module.Finite A P.sections] : Module.Finite B Q.sections := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : Module A Q.sections := Module.compHom Q.sections f.toRingHom
  have : IsScalarTower A B Q.sections := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨H : Change P Q⟩ := h
  exact Module.Finite.equiv H.base.equiv

theorem Pullback.comp (h : Pullback f P Q) (i : Pullback g Q T) : Pullback (g.comp f) P T := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : Algebra A D := (g.comp f).toRingHom.toAlgebra
  let : Algebra B D := g.toRingHom.toAlgebra
  let : Module A Q.sections := Module.compHom Q.sections f.toRingHom
  let : Module A T.sections := Module.compHom T.sections (g.comp f).toRingHom
  let : Module B T.sections := Module.compHom T.sections g.toRingHom
  have : IsScalarTower A B D := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B Q.sections := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower B D T.sections := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A D T.sections := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower A B T.sections := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨H : Change P Q⟩ := h
  obtain ⟨I : Change Q T⟩ := i
  refine ⟨(⟨_,H.base.comp I.base,?_⟩ : Change P T)⟩
  intro x n u w hu d
  exact I.horizontal (H.map x) n (f ∘ u) (H.map ∘ w) (H.horizontal x n u w hu) d

end Composite

/-!
## Unrestricted pullbacks of finite differential modules
-/

section Any

open scoped TensorProduct

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra.Smooth ℂ B] {C : Class} {P : Differential A} [Module.Finite A P.sections]
  {k : ℕ} (h : Operations C)

include h in
theorem Operations.pull_sequence (hp : C P) {f : A →ₐ[ℂ] B} (H : Sequence f k) :
    ∃ Q, C Q ∧ Pullback f P Q := by
  induction H with
  | principal f hf => exact h.principal f P hp hf
  | slice g d hd hg f H ih =>
    obtain ⟨Q,hq,hc⟩ := h.nearby P hp g d hd hg
    have := hc.pullback.finite
    obtain ⟨T,ht,he⟩ := ih hq
    exact ⟨T,ht,hc.pullback.comp he⟩

include h in
/-- No freeness of P, dominance of f, or transversality of f is needed. -/
theorem Operations.pullback [Algebra.Smooth ℂ A] (hp : C P) (F : Frame ℂ A (Fin k)) (f : A →ₐ[ℂ] B) :
    ∃ Q, C Q ∧ Pullback f P Q := by
  obtain ⟨Q,hq,hp'⟩ := h.product (B := B) P hp
  have := hp'.finite
  obtain ⟨T,ht,he⟩ := h.pull_sequence hq (graph_sequence f F)
  refine ⟨T,ht,?_⟩
  rw [← graph_comp f]
  exact hp'.comp he

end Any

/-!
## Algebraic pullback from the unipotent nearby operation
-/

section Theorem

structure Claims : Prop where
  slice : ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    (P : Differential A) [Module.Finite A P.sections] (g : A)
    (d : Derivation ℂ A A) (h : d g = 1) (Q : Differential (Cut g)),
    Slice P g d h Q → Pullback (project ℂ g) P Q
  pullback : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B] (C : Class) (P : Differential A)
    [Module.Finite A P.sections] (k : ℕ), Operations C → C P →
    Frame ℂ A (Fin k) → ∀ f : A →ₐ[ℂ] B, ∃ Q, C Q ∧ Pullback f P Q
  models : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A]
    [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B] (C : Class) (P : Differential A)
    (k n r : ℕ) (S : Forms A n r), Admitted C P k → Frame ℂ A (Fin k) →
    Model P S → ∀ f : A →ₐ[ℂ] B, ∃ Q, C Q ∧ Nonempty (Model Q (S.pull f))

theorem verified : Claims where
  slice _ _ _ _ _ _ _ _ _ _ h := h.pullback
  pullback _ _ _ _ _ _ _ _ _ _ _ _ h hp F f := h.pullback hp F f
  models _ _ _ _ _ _ _ _ _ _ _ _ _ _ h F M f := h.models F M f

end Theorem

end
end SharpPeriods.SpecializationModules
