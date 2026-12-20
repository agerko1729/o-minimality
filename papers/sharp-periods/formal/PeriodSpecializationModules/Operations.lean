module

public import PeriodSpecializationModules.Slice

@[expose] public section

/-!
# Differential pullback for any algebra map from a framed smooth affine chart
-/

namespace SharpPeriods.SpecializationModules

open FormalConnection SharpPeriods.Lattice SpecializationEtale

set_option autoImplicit false

noncomputable section

/-!
## Affine operations on a class of differential modules
-/

section Rules

open scoped TensorProduct

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- Only the underlying differential modules of a class of objects are
needed. Membership can be witnessed by auxiliary structures. -/
abbrev Class := ∀ {A : Type} [CommRing A] [Algebra ℂ A], Differential A → Prop

/-- Three affine operations on ordinary objects. Only the nearby
operation uses the filtrations. Its module is computed on the graph. -/
structure Operations (C : Class) : Prop where
  product : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra.Smooth ℂ A] [Algebra.Smooth ℂ B] (P : Differential A) [Module.Finite A P.sections],
    C P → ∃ Q : Differential (B ⊗[ℂ] A), C Q ∧ Pullback Algebra.TensorProduct.includeRight P Q
  principal : ∀ {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [Algebra.Smooth ℂ A] [Algebra.Smooth ℂ B] (f : A →ₐ[ℂ] B) (P : Differential A)
    [Module.Finite A P.sections], C P → Principal f → ∃ Q, C Q ∧ Pullback f P Q
  nearby : ∀ {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.Smooth ℂ A] (P : Differential A)
    [Module.Finite A P.sections], C P → ∀ (g : A) (d : Derivation ℂ A A) (hd : d g = 1),
    g ∈ nonZeroDivisors A → ∃ Q, C Q ∧ Slice P g d hd Q

/-- The finite part of the operations used for a particular chart.
The last operation always restricts to a principal open. -/
def Cuts (C : Class) {A : Type} [CommRing A] [Algebra ℂ A] (P : Differential A) : ℕ → Prop
  | 0 => ∀ {B : Type} [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B] (f : A →ₐ[ℂ] B),
      Principal f → ∃ Q, C Q ∧ Pullback f P Q
  | n+1 => ∀ [Module.Finite A P.sections] (g : A) (d : Derivation ℂ A A) (hd : d g = 1),
      g ∈ nonZeroDivisors A → ∃ Q : Differential (Cut g), Cuts (A := Cut g) C Q n ∧ Slice P g d hd Q

def Admitted (C : Class) (P : Differential A) (n : ℕ) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] [Algebra.Smooth ℂ B],
    ∃ Q : Differential (B ⊗[ℂ] A),
      Cuts C Q n ∧ Pullback Algebra.TensorProduct.includeRight P Q

end Rules

/-!
## A closed class admits every finite sequence of smooth hypersurface cuts
-/

section Admitted

open scoped TensorProduct

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {C : Class} (h : Operations C) {P : Differential A} {n r : ℕ} {S : Forms A n r}

theorem Model.finite (M : Model P S) : Module.Finite A P.sections := Module.Finite.of_basis M.basis

include h in
theorem Operations.cuts [Algebra.Smooth ℂ A] (hp : C P) (M : Model P S) (k : ℕ) : Cuts C P k := by
  induction k generalizing A with
  | zero =>
    have := M.finite
    intro B _ _ _ f hf
    exact h.principal f P hp hf
  | succ k ih =>
    intro hfin g d hd hg
    obtain ⟨Q,hq,hv⟩ := h.nearby P hp g d hd hg
    have := cut_smooth d hd
    exact ⟨Q,ih hq (hv.pullback.model M).some,hv⟩

include h in
theorem Operations.admitted [Algebra.Smooth ℂ A] (hp : C P) (M : Model P S) (k : ℕ) :
    Admitted C P k := by
  intro B _ _ _
  have := M.finite
  obtain ⟨Q,hq,hv⟩ := h.product (B := B) P hp
  have : Algebra.Smooth ℂ (B ⊗[ℂ] A) := Algebra.Smooth.comp ℂ B _
  exact ⟨Q,h.cuts hq (hv.model M).some k,hv⟩

end Admitted

/-!
## Differential pullback for any algebra map from a framed smooth affine chart
-/

section Graph

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [Algebra.Smooth ℂ B] {C : Class} {P : Differential A} {n r k : ℕ} {S : Forms A n r}

theorem Cuts.models {f : A →ₐ[ℂ] B} (h : Cuts C P k) (H : Sequence f k) (M : Model P S) :
    ∃ Q, C Q ∧ Nonempty (Model Q (S.pull f)) := by
  induction H with
  | principal f hf =>
    obtain ⟨Q,hq,hp⟩ := h f hf
    exact ⟨Q,hq,hp.model M⟩
  | slice g d hd hg f H ih =>
    have := M.finite
    obtain ⟨Q,hq,hp⟩ := h g d hd hg
    exact ih hq (hp.pullback.model M).some

theorem Admitted.models [Algebra.Smooth ℂ A] (h : Admitted C P k)
    (F : Frame ℂ A (Fin k)) (M : Model P S) (f : A →ₐ[ℂ] B) :
    ∃ Q, C Q ∧ Nonempty (Model Q (S.pull f)) := by
  obtain ⟨Q,hq,hp⟩ := h B
  obtain ⟨Y,hy,hz⟩ := hq.models (graph_sequence f F) (hp.model M).some
  rw [Forms.pull_comp,graph_comp] at hz
  exact ⟨Y,hy,hz⟩

theorem Operations.models [Algebra.Smooth ℂ A] (h : Operations C) (hp : C P)
    (F : Frame ℂ A (Fin k)) (M : Model P S) (f : A →ₐ[ℂ] B) :
    ∃ Q, C Q ∧ Nonempty (Model Q (S.pull f)) :=
  (h.admitted hp M k).models F M f

end Graph

end
end SharpPeriods.SpecializationModules
