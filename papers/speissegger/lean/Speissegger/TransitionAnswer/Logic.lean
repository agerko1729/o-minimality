module

public import Speissegger.TransitionAnswer.Linear

@[expose] public section

/-! # Pullback, Boolean operations and finite real quantifiers -/

noncomputable section
open Set
namespace Speissegger.TransitionQuestion
open Question

set_option autoImplicit false

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {L : FirstOrder.Language} [L.Structure ℝ] {U : Set (ℝ → ℝ)} {P : Predicates}

def fst (f : E →L[ℝ] F × H) := (ContinuousLinearMap.fst ℝ F H).comp f
def snd (f : E →L[ℝ] F × H) := (ContinuousLinearMap.snd ℝ F H).comp f

namespace Known
variable {S T : Set E}

theorem inter (h : Known L S) (k : Known L T) : Known L (S ∩ T) :=
  fun _ _ e => (h _ e).inter (k _ e)

theorem union (h : Known L S) (k : Known L T) : Known L (S ∪ T) :=
  fun _ _ e => (h _ e).union (k _ e)

theorem compl (h : Known L S) : Known L Sᶜ :=
  fun _ _ e => (h _ e).compl

theorem pull (h : Known L S) (p : F →L[ℝ] E) : Known L (p ⁻¹' S) :=
  fun _ _ e => h _ (p.comp e)

theorem equal (p q : E →L[ℝ] ℝ) : Known (Question.language U P) {x | p x = q x} :=
  fun _ _ e => (linear_function (p.comp e)).ofPred_eq (linear_function (q.comp e))

theorem constant (p : E →L[ℝ] ℝ) (c : ℝ) : Known (Question.language U P) {x | p x = c} :=
  fun _ _ e => (linear_function (p.comp e)).ofPred_eq_const (mem_univ c)

theorem ex [FiniteDimensional ℝ F] {D : Set (E × F)} (h : Known L D) :
    Known L {x | ∃ y, (x,y) ∈ D} := by
  intro ι _ p
  let m := Module.finrank ℝ F
  let e := (Module.finBasis ℝ F).equivFunL
  let l : (ι ⊕ Fin m → ℝ) →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Sum.inl i))
  let r : (ι ⊕ Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Sum.inr i))
  have hh := (h _ ((p.comp l).prod (e.symm.toContinuousLinearMap.comp r))).exists_of_finite
  convert hh using 1
  apply Set.ext
  intro x
  change (∃ y, (p x,y) ∈ D) ↔ (∃ z, (p x,e.symm z) ∈ D)
  exact ⟨fun ⟨y,hy⟩ => ⟨e y,by rwa [e.symm_apply_apply]⟩,fun ⟨z,hz⟩ => ⟨_,hz⟩⟩

end Known
end Speissegger.TransitionQuestion
