module

public import Speissegger.TransitionAnswer.Functions

@[expose] public section

/-!
# The scalar conclusions are first-order consequences

This module uses only Mathlib and the independent statements.
It works in any of the displayed real-field languages.
-/

noncomputable section
open Set
namespace Speissegger.TransitionQuestion
open Question

set_option autoImplicit false

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (ℝ → ℝ)} {P : Predicates} {R : Set (A × E × E)}

theorem Known.tests (h : Known (Question.language U P) R) : ScalarTests (Question.language U P) R := by
  intro I O hI hO
  let p := ContinuousLinearMap.id ℝ (((A × ℝ × ℝ) × E) × E)
  let a := fst (fst (fst p))
  let u := fst (snd (fst (fst p)))
  let v := snd (snd (fst (fst p)))
  let x := snd (fst p)
  let y := snd p
  have hi := (known hI).pull ((a.prod u).prod x)
  have hr := h.pull (a.prod (x.prod y))
  have ho := (known hO).pull ((a.prod v).prod y)
  exact (hi.inter (hr.inter ho)).ex.ex.result

theorem gate_tests {V : A × E → E} {D : Set (A × E)} {M : Set E}
    (h : FamilyQuestion.FirstReturns (Question.language U P) D V M) : GateTests (Question.language U P) V D M := by
  intro W H hw hh hs hc hd
  exact (known (h W H hw hh hs hc hd).1.given).tests

theorem tolerance_tests {T : Set ((A × Plane × Plane) × ℝ)}
    (h : FamilyQuestion.Names (Question.language U P) T) : ScalarTests (Question.language U P) (withTolerance T) := by
  let p := ContinuousLinearMap.id ℝ ((A × ℝ) × Plane × Plane)
  exact ((known h.given).pull (((fst (fst p)).prod (snd p)).prod (snd (fst p)))).tests

theorem local_tests {V : A × Plane → Plane} {a : A} {γ : ℝ → Plane}
    (h : FamilyQuestion.LocalTransitions (Question.language U P) V a γ) :
    LocalTests (Question.language U P) V a γ := by
  obtain ⟨B,hB,hb,d,hd,h⟩ := h
  refine ⟨B,hB,hb.given,d,hd,fun Y hY => ?_⟩
  exact ⟨tolerance_tests (h Y hY).1,tolerance_tests (h Y hY).2⟩

theorem consequences (U : Set (ℝ → ℝ)) (P : Predicates) : Consequences (Question.language U P) := by
  intro A _ _ _
  refine ⟨fun _ _ _ _ => ⟨fun _ h => (known h).tests,fun _ _ _ => gate_tests⟩,
    fun _ _ _ => local_tests,fun _ _ h g => ((known h).inter (known g)).result,
    fun Gs h => ⟨(Known.composed Gs (fun G hG => known (h G hG))).result,single_composition Gs⟩⟩

theorem of_cycle_question (h : CycleQuestion.Conjecture) : Conjecture := by
  obtain ⟨d,P,hd,hp,hm,hf,hc⟩ := h
  exact ⟨d,P,hd,hp,hm,hf,hc,consequences _ _⟩

end Speissegger.TransitionQuestion
