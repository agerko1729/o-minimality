module

public import Speissegger.TransitionAnswer.Sections
public import Speissegger.CycleAnswer

@[expose] public section

/-! # Joint scalar transitions and their finite compositions -/

noncomputable section
namespace Speissegger

theorem transition_answer : TransitionQuestion.Conjecture :=
  TransitionQuestion.of_cycle_question cycle_answer

end Speissegger
