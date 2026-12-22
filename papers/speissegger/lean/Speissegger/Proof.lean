module

public import Speissegger.Statement
public import Speissegger.AnswerCourse
public import Speissegger.PolynomialLimitAnswer
public import Speissegger.SurfaceAnswer
public import Speissegger.OrderAnswer
public import Speissegger.TransitionAnswer
public import Speissegger.InitialValue
public import Speissegger.LocalCycles

/-! # A single expansion of the real field -/

@[expose] public section
noncomputable section
open DulacOmin
namespace Speissegger

set_option autoImplicit false

theorem main : Statement := by
  obtain ⟨d,hd,hf,hp⟩ := Question.simultaneous
  let U := Question.functions d
  let P := Named.allRelations sourceAtoms
  have small : Question.OMinimal (Question.expansion d) :=
    Question.minimal (Question.interprets hf hp)
  have big : Interprets sourceAtoms (FamilyQuestion.expanded U) :=
    Question.interprets hf (fun _ _ h => h)
  exact ⟨d,P,Question.course_at hd small,hp,Question.minimal big,
    FamilyQuestion.families big,SurfaceQuestion.routes big,OrderQuestion.families big,CycleQuestion.families big,
    TransitionQuestion.consequences U P,LimitQuestion.limits U,LimitQuestion.polynomial_limits U,
    InitialValue.families U,LocalCycles.families big⟩

end Speissegger
