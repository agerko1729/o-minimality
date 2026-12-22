module

public import Speissegger.QuestionCells
public import Speissegger.BoundaryQuestion
public import Speissegger.Example.Question
public import Speissegger.TransitionQuestion
public import Speissegger.SurfaceQuestion
public import Speissegger.OrderQuestion
public import Speissegger.PolynomialLimits
public import Speissegger.InitialValue.Statement
public import Speissegger.LocalCycles.Question

/-!
# The joint assertion

No result about differential equations or o-minimality is imported
from the research projects. Every symbol used below is defined in
ordinary first-order, real and complex mathematics over Mathlib.
-/

@[expose] public section
noncomputable section
namespace Speissegger
open Question

set_option autoImplicit false

/-- The same germ representatives and the same expansion work across
all degrees, field families, transitions and oriented limits. -/
def Statement : Prop :=
  ∃ (d : germs → ℝ) (P : Predicates),
    let L := language (functions d) P
    CourseAt d ∧ (∀ k, predicates d k ⊆ P k) ∧ OMinimal L ∧
      FamilyQuestion.Families L ∧ SurfaceQuestion.Routes L ∧ OrderQuestion.Families L ∧
      CycleQuestion.CoefficientFamilies L ∧ TransitionQuestion.Consequences L ∧
      LimitQuestion.Limits L ∧ LimitQuestion.PolynomialLimits L ∧
      InitialValue.Families L ∧ LocalCycles.Families L

end Speissegger
