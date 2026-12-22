module

public import Speissegger.Question

/-! # An equivalent germ criterion on the standard quadratic domains -/

@[expose] public section
noncomputable section
namespace Speissegger.Question

set_option autoImplicit false

/-- The image and preimage condition for a negative logarithm is automatic
after shrinking the quadratic domain. The expansion also forces positivity,
analyticity and convergence to zero of the real representative near zero. -/
def ExpansionCriterion : Prop :=
  (∀ f C G s, Expansion f C G s →
    ∃ D > 0, quadratic D ⊆ quadratic C ∧ Expansion f D G s ∧ LogImage D G) ∧
  (∀ f, AlmostRegular f ↔ ∃ C G s, Expansion f C G s)

end Speissegger.Question
