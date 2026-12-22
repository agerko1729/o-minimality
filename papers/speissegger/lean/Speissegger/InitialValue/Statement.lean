module

public import Speissegger.InitialValue.Question

/-!
# A single o-minimal expansion for scalar initial-value problems

The language contains the ordered real field with restricted analytic
functions and exponentiation. Only additional predicates are required.
-/

@[expose] public section
noncomputable section
namespace Speissegger.InitialValue
open Question

set_option autoImplicit false

def Conjecture : Prop :=
  ∃ P : Predicates, OMinimal (language ∅ P) ∧ Families (language ∅ P)

end Speissegger.InitialValue
