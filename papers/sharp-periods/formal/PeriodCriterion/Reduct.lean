module

public import SharpPfaffian.Extension.Reduct

@[expose] public section

/-!
# Inheriting all ambient charges on sets belonging to a reduct
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Criterion

open scoped BigOperators

open SharpLN SharpLN.LN SharpLN.Filtration SharpLN.Presentation Extension Set

variable {A L R : Assignment} {H : ℕ → ℕ}

/-- A reduct is given by its predicates. Its arbitrary initial prices play no role. -/
def Restricted (A R B : Assignment) (J : ℕ → ℕ) : Prop :=
  Sharp (Extension.restrict A R) B J ∧
  (∀ n (X : Set (RealSpace n)), Expressible B X ↔ Expressible R X) ∧
  ∀ n X F D, Cost A n X F D → Expressible R X → Cost B n X F D

theorem restriction (h : Sharp L A H) (hr : Conservative R L) :
    ∃ B, Restricted A R B (reductRate H) := by
  let T := Extension.restrict A R
  have hs : Sharp T (Extension.restrict A T) (reductRate H) := h.restrict (fun _ _ _ _ ht => ht.1)
  refine ⟨_,hs,fun n X => (hs.expressible X).trans ?_,fun _ _ _ _ hx he =>
    hs.generators _ _ _ _ ⟨hx,he⟩⟩
  constructor
  · rintro ⟨_,_,hx⟩
    exact restrict_conservative.cost hx
  · rintro ⟨F,D,hx⟩
    obtain ⟨f,d,hy⟩ := (h.expressible X).mpr (hr.cost hx)
    exact ⟨f,d,Cost.atom ⟨hy,F,D,hx⟩⟩

end SharpPeriods.Criterion
