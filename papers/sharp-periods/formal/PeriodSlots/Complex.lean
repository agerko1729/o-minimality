module

public import PeriodSlots.Expansion
public import PeriodGeometry.GridSigns

@[expose] public section

/-!
# Real slots for complex fiber polynomials
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

variable {L h d : ℕ}

/-- Real and imaginary parts are slots even at a zero coefficient. -/
def complexCount (L h d : ℕ) := count L h d + count L h d

theorem complexCount_eq (L h d : ℕ) : complexCount L h d = 2*L*(h+d).choose h := by
  unfold complexCount count
  ring

def complexSlots (p : Fin L → CPoly h) : RealSpace (complexCount L h d) :=
  Grid.split (coefficients (d := d) p)

def complexPolynomials (c : RealSpace (complexCount L h d)) : Fin L → CPoly h :=
  polynomial (d := d) (Grid.join (Fin.append (0 : RealSpace 0) c))

theorem complex_slots (p : Fin L → CPoly h) (hp : ∀ i, (p i).totalDegree ≤ d) :
    complexPolynomials (d := d) (complexSlots p) = p := by
  rw [complexPolynomials,complexSlots,Grid.join_split]
  exact polynomial_coefficients p hp

/-- All the coefficients may vary with the parameters. -/
theorem complex_family {α : Type*} (p : α → Fin L → CPoly h)
    (hp : ∀ t i, (p t i).totalDegree ≤ d) :
    ∃ c : α → RealSpace (complexCount L h d), ∀ t j x,
      eval x (complexPolynomials (d := d) (c t) j) = eval x (p t j) := by
  refine ⟨fun t => complexSlots (p t),fun t j x => ?_⟩
  rw [complex_slots _ (hp t)]

end SharpPeriods.Slots
