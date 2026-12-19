module

public import PeriodSlots.Folds
public import PeriodSlots.Expansion

@[expose] public section

/-!
# Polynomial occurrences as trees over a common array of slots
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

variable {L h d n : ℕ}

def nodes (h d : ℕ) := (h+d).choose h*(3*h+4)+1

/-- The coefficient and fiber variables may occupy arbitrary
positions in the ambient list of identifiers. -/
def occurrence (σ : Fin (count L h d) → Fin n) (τ : Fin h → Fin n) (j : Fin L) (z : RealSpace n) :=
  eval (z ∘ τ) (polynomial (L := L) (h := h) (d := d) (z ∘ σ) j)

theorem represented (σ : Fin (count L h d) → Fin n) (τ : Fin h → Fin n) (j : Fin L) :
    Tree.Represents (occurrence (d := d) σ τ j) d (nodes h d) := by
  classical
  let f (m : Powers h d) (i : Fin h) (z : RealSpace n) := z (τ i) ^ m.val i
  have hp (m : Powers h d) (i : Fin h) : Tree.Represents (f m i) d 2 :=
    Tree.Represents.power _ _ ((Finsupp.le_degree _ _).trans m.property)
  let g (m : Powers h d) (z : RealSpace n) := z (σ (index L h d (j,m))) * ∏ i, f m i z
  have hg (m : Powers h d) : Tree.Represents (g m) d (3*h+3) := by
    have hh := (Tree.Represents.coord (σ (index L h d (j,m)))).mul (Tree.Represents.prod Finset.univ (hp m))
    rw [Finset.card_univ,Fintype.card_fin,show 1+(h*(2+1)+1)+1=3*h+3 by omega] at hh
    exact hh
  have he : occurrence (d := d) σ τ j = (fun z => ∑ m, g m z) := by
    funext z
    exact assemble_eval _ _
  rw [he]
  simpa only [Finset.card_univ,powers_card,nodes,show 3*h+3+1=3*h+4 by omega] using
    Tree.Represents.sum Finset.univ hg

theorem recovers (p : Fin L → RPoly h) (hp : ∀ j, (p j).totalDegree ≤ d)
    (σ : Fin (count L h d) → Fin n) (τ : Fin h → Fin n) (j : Fin L) (z : RealSpace n)
    (hz : z ∘ σ = coefficients (d := d) p) :
    occurrence (d := d) σ τ j z = eval (z ∘ τ) (p j) := by
  rw [occurrence,hz,polynomial_coefficients p hp]

end SharpPeriods.Slots
