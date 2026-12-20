module

public import PeriodRelativeBettiComplex.Grid
public import PeriodRelativeBettiComplex.Contract
public import PeriodRelativeBettiComplex.Alternating

@[expose] public section

/-!
# Two comparisons for systems with simplicial resolutions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

theorem constant_acyclic (C : Complex) : (constant C).total.Acyclic := by
  refine (constant C).contract (fun _ => Map.id C) fun i x => ?_
  cases i with
  | zero => exact alternate_one _ _
  | succ i =>
    change copy C (i+1+1) x + copy C (i+1) x = x
    rw [copy_next,sub_add_cancel]

namespace Grid

variable (A : Grid) (h : ∀ j, (A.column j).total.Acyclic)

include h

/-- If all positive rows of a resolution are acyclic then
so is the row being resolved. -/
theorem base (he : ∀ i, (A.rows (i+1)).total.Acyclic) : (A.rows 0).total.Acyclic :=
  (A.outer.quasi (A.columns h)).across.mp (A.outer.tail.vanishes he)

/-- In the nerve of a map, suppose the diagonal from the first
positive row into every higher row is a quasi-isomorphism.
Then the map from the first positive row to the augmented row
is itself a quasi-isomorphism. -/
theorem descent (f : (constant ((A.rows 1).total)).tail.Hom A.outer.tail)
    (hf : ∀ i, (f.atRow i).Quasi) (h₀ : ∀ x, f.atRow 0 x = x) : (A.step 0).map.Quasi := by
  let T := constant ((A.rows 1).total)
  have hm : A.outer.augment.comp f.map = (A.step 0).map.comp T.augment := by
    apply Map.ext
    intro x
    change (A.step 0).map (f.atRow 0 (x 0)) = (A.step 0).map (copy _ 1 (x 0))
    rw [h₀,show copy _ 1 (x 0) = x 0 from alternate_one _ _]
  have hu := (A.outer.quasi (A.columns h)).comp (f.quasi hf)
  rw [hm] at hu
  exact hu.right (T.quasi (constant_acyclic _))

end Grid

end SharpPeriods.Hyperdescent
