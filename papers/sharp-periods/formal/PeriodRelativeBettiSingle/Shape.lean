module

public import PeriodAlgebraicBundleDiagram.Rings
public import PeriodDiagramHomology.Compare

@[expose] public section

/-!
# One affine algebra in column zero
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Single

open scoped BigOperators

open scoped AffineRings

abbrev shape : Diagram.Shape where
  count := 1
  level _ := 0
  edges _ _ := 0
  weight _ _ e := e.elim0
  order _ _ e := e.elim0

variable (K R : Type) [CommRing K] [Algebra ℂ K] [CommRing R] [Algebra ℂ R]
  [Algebra K R] [IsScalarTower ℂ K R]

abbrev rings : AlgebraicBundleDiagram.Rings K shape where
  R _ := R
  map _ _ e := e.elim0
  cancel _ _ := by
    refine Finset.sum_eq_zero fun j _ => ?_
    exact Finset.sum_eq_zero fun e _ => e.elim0

abbrev bundle := (rings K R).bundle

abbrev space (x : Schemes.Character K) := ((bundle K R).fiber x).X (0 : Fin 1)

theorem empty_arrows (D : Diagram.System shape) : D.Cancel := by
  intro i j
  refine Finset.sum_eq_zero fun _ _ => ?_
  exact Finset.sum_eq_zero fun e _ => e.elim0

end SharpPeriods.Hyperdescent.Single
