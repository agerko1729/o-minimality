module

public import PeriodGeometricDirect.Horizontal
public import PeriodGeometricDiagram.Characters
public import PeriodAlgebraicBundleTransport

@[expose] public section

/-!
# The period equation and arithmeticity of the diagram Gauss–Manin connection
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDirect

theorem gaussManin : GaussManin := by
  intro K _ _ _ _ G B _ k T
  refine ⟨AlgebraicBundleRealization.arithmetic T,GeometricDiagram.equation T _ ?_⟩
  intro O ho b hb
  exact AlgebraicBundleTransport.solves T O ho b hb

end SharpPeriods.GeometricDirect
