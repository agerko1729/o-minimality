module

public import PeriodGeometricComparison.Choice
public import PeriodGeometricDirect.Spheres
public import PeriodGeometricDirect.Realize

@[expose] public section

/-!
# Sharp filtration and quantitative bounds in the geometric period language
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricComparison

open GeometricPeriods GeometricDirect AlgebraicBundle SharpLN.Filtration SharpLN.LN
open scoped Schemes
variable (g : GaussManin)

/-- Periods on Gauss–Manin strata of finite-type complex algebraic pairs.
The shifted analytic de Rham complex realizes the relative direct image.
Regularity includes the points at infinity of algebraic curves. -/
def periods := strata regular

include g in
theorem strata_eq : periods = strata GeometricPeriods.arithmetic :=
  congrArg strata (equal g)

include g in
theorem scope : Common.Scope periods := by
  rw [strata_eq g]
  exact GeometricDirect.scope g

include g in
theorem estimates : LocalPeriods.LocalClass.Conclusion periods :=
  LocalPeriods.LocalClass.conclusion (scope g)

include g in
theorem chosen {C : Selection} (h : Choice C) :
    LocalPeriods.LocalClass.Conclusion (strata C) := by
  rw [language g h]
  exact estimates g

include g in
theorem all_strata {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X)
    [IsClosedImmersion i.left] (k : ℕ) : GeometricStrata.Stratified p i k regular := by
  rw [equal g]
  exact GeometricDirect.stratified p i k g

end SharpPeriods.GeometricComparison
