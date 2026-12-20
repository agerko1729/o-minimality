module

public import PeriodGeometricDirect.Forms
public import PeriodGeometricSphere.Language

@[expose] public section

/-!
# The quantitative theorem in the arithmetic Gauss–Manin language
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDirect

open AlgSphere GeometricPeriods
open scoped Schemes

theorem spheres (g : GaussManin) : GeometricSphere.Comparison arithmetic := by
  intro a n q P hn
  exact forms (regions P) (baseFrame a) (frame P) (fun _ : Fin 1 => omega P) (fun _ => closed P hn)
    (GeometricSphere.locus P) (GeometricSphere.semialgebraic P) g

theorem scope (g : GaussManin) : Common.Scope (strata arithmetic) :=
  GeometricSphere.scope (inclusion globally_nilpotent) (GeometricSphere.Comparison.contains (spheres g))

theorem estimates (g : GaussManin) : LocalPeriods.LocalClass.Conclusion (strata arithmetic) :=
  LocalPeriods.LocalClass.conclusion (scope g)

end SharpPeriods.GeometricDirect
