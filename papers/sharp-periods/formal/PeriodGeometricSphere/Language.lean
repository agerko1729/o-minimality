module

public import PeriodGeometricSphere.Cycles

@[expose] public section

/-!
# The full theorem follows from a geometric realization of the sphere class
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricSphere

open scoped Schemes
open AlgebraicBundle GeometricStrata SharpLN.LN
open Sphere AlgSphere
variable {a n q : ℕ} (P : Sphere.System a n q)

open GeometricPeriods SharpLN.Filtration Converse

def Comparison (R : GeometricPeriods.Selection) : Prop :=
  ∀ {a n q : ℕ} (P : Sphere.System a n q) (hn : 0 < n),
    Generic (Represented (proj P) (mark P) n (locus P) (weight P hn) R)
      (RelativeBetti.Geometric.Supports (proj P) (mark P))

variable {R : GeometricPeriods.Selection}

theorem Comparison.contains (h : Comparison R) : Sphere.Contains (strata R) := by
  intro a n q P hn
  rw [← graph P]
  exact GeometricStrata.contains (proj P) (mark P) n (locus P) (weight P hn) R
    (h P hn) (continued P hn)

theorem scope (u : Included (strata R) Boxes.Leaves) (l : Sphere.Contains (strata R)) :
    Common.Scope (strata R) :=
  ⟨(Common.in_box_iff _).mpr u,l.primitive⟩

theorem Comparison.conclusion (h : Comparison R) (u : GeometricPeriods.Admissible R) :
    LocalPeriods.LocalClass.Conclusion (strata R) :=
  LocalPeriods.LocalClass.conclusion (scope (inclusion u) h.contains)

end SharpPeriods.GeometricSphere
