module

public import PeriodGeometricGlobal.Image
public import PeriodGeometricScalar

@[expose] public section

/-!
# Expansion by scalar graphs of the constructed algebraic Gauss–Manin bundles
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricGlobal

open GeometricPeriods AlgebraicBundle
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (d : ℤ)

open SharpLN.Filtration SharpLN.LN Converse

def canonical : Selection := fun {_ _ P} E => E = image P d

theorem choice : GeometricComparison.Choice (canonical d) where
  regular h := by rw [show _ = image _ d from h]; exact regular _ d
  complete _ := ⟨image _ d,rfl⟩

/-- No comparison, growth condition, diagram or arithmetic certificate
is part of a generator. The bundle is constructed from the family. -/
def language : Assignment := GeometricScalar.language (canonical d)

theorem eq_scalar : language d = GeometricScalar.periods := GeometricScalar.choice (choice d)

theorem independent {C : Selection} (h : GeometricComparison.Choice C) :
    GeometricScalar.language C = language d := (GeometricScalar.choice h).trans (eq_scalar d).symm

theorem scope : Common.Scope (language d) := by
  rw [eq_scalar]
  exact GeometricScalar.scope

theorem equivalent (n : ℕ) (X : Set (RealSpace n)) :
    Def (language d) X ↔ Def GeometricComparison.periods X := by
  rw [eq_scalar]
  exact GeometricScalar.same _ _ _

theorem graphs {D : Image P} (h : RegularSingular D.F) {k v : ℕ}
    {U : Locus.Domain S k} {a : Reading P k v} {f : RealSpace k → Hodge.Vec v}
    (ha : D.Algebraic U a) (hb : Branch P U a f) :
    Def (language d) (Cycles.mapGraph (Locus.domain U) (Grid.split ∘ f)) := by
  rw [eq_scalar]
  exact GeometricScalar.graph D (GeometricScalar.reads GeometricComparison.regular) h ha hb

theorem estimates : LocalPeriods.LocalClass.Conclusion (language d) := LocalPeriods.LocalClass.conclusion (scope d)

end SharpPeriods.GeometricGlobal
