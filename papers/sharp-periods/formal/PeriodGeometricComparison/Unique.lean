module

public import PeriodGeometricComparison.Identify
public import PeriodGeometricPeriods.Criteria

@[expose] public section

/-!
# Uniqueness of the mixed comparison as a flat algebraic isomorphism
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricComparison

open GeometricPeriods AlgebraicBundle
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} (D E : Image P)

def IsComparison (e : E.M ≅ D.M) : Prop :=
  (Matches D E e.hom ∧ Matches E D e.inv) ∧
    RationalMorphism.Flat D.F E.F e.hom ∧ RationalMorphism.Flat E.F D.F e.inv

theorem unique (h : Rational D.F) (e : RegularSingular E.F) :
    ∃! A : E.M ≅ D.M, IsComparison D E A := by
  obtain ⟨A,⟨ha,hb⟩,hc⟩ := RationalMorphism.regular_iso (parallelIso D E) h e
  exact ⟨A,⟨(identifies D E A).mp ha,hb⟩,fun B ht => hc _ ⟨(identifies D E B).mpr ht.1,ht.2⟩⟩

/-- For a graded-polarizable mixed image this result also follows
directly from the integral lattice, without a diagram. -/
theorem mixed (h : RegularSingular D.F) (m : D.Graded) (e : RegularSingular E.F) :
    ∃! A : E.M ≅ D.M, IsComparison D E A :=
  unique D E (D.rational h m) e

variable {D E} {k v : ℕ} {U : Locus.Domain S k} {a : GeometricPeriods.Reading P k v}

theorem Matches.algebraic {m : E.M ⟶ D.M} (h : Matches D E m) (e : E.Algebraic U a) :
    D.Algebraic U a := by
  obtain ⟨J,hJ,he⟩ := e
  refine ⟨J,hJ,fun T hT => ?_⟩
  obtain ⟨s,hs⟩ := he T hT
  refine ⟨fun i => m.app _ (s i), fun t x hx => ?_⟩
  rw [hs t x hx]
  exact funext fun b => funext fun i => (h _ (s i) x hx.1 b).symm

theorem IsComparison.equivalent {m : E.M ≅ D.M} (h : IsComparison D E m) :
    E.Algebraic U a ↔ D.Algebraic U a :=
  ⟨h.1.1.algebraic,h.1.2.algebraic⟩

end SharpPeriods.GeometricComparison
