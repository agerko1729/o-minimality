module

public import PeriodRelativeBettiRealization.Canonical
public import PeriodRelativeBettiRealization.Detection

@[expose] public section

/-!
# Rational perverse comparison uniquely determines the regular left module
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.PerversePeriods

open scoped BigOperators

open CategoryTheory AlgebraicGeometry GeometricPeriods AlgebraicBundle
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [Smooth S.hom] {P : Pair S} {d : ℤ}

namespace Realization
variable (A B : Realization P d)

/-- Commutation in the derived category with the two given
isomorphisms out of the complexified rational perverse direct image.
The map on the analytic de Rham complex is induced by the left
differential module map. -/
def Commutes (f : A.M ⟶ B.M) : Prop :=
  ∃ h : RationalMorphism.Flat B.L.connection A.L.connection f,
    A.comparison.hom ≫ (shiftFunctor _ d).map (DerivedCategory.Q.map (AnalyticComparison.chain h)) =
      B.comparison.hom

def Corresponds (e : A.M ≅ B.M) : Prop :=
  AlgebraicBundleAction.Isomorphism B.L A.L e ∧ Commutes A B e.hom

variable {A B}

theorem Commutes.unique {f g : A.M ⟶ B.M} (h : Commutes A B f) (k : Commutes A B g) : f = g := by
  obtain ⟨u,v⟩ := h
  obtain ⟨s,t⟩ := k
  apply derived_faithful u s
  exact (shiftFunctor _ d).map_injective ((cancel_epi A.comparison.hom).mp (v.trans t.symm))

theorem Matches.commutes {e : A.M ≅ B.M} (h : Matches A B e) : Commutes A B e.hom := by
  have r := (matches_iff A B e).mp h
  refine ⟨r.2.1,?_⟩
  have a := AnalyticComparison.shifted r d
  have ha := AnalyticComparison.undo A.image.F A.image.comparison
  have hb := AnalyticComparison.undo B.image.F B.image.comparison
  erw [ha,hb] at a
  rw [← A.recovers,← B.recovers]
  refine (Category.assoc (bridge P d).hom A.image.comparison.hom _).trans ?_
  exact congrArg ((bridge P d).hom ≫ ·) a

theorem corresponds_iff (e : A.M ≅ B.M) : Corresponds A B e ↔ Matches A B e := by
  refine ⟨fun h => ?_,fun h => ⟨h.2,h.commutes⟩⟩
  obtain ⟨f,hf,_⟩ := A.unique B
  have he : e = f := Iso.ext (h.2.unique hf.commutes)
  rw [he]
  exact hf

variable (A B)

/-- Uniqueness uses only the specified rational Riemann–Hilbert
comparison and left differential linearity. Period compatibility
is a consequence. -/
theorem compare : ∃! e : A.M ≅ B.M, Corresponds A B e := by
  simp only [corresponds_iff]
  exact A.unique B

/-- Even among all flat maps, comparison forces invertibility. -/
theorem morphisms {f : A.M ⟶ B.M} (h : Commutes A B f) :
    ∃! e : A.M ≅ B.M, Corresponds A B e ∧ e.hom = f := by
  obtain ⟨e,he,hu⟩ := A.compare B
  exact ⟨e,⟨he,he.2.unique h⟩,fun _ h' => hu _ h'.1⟩

end Realization

end SharpPeriods.PerversePeriods
