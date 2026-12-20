module

public import PeriodPerverseMorphisms.Derived
public import PeriodGeometricComparison

@[expose] public section

/-!
# Every derived morphism of the shifted geometric objects is algebraic
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open GeometricPeriods AlgebraicBundle HodgeComparison HodgeBundles AnalyticComparison PerversePeriods
attribute [local instance] HasDerivedCategory.standard
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S} {d : ℤ}
  (A : Realization P d) (B : Realization Q d)

abbrev arrow := Flat A.L.connection B.L.connection

def focus (f : arrow A B) : source P d ⟶ source Q d :=
  A.comparison.hom ≫ (shiftFunctor _ d).map (deRham f) ≫ B.comparison.inv

theorem square (f : arrow A B) :
    focus A B f ≫ B.comparison.hom = A.comparison.hom ≫ (shiftFunctor _ d).map (deRham f) := by
  simp only [focus,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem frames : DefinableFrames A.L.connection :=
  (GeometricComparison.verified.rational A.image A.regular).frames A.L.connection

theorem bijective : Bijective (focus A B) := by
  have h := derived (frames A) (frames B)
  constructor
  · intro f g e
    apply h.1
    apply (shiftFunctor _ d).map_injective
    apply (cancel_epi A.comparison.hom).mp
    rw [← square,← square,e]
  intro e
  obtain ⟨g,hg⟩ := (shiftFunctor _ d).map_surjective (A.comparison.inv ≫ e ≫ B.comparison.hom)
  obtain ⟨f,hf⟩ := h.2 g
  refine ⟨f,(cancel_mono B.comparison.hom).mp ?_⟩
  rw [square,hf,hg,Iso.hom_inv_id_assoc]

def correspondence := Equiv.ofBijective (focus A B) (bijective A B)

theorem unique (g : source P d ⟶ source Q d) : ∃! f : arrow A B,
    A.comparison.hom ≫ (shiftFunctor _ d).map (deRham f) = g ≫ B.comparison.hom := by
  obtain ⟨f,h⟩ := (bijective A B).2 g
  exact ⟨f,(square _ _ _).symm.trans (congrArg (· ≫ B.comparison.hom) h),fun f' h' => (bijective A B).1
    ((cancel_mono B.comparison.hom).mp ((square _ _ _).trans (by rw [h]; exact h')))⟩

end SharpPeriods.PerverseMorphisms
