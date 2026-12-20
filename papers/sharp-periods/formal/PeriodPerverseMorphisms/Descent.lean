module

public import PeriodPerverseMorphisms.Stalks

@[expose] public section

/-!
# Descent to the rational derived category is equivalent to preservation of the rational lattice span
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open GeometricPeriods AlgebraicBundle HodgeComparison HodgeBundles AnalyticComparison PerversePeriods
attribute [local instance] HasDerivedCategory.standard
variable {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S} {d : ℤ}
  (A : Realization P d) (B : Realization Q d)

open TopologicalSpace Opposite RelativeBetti.Coefficients
local notation "T" => RelativeBetti.Image.space S
local notation "R₀" => RelativeBetti.Rational.forget T
variable {U : Opens (Schemes.Point S)} {x : Schemes.Point S} (hx : x ∈ U)
variable (f : arrow A B) (g : higher P ⟶ higher Q)

def OverQ := ∀ x, MapsTo (Map.fiber f.val x) (MixedComparison.rational A.image x) (MixedComparison.rational B.image x)

theorem overQ (h : Agrees A B f g) : OverQ A B f := by
  intro x
  rw [← rational_range,← rational_range]
  rintro _ ⟨v,rfl⟩
  exact ⟨onStalk g x v,(h _ _).symm⟩

theorem include_inj (U : (Opens T)ᵒᵖ) : Injective ((includeQ A).hom.app U).hom := inj (U := U.unop) A

theorem splits (h : OverQ A B f) : ∃! g : higher P ⟶ higher Q, Links A B f g := by
  let t := includeQ A ≫ (R₀).map (solutionMap f.property)
  have e (U : (Opens T)ᵒᵖ) (v : sourceQ P U.unop) :
      ∃ w, ((includeQ B).hom.app U).hom w = (t.hom.app U).hom v := by
    let s : sections B U.unop := (t.hom.app U).hom v
    have hs : ∀ x ∈ U.unop, s.val x ∈ MixedComparison.rational B.image x :=
      fun x hx => h x (is_rat A hx v)
    exact all_sections B s hs
  let u := Factor.hom t (includeQ B) (include_inj B) e
  have hu : Links A B f u := (Factor.square t (includeQ B) (include_inj B) e).symm
  exact ⟨u,hu,fun w hw => Factor.cancel _ (include_inj B) (hw.symm.trans hu)⟩

theorem rational_of {m : layer P d ⟶ layer Q d} (c : Compares A B f m) : OverQ A B f := by
  obtain ⟨g,rfl⟩ := (q_bijective P Q d).2 m
  exact overQ A B f g ((stalk_iff _ _ _ _).mp ((links _ _ _ _).mp c))

theorem rational_classification :
    (∃! m : layer P d ⟶ layer Q d, Compares A B f m) ↔ OverQ A B f := by
  constructor
  · rintro ⟨a,ha,_⟩
    exact rational_of _ _ _ ha
  intro h
  obtain ⟨g,hg,j⟩ := splits A B f h
  refine ⟨qMap P Q d g,(links _ _ _ _).mpr hg,fun m hm => ?_⟩
  obtain ⟨k,rfl⟩ := (q_bijective P Q d).2 m
  exact congrArg (qMap P Q d) (j k ((links _ _ _ _).mp hm))

end SharpPeriods.PerverseMorphisms
