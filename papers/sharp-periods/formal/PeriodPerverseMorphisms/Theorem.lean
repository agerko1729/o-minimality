module

public import PeriodPerverseMorphisms.Mixed

@[expose] public section

/-!
# The rational Riemann–Hilbert comparison on morphisms of relative direct images
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open GeometricPeriods AlgebraicBundle HodgeComparison HodgeBundles AnalyticComparison PerversePeriods
attribute [local instance] HasDerivedCategory.standard

open RelativeBetti.Coefficients (higher)

structure Claims : Prop where
  morphisms : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {d : ℤ}
    (A : Realization P d) (B : Realization Q d),
    Bijective (focus A B) ∧ Bijective (betti A B) ∧ Bijective (qMap P Q d) ∧
    (∀ g : layer P d ⟶ layer Q d, ∃! f, Compares A B f g) ∧
    ∀ f : arrow A B, AlgebraicBundleAction.Linear B.L A.L f.val ∧
      ((∃! g, Compares A B f g) ↔ OverQ A B f) ∧
      ∀ g : higher P ⟶ higher Q, Compares A B f (qMap P Q d g) ↔ Agrees A B f g
  functorial : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q R : Pair S} {d : ℤ}
    (A : Realization P d) (B : Realization Q d) (C : Realization R d),
    focus A A (id A.L.connection) = 𝟙 _ ∧ ∀ (a : arrow A B) (b : arrow B C),
    focus A C (comp a b) = focus A B a ≫ focus B C b
  filtered : ∀ {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {d : ℤ}
    {l k} (A : Realization P d) (B : Realization Q d) (H : Flags A l k) (J : Flags B l k),
    (∀ g, (∃! f, Mixed f g H J) ↔ Preserves g H J) ∧
    ∀ f, (∃! g, Mixed f g H J) ↔ OverQ A B f ∧ Algebraic f H J
  periods : PerversePeriods.Claims
  coefficients : RelativeBetti.Coefficients.Claims
  strictness : MixedStrictness.Claims

theorem verified : Claims where
  morphisms := fun A B => ⟨bijective A B,betti_bijective A B,q_bijective _ _ _,comparison A B,
    fun f => ⟨linear A B f,rational_classification A B f,fun g => (links A B f g).trans (stalk_iff A B f g)⟩⟩
  functorial := fun A B C => ⟨focus_id A,focus_comp A B C⟩
  filtered := fun _ _ H J => ⟨fun g => filtered_lift g H J,fun f => filtered_descend f H J⟩
  periods := PerversePeriods.verified
  coefficients := RelativeBetti.Coefficients.verified
  strictness := MixedStrictness.verified

end SharpPeriods.PerverseMorphisms
