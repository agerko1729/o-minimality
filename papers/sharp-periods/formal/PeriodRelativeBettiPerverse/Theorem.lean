module

public import PeriodRelativeBettiPerverse.Strata
public import PeriodRelativeBettiPerverse.Gluing

@[expose] public section

/-!
# Rational perverse degrees of relative periods on smooth algebraic strata
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Schemes TopologicalSpace
open scoped Schemes Geometric
attribute [local instance] HasDerivedCategory.standard

structure Claims : Prop where
  strata : ∀ {S X Y : Space} [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    [LocallyOfFiniteType X.hom] [CompactSpace X.left] (p : X ⟶ S) (i : Y ⟶ X) [IsClosedImmersion i.left],
    Conclusion p i
  truncations : ∀ (K : Type) [Field K] (T : TopCat.{0}) (d : ℤ) (X : Objects K T d) (n : ℤ),
    ((t K T d).IsLE X n ↔ ∀ k > n-d, IsZero ((H _ k).obj X.obj)) ∧
    ((t K T d).IsGE X n ↔ ∀ k < n-d, IsZero ((H _ k).obj X.obj))
  formula : ∀ (K : Type) [Field K] (T : TopCat.{0}) (d k : ℤ),
    Nonempty (Hperv K T d (k+d) ⋙ embed K T d ≅ (incl K T d ⋙ H _ k) ⋙ place K T d)
  sections : ∀ (K : Type) [Field K] (T : TopCat.{0}) (F : Sh K T), system K T F →
    ∀ x, ∃ U : Opens T, x ∈ U ∧ ∀ W : Opens T, W ≤ U →
      Nonempty (sect F W ≃ₗ[K] LocallyConstant W (stalk F x))

theorem verified : Claims where
  strata := by intro S X Y _ _ _ _ p i _; exact strata p i
  truncations K _ T d X n := ⟨support_iff K T d X n,cosupport_iff K T d X n⟩
  formula K _ T d k := ⟨localFormula K T d k⟩
  sections := by
    intro K _ T F h x
    obtain ⟨_,s,hs⟩ := h x
    obtain ⟨U,hx,hu⟩ := s.domain hs
    exact ⟨U,hx,fun _ h => ⟨s.sections (s.smaller hu h)⟩⟩

end SharpPeriods.RelativeBetti.Perverse
