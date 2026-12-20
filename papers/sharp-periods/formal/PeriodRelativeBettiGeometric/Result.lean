module

public import PeriodRelativeBettiGeometric.Stratify

@[expose] public section

/-!
# Closed statements on algebraic stratifications and compatible products
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Geometric

open scoped BigOperators

open Set CategoryTheory AlgebraicGeometry
open scoped Schemes

structure Claims : Prop where
  families : ∀ (S : Schemes.Space) [LocallyOfFiniteType S.hom] [CompactSpace S.left]
    (n : ℕ) (X Y : Fin n → Schemes.Space) (p : ∀ i, X i ⟶ S) (f : ∀ i, Y i ⟶ X i)
    [∀ i, LocallyOfFiniteType (X i).hom] [∀ i, CompactSpace (X i).left]
    [∀ i, IsClosedImmersion (f i).left],
      ∃ D : Partition S univ, ∀ T ∈ D.pieces, ∀ i, Supports (p i) (f i) T.support
  change : ∀ (S X Y T : Schemes.Space) (p : X ⟶ S) (f : Y ⟶ X) (u : T ⟶ S) (W : Set S.left),
    Supports p f W → range u.left ⊆ W → Supports (Schemes.pr₂ p u) (Schemes.pullMap p u f) univ

theorem verified : Claims where
  families _ _ _ _ X Y p f _ _ _ := by
    obtain ⟨D,hD⟩ := stratify_many Finset.univ X Y p f
    exact ⟨D,fun T hT i => hD T hT i (Finset.mem_univ _)⟩
  change _ _ _ _ p f u _ := Supports.restricted p f u

end SharpPeriods.RelativeBetti.Geometric
