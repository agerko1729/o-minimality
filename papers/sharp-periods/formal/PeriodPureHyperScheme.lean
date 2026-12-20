module

public import PeriodPureHyperScheme.Atlas

@[expose] public section

/-! # Smooth projective curves in every genus with computed Hodge numbers -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureHyperScheme
open Koszul Schemes PureCurve PureDouble PureHyperelliptic LaurentPolynomial
variable {g : ℕ} (H : Data g)

abbrev mark := PureAtlas.mark (scheme H)
attribute [local instance] PureAtlas.smooth

structure Result : Prop where
  standard : Proj.Standard ℂ (p H) (grading H)
  proper : IsProper (morphism H).left
  smooth : Smooth (morphism H).left
  opens : Nonempty (PureAtlas.Two (scheme H) H.u H.v)
  strict : PureFibers.strict (morphism H) (mark H)
  numbers : PureTwoRows.Numbers (morphism H) (mark H) g

theorem result : Result H := by
  obtain ⟨a,b⟩ := PureHyperelliptic.curve (morphism H) (mark H) H (atlas H)
  exact ⟨standard H,proper H,smooth H,⟨atlas H⟩,a,b⟩

variable {X Y : Space} (f : X ⟶ affine ℂ) (b : Y ⟶ X)
  [IsClosedImmersion b.left] [Smooth f.left] [Smooth (b ≫ f).left]
  [IsSeparated f.left] [CompactSpace X.left] [IsEmpty Y.left]

theorem transfer (e : scheme H ≅ X) : PureFibers.strict f b ∧ PureTwoRows.Numbers f b g :=
  PureHyperelliptic.curve _ _ H ((atlas H).ofIso e)

structure Claims : Prop where
  models : ∀{g}(H : Data g),Result H
  family : ∀g,Result (exampleCurve g)
  isomorphic : ∀{g}(H : Data g) {X Y : Space} (f : X ⟶ affine ℂ) (b : Y ⟶ X)
    [IsClosedImmersion b.left] [Smooth f.left] [Smooth (b ≫ f).left]
    [IsSeparated f.left] [CompactSpace X.left] [IsEmpty Y.left],
    (scheme H ≅ X) → PureFibers.strict f b ∧ PureTwoRows.Numbers f b g

theorem verified : Claims where
  models := result
  family g := result (exampleCurve g)
  isomorphic H _ _ f b _ _ _ _ _ _ e := transfer H f b e

end SharpPeriods.PureHyperScheme
