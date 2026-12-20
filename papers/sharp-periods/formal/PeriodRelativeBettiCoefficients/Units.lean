module

public import PeriodRelativeBettiCoefficients.Functors

@[expose] public section

/-!
# Sheafification of a scalar comparison and the adjunction unit
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite
open Rational (ModC ModQ preExc preRes sheaf complexify forget commuteExc adjunction)

variable (B : TopCat.{0})
abbrev categorical := Rational.scalarAdj.whiskerRight (Opens B)ᵒᵖ
abbrev sQ := sheafificationAdjunction (Rational.J B) ModQ
abbrev sC := sheafificationAdjunction (Rational.J B) ModC

theorem adj_compare (X : Rational.Psh B) (Y : TopCat.Presheaf ModC B)
    (A : CategoryTheory.Sheaf (Rational.J B) ModC) (u : (preExc B).obj X ⟶ Y) (a : (Image.sheafify B).obj Y ⟶ A)
    (b : (Rational.sheaf B).obj X ⟶ (Rational.forget B).obj A)
    (h : (categorical B).unit.app X ≫ (preRes B).map (u ≫ toSheafify (Rational.J B) Y ≫ a.hom) =
        toSheafify (Rational.J B) X ≫ b.hom) :
    (adjunction B).homEquiv _ _ ((commuteExc B).hom.app X ≫ (Image.sheafify B).map u ≫ a) = b := by
  let R := (sQ B).comp (adjunction B)
  let T := (categorical B).comp (sC B)
  let f := (Image.sheafify B).map u ≫ a
  have he : R.homEquiv _ _ ((commuteExc B).hom.app X ≫ f) = T.homEquiv _ _ f := by
    change R.homEquiv _ _ ((R.leftAdjointUniq T).hom.app X ≫ f) = _
    erw [Adjunction.homEquiv_naturality_right,Adjunction.homEquiv_leftAdjointUniq_hom_app]
    rfl
  apply ((sQ B).homEquiv X _).injective
  have hl := (sQ B).comp_homEquiv (adjunction B)
  have hr := (categorical B).comp_homEquiv (sC B)
  unfold R T at he
  rw [hl,hr] at he
  refine he.trans ?_
  change (categorical B).homEquiv X _ ((sC B).homEquiv _ _ ((Image.sheafify B).map u ≫ a)) =
    (sQ B).homEquiv _ _ b
  erw [(sC B).homEquiv_naturality_left u a]
  exact h

end SharpPeriods.RelativeBetti.Coefficients
