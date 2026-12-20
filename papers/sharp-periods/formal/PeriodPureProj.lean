module

public import PeriodPureProj.Line

@[expose] public section

/-! # Canonical integral Hodge structures of the projective line and its isomorphic fibers -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureProj
open Koszul SmoothProj Schemes

attribute [local instance] PureAtlas.smooth PureFibers.smooth PureFibers.compact
structure Claims : Prop where
  proper : ∀ {ι R : Type} [CommRing R] [Algebra ℂ R] [Nontrivial R] [Algebra.FiniteType ℂ R]
    (𝒜 : ℕ → Submodule ℂ R) [GradedRing 𝒜] (p : ι → R), Proj.Standard ℂ p 𝒜 →
      IsProper (SmoothProj.structureMap 𝒜)
  absolute : Smooth Line.morphism.left ∧ IsProper Line.morphism.left ∧
    Nonempty (PureAtlas.LineAtlas Line.scheme) ∧ PureAtlas.TateType Line.morphism (PureAtlas.mark Line.scheme)
  fiber : ∀ {B : Space} [Smooth B.hom] (P : GeometricPeriods.Pair B) (x : Point B)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) x).left],
    (Line.scheme ≅ pull P.p x) → PureFibers.Conclusion P x

theorem verified : Claims where
  proper 𝒜 _ p h := proper 𝒜 p h
  absolute := ⟨Line.smooth,Line.isProper,⟨Line.presentation⟩,Line.hodge⟩
  fiber P x _ _ _ _ := Line.geometric P x

end SharpPeriods.PureProj
