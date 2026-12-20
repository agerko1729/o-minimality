module

public import PeriodPureIntrinsic.Model

@[expose] public section

/-! # Projectivity of a complex scheme and compactness of its complex points -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureIntrinsic
open Schemes PureEmbedded
attribute [local instance] MvPolynomial.gradedAlgebra PureAtlas.smooth PureFibers.smooth PureFibers.compact PureFibers.joint_smooth
variable {X Y U T:Space} {m n:ℕ} (f:X⟶PureProjective.scheme m) [IsClosedImmersion f.left]

class Projective (X:Space) : Prop where
  presentation : ∃m,∃f:X⟶PureProjective.scheme m, IsClosedImmersion f.left

include f in
theorem projective : Projective X:=⟨m,f,inferInstance⟩

variable (X) [Projective X]
abbrev map:=PureAtlas.structureMap X
abbrev mark:=PureAtlas.mark X

theorem proper : IsProper (map X).left:=by
  obtain ⟨m,v,w⟩:=Projective.presentation (X:=X)
  change IsProper X.hom
  rw [←v.w]
  exact inferInstanceAs (IsProper (v.left ≫ (PureProjective.morphism m).left))

theorem points : CompactSpace (Point X):=by
  obtain ⟨m,v,w⟩:=Projective.presentation (X:=X)
  exact PureCompact.subspace v

theorem compact : CompactSpace X.left:=by
  obtain ⟨m,v,w⟩:=Projective.presentation (X:=X)
  have:CompactSpace (PureProjective.scheme m).left:=inferInstance
  exact v.left.isClosedEmbedding.compactSpace

variable [SmoothOfRelativeDimension 1 X.hom]
omit [Projective X] in
theorem regular : Smooth (map X).left:=SmoothOfRelativeDimension.smooth 1 X.hom

end SharpPeriods.PureIntrinsic
