module

public import PeriodPureThirdKind.Presentation

@[expose] public section

/-! # Presentations on every smooth integral projective curve -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureThirdKind
open Schemes PureProjection
variable {I R:Type} [Fintype I] [LinearOrder I] [CommRing R] [Algebra ℂ R] [IsDomain R]
    {p:I→R}{i j:I}(h:Direction p i j){Y:Space}[Smooth Y.hom]

include h in
theorem projected (D:PureDuo.Two Y (f p i j) (g p i j)):Nonempty (Presentation Y):=by
  let _:=alg p i j
  let _:=alg p j i
  let _:=laur p i j
  have:=bind (PureProjection.a p i j)
  have:=bind (PureProjection.a p j i)
  have:=bind (c p i j)
  have:=h.side.1
  have:=h.flip.side.1
  have:=h.joint.1
  exact reciprocal D h.bases.some h.awayW h.awayE

theorem graded (𝒜:ℕ→Submodule ℂ R)[GradedRing 𝒜][Algebra.FiniteType ℂ R][Curve 𝒜]
    (k:PureProj.space 𝒜≅Y):Nonempty (Presentation Y):=by
  obtain ⟨_,_,_,_,a,b,r⟩:=system 𝒜
  exact projected r ((atlas 𝒜 a b r).ofIso k)

theorem projective (Z:Space)[PureIntrinsic.Projective Z][AlgebraicGeometry.IsIntegral Z.left]
    [SmoothOfRelativeDimension 1 Z.hom]: Nonempty (Presentation Z):=by
  have:=SmoothOfRelativeDimension.smooth 1 Z.hom
  obtain ⟨m,e,v⟩:=PureIntrinsic.Projective.presentation (X:=Z)
  obtain ⟨i,d,t,l,⟨k⟩⟩:=PureIntrinsic.model e
  exact graded (PureEmbedded.G e i) k

end SharpPeriods.PureThirdKind
