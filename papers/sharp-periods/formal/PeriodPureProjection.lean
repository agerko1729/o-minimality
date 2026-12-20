module

public import PeriodPureProjection.Standard

@[expose] public section

/-! # Integral Hodge structures of smooth integral projective curves -/

noncomputable section
open Set
open Function (Injective Surjective)
open scoped Classical
namespace SharpPeriods.PureProjection
open PureNormalization (Poly eval System)
open PureCurve (P L)
variable {I R:Type} [CommRing R] [Algebra ℂ R] (p:I→R) (i j:I)

open CategoryTheory AlgebraicGeometry Schemes
attribute [local instance] PureAtlas.smooth PureFibers.smooth PureFibers.compact PureFibers.joint_smooth

variable (𝒜:ℕ→Submodule ℂ R) [GradedRing 𝒜]
abbrev X:=PureProj.space 𝒜
abbrev morphism:=PureAtlas.structureMap (X 𝒜)
abbrev mark:=PureAtlas.mark (X 𝒜)

class Curve:Prop where
  standard : Standard 𝒜
  dimension : ringKrullDim R=2 ∨ Algebra.trdeg ℂ R=2

variable [IsDomain R] [Algebra.FiniteType ℂ R] [Curve 𝒜]

theorem system : ∃(n:ℕ)(q:Fin n→R)(i j:Fin n),(∀k,q k∈𝒜 1) ∧ Surjective (eval q) ∧ Direction q i j:=
  projection 𝒜 Curve.standard (Curve.dimension (𝒜:=𝒜))

instance proper : IsProper (morphism 𝒜).left:=by
  obtain ⟨_,p,_,_,a,b,_⟩:=system 𝒜
  exact PureProj.proper 𝒜 p (Proj.standard ℂ p 𝒜 a b)

instance compact : CompactSpace (X 𝒜).left:=by
  obtain ⟨_,p,_,_,a,b,_⟩:=system 𝒜
  exact PureProj.compact 𝒜 p (Proj.standard ℂ p 𝒜 a b)

instance points : CompactSpace (Point (X 𝒜)):=by
  obtain ⟨_,p,_,_,a,b,_⟩:=system 𝒜
  exact PureCompact.projective 𝒜 p a b

variable {U Y:Space} (t:U⟶affine ℂ) (l:Y⟶U)
    [IsClosedImmersion l.left] [Smooth t.left] [Smooth (l ≫ t).left] [IsSeparated t.left]
    [CompactSpace U.left] [IsEmpty Y.left]

theorem transfer (e:X 𝒜≅U):
    ∃n,PurePolar.Realized t (DeligneCech.empty l) ∧ PureHyperHodge.Curve t l n:=by
  obtain ⟨_,_,_,_,a,b,h⟩:=system 𝒜
  exact isomorphic 𝒜 a b h t l e

theorem curve [Smooth (morphism 𝒜).left]:
    ∃n,PurePolar.Realized (morphism 𝒜) (DeligneCech.empty (mark 𝒜)) ∧ PureHyperHodge.Curve (morphism 𝒜) (mark 𝒜) n :=
  transfer 𝒜 _ _ (Iso.refl _)

variable {T:Space} [Smooth T.hom] (P:GeometricPeriods.Pair T) (z:Point T)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) z).left]

theorem fiber (v:X 𝒜 ≅ pull P.p z) : PureFibers.Conclusion P z := by
  obtain ⟨_,_,k⟩:=transfer 𝒜 (pr₂ P.p z) (pullMap P.p z P.i) v
  exact PureTransfer.pure P z k.strict (k.purity _).1

structure Claims : Prop where
  projection : ∀{R:Type}[CommRing R] [Algebra ℂ R](𝒜:ℕ→Submodule ℂ R) [GradedRing 𝒜]
    [IsDomain R] [Algebra.FiniteType ℂ R] [Curve 𝒜],IsProper (morphism 𝒜).left ∧
      ∃(n:ℕ)(q:Fin n→R)(i j:Fin n),(∀k,q k∈𝒜 1) ∧ Surjective (eval q) ∧ Direction q i j ∧
        Nonempty (PureDuo.Two (X 𝒜) (f q i j) (g q i j))
  scheme : ∀{R:Type}[CommRing R] [Algebra ℂ R](𝒜:ℕ→Submodule ℂ R) [GradedRing 𝒜]
    [IsDomain R] [Algebra.FiniteType ℂ R] [Curve 𝒜] [Smooth (morphism 𝒜).left],
    ∃n,PurePolar.Realized (morphism 𝒜) (DeligneCech.empty (mark 𝒜)) ∧ PureHyperHodge.Curve (morphism 𝒜) (mark 𝒜) n
  transfer : ∀{R:Type}[CommRing R] [Algebra ℂ R](𝒜:ℕ→Submodule ℂ R) [GradedRing 𝒜]
    [IsDomain R] [Algebra.FiniteType ℂ R] [Curve 𝒜] {U Y:Space} (t:U⟶affine ℂ) (l:Y⟶U)
    [IsClosedImmersion l.left] [Smooth t.left] [Smooth (l ≫ t).left] [IsSeparated t.left]
    [CompactSpace U.left] [IsEmpty Y.left], (X 𝒜≅U) →
    ∃n,PurePolar.Realized t (DeligneCech.empty l) ∧ PureHyperHodge.Curve t l n
  fiber : ∀{R:Type}[CommRing R] [Algebra ℂ R](𝒜:ℕ→Submodule ℂ R) [GradedRing 𝒜]
    [IsDomain R] [Algebra.FiniteType ℂ R] [Curve 𝒜] {T:Space} [Smooth T.hom] (P:GeometricPeriods.Pair T) (z:Point T)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) z).left],
    (X 𝒜≅pull P.p z) → PureFibers.Conclusion P z

theorem verified : Claims where
  projection 𝒜 _ _ _ _:=by
    obtain ⟨n,q,i,j,a,b,h⟩:=system 𝒜
    exact ⟨proper 𝒜,n,q,i,j,a,b,h,⟨atlas 𝒜 a b h⟩⟩
  scheme:=@curve
  transfer:=@transfer
  fiber:=@fiber

end SharpPeriods.PureProjection
