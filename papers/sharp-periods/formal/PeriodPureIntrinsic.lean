module

public import PeriodPureIntrinsic.Projective

@[expose] public section

/-! # The integral Hodge structure and cup polarization of every smooth integral projective curve -/

noncomputable section
open Set Function CategoryTheory AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureIntrinsic
open Schemes PureEmbedded
attribute [local instance] MvPolynomial.gradedAlgebra PureAtlas.smooth PureFibers.smooth PureFibers.compact PureFibers.joint_smooth
variable {X Y U T:Space} {m n:ℕ} (f:X⟶PureProjective.scheme m) [IsClosedImmersion f.left]

variable (X) [Projective X] [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]

variable (p:U⟶affine ℂ) (l:Y⟶U) [IsClosedImmersion l.left] [Smooth p.left] [Smooth (l ≫ p).left]
    [IsSeparated p.left] [CompactSpace U.left] [IsEmpty Y.left]

theorem transfer (e:X≅U) :
    ∃n,PurePolar.Realized p (DeligneCech.empty l) ∧ PureHyperHodge.Curve p l n:=by
  obtain ⟨m,f,u⟩:=Projective.presentation (X:=X)
  obtain ⟨i,d,t,h,⟨v⟩⟩:=model f
  exact PureProjection.transfer (G f i) p l (v.trans e)

attribute [local instance] proper compact regular

def Conclusion:=∃n,PurePolar.Realized (map X) (DeligneCech.empty (mark X)) ∧ PureHyperHodge.Curve (map X) (mark X) n

theorem curve : Conclusion X:=transfer X _ _ (Iso.refl _)

variable [Smooth T.hom] (P:GeometricPeriods.Pair T) (z:Point T)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) z).left]

theorem fiber (e:X≅pull P.p z) : PureFibers.Conclusion P z:=by
  obtain ⟨_,_,c⟩:=transfer X (pr₂ P.p z) (pullMap P.p z P.i) e
  exact PureTransfer.pure P z c.strict (c.purity _).1

structure Claims : Prop where
  rank : ∀{A:Type} [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A],
    Algebra.trdeg ℂ A=Module.rank A (Ω A)
  projective : ∀ (X:Space) [Projective X] [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom],
    IsProper X.hom ∧ CompactSpace (Point X) ∧ Conclusion X
  transfer : ∀ {U Y:Space} (X:Space) [Projective X] [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    (p:U⟶affine ℂ) (l:Y⟶U) [IsClosedImmersion l.left] [Smooth p.left] [Smooth (l ≫ p).left]
    [IsSeparated p.left] [CompactSpace U.left] [IsEmpty Y.left],(X≅U) →
    ∃n,PurePolar.Realized p (DeligneCech.empty l) ∧ PureHyperHodge.Curve p l n
  fiber : ∀ {T:Space} (X:Space) [Projective X] [AlgebraicGeometry.IsIntegral X.left] [SmoothOfRelativeDimension 1 X.hom]
    [Smooth T.hom] (P:GeometricPeriods.Pair T) (z:Point T)
    [Smooth P.p.left] [Smooth (P.i ≫ P.p).left] [IsSeparated P.p.left] [IsEmpty (pull (P.i ≫ P.p) z).left],
    (X≅pull P.p z) → PureFibers.Conclusion P z

theorem verified : Claims where
  rank:=@degree
  projective X _ _ _:=⟨proper X,points X,curve X⟩
  transfer X _ _ _ p l _ _ _ _ _ _ e:=transfer X p l e
  fiber X _ _ _ _ P z _ _ _ _ e:=fiber X P z e

end SharpPeriods.PureIntrinsic
