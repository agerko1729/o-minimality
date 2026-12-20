module

public import PeriodPureFermat.Regular

@[expose] public section

/-! # The genus and polarized integral cohomology of the Fermat curves -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PureFermat
open PurePlane
open PureCurve (P)
open MvPolynomial
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {n:ℕ}
variable (m:ℕ)
open AlgebraicGeometry
attribute [local instance] PureAtlas.smooth
instance smooth : Smooth (equation m).morphism.left:=by
  let D:=equation m
  have h:(H m).Regular:=⟨by rw [west];exact regular m,by rw [east];exact regular m⟩
  let a:=atlas D.grading D.normal D.presents (coefficient m) D.degree
  have:SmoothOfRelativeDimension 1 D.scheme.hom:=(H m).smooth a h
  exact SmoothOfRelativeDimension.smooth 1 D.scheme.hom

structure Claims:Prop where
  equations : ∀m, (equation m).F=X 0^(m+1)+X 1^(m+1)+X 2^(m+1)
  projective : ∀m, IsProper (equation m).morphism.left ∧ Smooth (equation m).morphism.left
  cohomology : ∀m,PurePolar.Realized (equation m).morphism (DeligneCech.empty (equation m).mark) ∧
    PureHyperHodge.Curve (equation m).morphism (equation m).mark (genus m)
  genera : ∀m,2*genus m=m*(m-1)

theorem verified:Claims where
  equations _:=rfl
  projective m:=⟨(equation m).proper,smooth m⟩
  cohomology m:=curve (equation m)
  genera:=formula

end SharpPeriods.PureFermat
