module

public import PeriodPureTwoRows.Dimensions
public import PeriodPureTwoRows.Coordinates

@[expose] public section

/-! # Cohomology of the two charts on a projective line -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureTwoRows
open AlgebraicBundleLine AlgebraicBundleGM AlgebraicBundleDiagram Deligne PureDegeneration
open PureGraded PureSpan AlgebraicPairs DeRham
attribute [local instance] stepsAdd stepsModule AlgebraicBundleRelative.scalar
attribute [local instance] rowGroup rowModule kernelAdd kernelModule
attribute [local instance] overlapAdd overlapModule pairAdd pairModule lowAdd lowModule

open PureCurve LaurentPolynomial

def functionsRow : Coordinates incl reverse 0 (delta 0) where
  w := (LinearEquiv.restrictScalars ℂ (functions ℂ P)).prodCongr
    (LinearEquiv.restrictScalars ℂ (functions ℂ P))
  j := (LinearEquiv.restrictScalars ℂ (functions ℂ L)).trans (LinearEquiv.neg ℂ)
  eq x y := by
    change -(functions ℂ L (pull reverse 0 y - pull incl 0 x)) = delta 0 (functions ℂ P x,functions ℂ P y)
    rw [delta_eq,T_zero,one_mul,map_sub,neg_sub,functor,functor]

def formsRow : Coordinates incl reverse 1 (delta (-2)) where
  w := (LinearEquiv.restrictScalars ℂ affine.coeff).prodCongr
    ((LinearEquiv.restrictScalars ℂ affine.coeff).trans (LinearEquiv.neg ℂ))
  j := (LinearEquiv.restrictScalars ℂ torus.coeff).trans (LinearEquiv.neg ℂ)
  eq x y := by
    change -(torus.coeff (pull reverse 1 y - pull incl 1 x)) = delta (-2) (affine.coeff x,-affine.coeff y)
    rw [delta_eq,map_sub,neg_sub,affine_transition,affine_transition,
      incl_X,reverse_X,dt_T,dt_inv,one_mul,neg_mul,map_neg,mul_neg]

theorem lineTable {A : Covering 2 ℂ} [∀i,Algebra ℂ (A.ring i)] [PureSpan.Compatible A]
    (B : PureSpan.Line A) : Table (S A) 0 :=
  compute (B.curve PureCurve.verified.line.2.2)
    (functionsRow.model B) (formsRow.model B) (twist 0) (twist (-2))

theorem lineCounts {A : Covering 2 ℂ} [∀i,Algebra ℂ (A.ring i)] [PureSpan.Compatible A]
    (B : PureSpan.Line A) : Counts (S A) 0 :=
  (lineTable B).counts (PureSpan.line A B).strict

end SharpPeriods.PureTwoRows
