module

public import PeriodPureHyperelliptic.Deltas
public import PeriodPureHyperelliptic.Branch
public import PeriodPureTwoRows.Coordinates

@[expose] public section

/-! # The four Hodge numbers in reciprocal quadratic coordinates -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureHyperelliptic
open PureCurve
open PureDouble LaurentPolynomial
open PureTwoRows
namespace Data
variable {g : ℕ} (H : Data g)

abbrev weight (g : ℕ) : ℤ := -((g:ℤ)+1)
abbrev canonical (g : ℕ) : ℤ := (g:ℤ)-1

def coeff₀ := (LinearEquiv.restrictScalars ℂ (functions ℂ H.R)).trans (split H.f)
def coeff₁ := (LinearEquiv.restrictScalars ℂ H.B.coeff).trans (split H.f)

theorem columns (x y : H.R) :
    split _ (H.u x - H.v y) = (delta 0 (x.re,y.re),delta (weight g) (x.im,y.im)) := by
  rw [u_eq,v_eq,delta_eq,delta_eq,T_zero,one_mul];rfl

theorem twisted (x y : H.R) :
    split _ (H.u x - c _ (-T (canonical g)) * H.v y) =
      (delta (canonical g) (x.re,-y.re),delta (-2) (x.im,-y.im)) := by
  rw [u_eq,v_eq,delta_eq,delta_eq,map_neg reverse,map_neg reverse]
  change ((_ : H.A).re,(_ : H.A).im) = _
  simp only [QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    c_im,c_re,zero_mul,mul_zero,add_zero,neg_mul,mul_neg,←mul_assoc,canonical,combine]

def functions : Coordinates H.u H.v 0 (deltas 0 (weight g)) where
  w := (H.coeff₀.prodCongr H.coeff₀).trans transpose
  j := ((LinearEquiv.restrictScalars ℂ (PureCurve.functions ℂ H.A)).trans (LinearEquiv.neg ℂ)).trans (split _)
  eq x y := by
    change split _ (-(PureCurve.functions ℂ H.A (DeRham.pull H.v 0 y - DeRham.pull H.u 0 x))) = _
    rw [map_sub,neg_sub,functor,functor]
    exact H.columns _ _

def forms : Coordinates H.u H.v 1 (deltas (canonical g) (-2)) where
  w := (H.coeff₁.prodCongr (H.coeff₁.trans (LinearEquiv.neg ℂ))).trans transpose
  j := ((LinearEquiv.restrictScalars ℂ H.C.coeff).trans (LinearEquiv.neg ℂ)).trans (split _)
  eq x y := by
    change split _ (-(H.C.coeff (DeRham.pull H.v 1 y - DeRham.pull H.u 1 x))) = _
    rw [map_sub,neg_sub,u_form,v_form]
    exact H.twisted _ _

theorem sizes (g : ℕ) : Dimensions (deltas 0 (weight g)) 1 g ∧ Dimensions (deltas (canonical g) (-2)) g 1 := by
  constructor
  · convert dimensions 0 (weight g) using 1 <;> dsimp only [Length,Width,weight] <;> omega
  convert dimensions (canonical g) (-2) using 1 <;> dsimp only [Length,Width,canonical] <;> omega

theorem table {A : AlgebraicPairs.Covering 2 ℂ} [∀i,Algebra ℂ (A.ring i)] [PureSpan.Compatible A]
    (B : PureSpan.Charts A H.u H.v) : Table (PureSpan.S A) g :=
  compute (B.curve H.curve) (H.functions.model B) (H.forms.model B) (sizes g).1 (sizes g).2

end Data
end SharpPeriods.PureHyperelliptic
