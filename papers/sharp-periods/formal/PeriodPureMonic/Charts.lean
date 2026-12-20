module

public import PeriodPureMonic.Basis

@[expose] public section

/-! # Reciprocal monic equations and the transformation of the canonical differential -/

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureMonic
open Polynomial PureCurve PureAdjunction
open LaurentPolynomial
attribute [local instance] AlgebraicBundleRelative.scalar
variable {m d:ℕ}

structure Data (m d:ℕ) where
  f : Polynomial P
  g : Polynomial P
  fw : Degree (m+1) f
  eg : Degree (m+1) g
  positive : 0 < d
  seam : Change g (mapAlgHom incl f) PureCurve.reverse (T (-(d:ℤ))) (T (-((m:ℤ)+1)*d))

namespace Data
variable (H:Data m d)

abbrev W:=A H.f
abbrev E:=A H.g
abbrev t:=mapAlgHom incl H.f
abbrev O:=A H.t
theorem middle : Degree (m+1) H.t:=H.fw.pushed incl
theorem west : Change H.f H.t incl 1 1:=by unfold Change;rw [sub_one,map_one,one_mul]
abbrev u:=H.west.map
abbrev v:=H.seam.map

structure Regular : Prop where
  w : PureAdjunction.Regular PureCurve.affine H.f
  e : PureAdjunction.Regular PureCurve.affine H.g

theorem chain (z:P) : torus.D (incl z)=1*incl (PureCurve.affine.D z):=by
  rw [one_mul];exact PureHyperelliptic.chainL z

variable (h:H.Regular)

include h in
theorem overlap : PureAdjunction.Regular torus H.t :=
  Change.regular PureCurve.affine H.west torus 1 chain isUnit_one isUnit_one h.w

def B:=gen PureCurve.affine H.f h.w
def C:=gen PureCurve.affine H.g h.e
def J:=gen torus H.t (H.overlap h)

theorem formsW (x): (H.J h).coeff (DeRham.pull H.u 1 x)=H.u ((H.B h).coeff x):=by
  have r:=Change.forms PureCurve.affine H.west torus 1 chain 1 rfl isUnit_one h.w (H.overlap h) x
  rw [map_one,one_mul] at r
  exact r

theorem formsE (x): (H.J h).coeff (DeRham.pull H.v 1 x)=
    c H.t (-T ((m:ℤ)*d-2))*H.v ((H.C h).coeff x):=by
  have r : (-T ((m:ℤ)*d-2):L)*T (-((m:ℤ)+1)*d)=T (-(d:ℤ))*(-T (-2)):=by
    rw [neg_mul,mul_neg,←T_add,←T_add]
    congr 2;ring
  exact Change.forms PureCurve.affine H.seam torus _ PureHyperelliptic.chainR _ r (isUnit_T _) h.e (H.overlap h) x

end Data
end SharpPeriods.PureMonic
