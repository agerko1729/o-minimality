module

public import PeriodPureMonic.Charts

@[expose] public section

/-! # Dimensions of the two coherent rows from the powers of a monic generator -/

noncomputable section

open Function Set
open scoped Classical
namespace SharpPeriods.PureMonic
open Polynomial PureCurve PureAdjunction
open LaurentPolynomial
attribute [local instance] AlgebraicBundleRelative.scalar
variable {m d:ℕ}

namespace Data
open PureLaurent
variable (H:Data m d)

theorem termsW (x) (i:Fin (m+1)) : H.middle.terms (H.u x) i=incl (H.fw.terms x i):=by
  rw [Degree.transport H.fw,one_pow,one_mul]

theorem termsE (x) (i:Fin (m+1)) :
    H.middle.terms (H.v x) i=T (weights m d i)*PureCurve.reverse (H.eg.terms x i):=by
  rw [Degree.transport H.eg,T_pow,weights,neg_mul,mul_neg]

def functions : Split (weights m d) H.u H.v 0 where
  w:=((PureCurve.functions ℂ H.W).restrictScalars ℂ).trans H.fw.terms
  e:=((PureCurve.functions ℂ H.E).restrictScalars ℂ).trans H.eg.terms
  o:=((PureCurve.functions ℂ H.O).restrictScalars ℂ).trans H.middle.terms
  west x i:=by
    change H.middle.terms (PureCurve.functions ℂ H.O (DeRham.pull H.u 0 x)) i=_
    rw [functor,termsW]
    rfl
  east x i:=by
    change H.middle.terms (PureCurve.functions ℂ H.O (DeRham.pull H.v 0 x)) i=_
    rw [functor,termsE]
    rfl

variable (h:H.Regular)

def forms : Split (dual (weights m d) Fin.revPerm) H.u H.v 1 where
  w:=((H.B h).coeff.restrictScalars ℂ).trans H.fw.terms
  e:=(((H.C h).coeff.restrictScalars ℂ).trans H.eg.terms).trans (LinearEquiv.neg ℂ)
  o:=((H.J h).coeff.restrictScalars ℂ).trans H.middle.terms
  west x i:=by
    change H.middle.terms ((H.J h).coeff (DeRham.pull H.u 1 x)) i=_
    rw [formsW,termsW]
    rfl
  east x i:=by
    change H.middle.terms ((H.J h).coeff (DeRham.pull H.v 1 x)) i=
      T (dual (weights m d) Fin.revPerm i) * PureCurve.reverse (-(H.eg.terms ((H.C h).coeff x) i))
    rw [formsE,Degree.scale,termsE,reversed,T_add,map_neg]
    ring

include h in
theorem table : PureDuo.Data H.u H.v (genus m d):=
  PureLaurent.table (fun _ t=>⟨(H.B h).vanishes t,(H.C h).vanishes t,(H.J h).vanishes t⟩)
    H.functions (H.forms h) (PureLaurent.functions m d H.positive)

end Data
end SharpPeriods.PureMonic
