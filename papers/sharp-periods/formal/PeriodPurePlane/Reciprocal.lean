module

public import PeriodPurePlane.Leading

@[expose] public section

/-! # Reciprocal equations on two charts of a plane curve -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PurePlane
open MvPolynomial
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {n:ℕ}

open PureCurve (P L incl reverse incl_X reverse_X)
open PureAdjunction (sub sub_C sub_X sub_one)
open LaurentPolynomial (T T_pow T_zero T_add)
variable (a b c:A)

theorem compose (p:A→ₐ[ℂ]B) (F:Poly) : p (aeval ![a,b,c] F)=aeval ![p a,p b,p c] F:=by
  rw [post,show (fun j=>p (![a,b,c] j))= ![p a,p b,p c] by funext j;fin_cases j <;> rfl]

theorem scaled (r:A) {F:Poly} (h:F.IsHomogeneous n) :
    aeval ![r*a,r*b,r*c] F=r^n*aeval ![a,b,c] F:=by
  rw [←scaling h, show (fun j=>r*(![a,b,c] j))= ![r*a,r*b,r*c] by funext j;fin_cases j <;> rfl]

theorem change (p:A→ₐ[ℂ]B) (w:B) (F:Poly) :
    sub p w (cut a b F)=aeval ![Polynomial.C (p a),Polynomial.C (p b),Polynomial.C w*Polynomial.X] F:=by
  rw [cut,compose,sub_C,sub_C,sub_X]

theorem pushed (p:A→ₐ[ℂ]B) (F:Poly) :
    Polynomial.mapAlgHom p (cut a b F)=cut (p a) (p b) F:=by
  rw [←sub_one,change,map_one,one_mul];rfl

variable {m:ℕ} {F:Poly} (h:F.IsHomogeneous (m+1)) (pivot:aeval axis F=1)

def reciprocal : PureMonic.Data m 1 where
  f:=cut 1 (Polynomial.X:P) F
  g:=cut (Polynomial.X:P) 1 F
  fw:=degree h _ _ pivot
  eg:=degree h _ _ pivot
  positive:=one_pos
  seam:=by
    unfold PureAdjunction.Change
    rw [pushed,change,reverse_X,incl_X,map_one,map_one,cut]
    have e:=scaled (1:Polynomial L) (Polynomial.C (T 1)) Polynomial.X (Polynomial.C (T (-1))) h
    rw [mul_one,←map_mul,←T_add,neg_add_cancel,T_zero,map_one,←map_pow,T_pow] at e
    simpa only [Nat.cast_one,Nat.cast_add,mul_one,mul_neg,map_one] using e

end SharpPeriods.PurePlane
