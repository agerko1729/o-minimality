module

public import PeriodPurePlane.Homogeneous

@[expose] public section

/-! # The leading coefficient as evaluation at the axis -/

noncomputable section
open Set Function
open scoped Classical
namespace SharpPeriods.PurePlane
open MvPolynomial
variable {A B:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    {n:ℕ}

variable {F:Poly} (h:F.IsHomogeneous n)
include h

theorem top (a b:A) : (cut a b F).coeff n=algebraMap ℂ A (aeval axis F) := by
  rw [cut_sum,Polynomial.finsetSum_coeff,evaluate,map_sum]
  refine Finset.sum_congr rfl fun j hj=>?_
  rw [Polynomial.coeff_monomial]
  have t:=total h hj
  change _=algebraMap ℂ A (F.coeff j*(0^j 0*0^j 1*1^j 2))
  by_cases e:j 0=0
  · by_cases g:j 1=0
    · rw [e,g,show j 2=n by omega];simp
    rw [zero_pow g,ite_eq_right (by omega)];simp
  rw [zero_pow e,ite_eq_right (by omega)];simp

theorem degree [Nontrivial A] (a b:A) (unit:aeval axis F=1) : PureMonic.Degree n (cut a b F):=by
  have k:(cut a b F).natDegree≤n:=by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [cut_sum,Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi=>?_
    have t:=total h hi
    rw [Polynomial.coeff_monomial,ite_eq_right (by omega)]
  have e:(cut a b F).coeff n=1:=by rw [top h,unit,map_one]
  have d:=(Polynomial.natDegree_eq_of_le_of_coeff_ne_zero k (by rw [e];exact one_ne_zero))
  exact ⟨by change (cut a b F).coeff _=1;rw [d,e],d⟩

end SharpPeriods.PurePlane
