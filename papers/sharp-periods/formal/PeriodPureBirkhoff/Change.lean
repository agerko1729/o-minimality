module

public import PeriodPureBirkhoff.Column

@[expose] public section

/-! # Compatible elementary operations on the two polynomial bases -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureBirkhoff
open Matrix PureCurve LaurentPolynomial
variable {r:Type} [Fintype r] [DecidableEq r]

namespace Stage
variable {A:M r L} (V:Stage A)

namespace Pivot
variable {V} (p:V.Pivot)

def coeff (i:r):P:= Polynomial.C (p.c i)*Polynomial.X^(V.d i-V.d p.j).toNat

theorem value (i:r):T (V.d i)*PureCurve.reverse (p.coeff i)=incl (Polynomial.C (p.c i))*T (V.d p.j):=by
  by_cases a:p.c i=0
  · rw [coeff,a,map_zero,zero_mul,map_zero,mul_zero,map_zero,zero_mul]
  have v:=p.min i a
  rw [coeff,map_mul,map_pow,reverse_X,←Polynomial.algebraMap_eq,AlgHom.commutes,AlgHom.commutes,T_pow,
    mul_left_comm,←T_add,show V.d i+↑(V.d i-V.d p.j).toNat*(-1)=V.d p.j by omega]

def east := V.E.updateCol p.j (V.E *ᵥ p.coeff)

theorem right : IsUnit p.east:=by
  rw [isUnit_iff_isUnit_det,east,show V.E *ᵥ p.coeff=(fun k=>∑i,p.coeff i • V.E k i) by
    funext k;exact Finset.sum_congr rfl fun _ _=>mul_comm _ _,det_updateCol_sum,smul_eq_mul]
  apply IsUnit.mul _ ((isUnit_iff_isUnit_det _).mp V.right)
  rw [coeff,sub_self,Int.toNat_zero,pow_zero,mul_one]
  exact (isUnit_iff_ne_zero.mpr p.nonzero).map Polynomial.C

theorem image : e p.east=(e V.E).updateCol p.j (e V.E *ᵥ (PureCurve.reverse ∘ p.coeff)):=by
  ext i j:1
  change PureCurve.reverse (p.east i j)=_
  by_cases a:j=p.j
  · rw [a,east,updateCol_self,updateCol_self]
    unfold mulVec dotProduct;rw [map_sum]
    exact Finset.sum_congr rfl fun _ _=>map_mul _ _ _
  rw [east,updateCol_ne a,updateCol_ne a];rfl

theorem combination (i): ((w V.W *D V.d) *ᵥ (PureCurve.reverse ∘ p.coeff)) i=
    incl (p.column i)*T (V.d p.j+1):=by
  have a:incl (p.column i)*T (V.d p.j+1)=incl (Polynomial.X*p.column i)*T (V.d p.j):=by
    rw [map_mul,incl_X,T_add];ring
  rw [a,p.cancel,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _=>?_
  change (w V.W*D V.d) i k * PureCurve.reverse (p.coeff k)=_
  rw [mul_diagonal,mul_assoc,p.value,map_mul]
  change incl (V.W i k)*(_ * _)=_
  ring

def stage : Stage A where
  E:=p.east
  W:=p.next
  d:=Function.update V.d p.j (V.d p.j+1)
  right:=p.right
  eq:=by
    rw [p.image,mul_updateCol,mulVec_mulVec,V.eq]
    ext i j:1
    rw [mul_diagonal]
    change _=incl (p.next i j)*T _
    by_cases a:j=p.j
    · rw [a,updateCol_self,next,updateCol_self,Function.update_self,p.combination]
    rw [updateCol_ne a,next,updateCol_ne a,Function.update_of_ne a,mul_diagonal];rfl

end Pivot
end Stage
end SharpPeriods.PureBirkhoff
