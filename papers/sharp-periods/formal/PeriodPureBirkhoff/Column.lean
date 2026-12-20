module

public import PeriodPureBirkhoff.Factor

@[expose] public section

/-! # Reducing the determinant degree with a dependent column -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureBirkhoff
open Matrix PureCurve LaurentPolynomial
variable {r:Type} [Fintype r] [DecidableEq r]

namespace Stage
variable {A:M r L} (V:Stage A)

structure Pivot where
  j : r
  c : r→ℂ
  nonzero : c j≠0
  min : ∀i,c i≠0 → V.d j≤V.d i
  column : r→P
  cancel : ∀i,Polynomial.X*column i=∑k,Polynomial.C (c k)*V.W i k

theorem pivot (h:IsUnit A) (hn:¬IsUnit V.W): Nonempty V.Pivot:=by
  let g:P→ₐ[ℂ]ℂ:=Polynomial.aeval 0
  have e:(g.mapMatrix V.W).det=0:=by
    rw [←g.map_det]
    by_contra! n
    exact hn ((Matrix.isUnit_iff_isUnit_det _).mpr (unit _ (V.det h) n))
  obtain ⟨c,hc,v⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr e
  have n:(Finset.univ.filter fun j=>c j≠0).Nonempty:=by
    obtain ⟨j,hj⟩:=Function.ne_iff.mp hc
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  obtain ⟨j,hj,u⟩:=Finset.exists_min_image _ V.d n
  have a(i):Polynomial.X∣∑k,Polynomial.C (c k)*V.W i k:=by
    rw [Polynomial.X_dvd_iff,Polynomial.coeff_zero_eq_eval_zero]
    change g (∑k,Polynomial.C (c k)*V.W i k)=0
    rw [map_sum]
    have t:∑k,g (V.W i k)*c k=0:=congrFun v i
    refine (Finset.sum_congr rfl fun k _=>?_).trans t
    rw [map_mul,show g (Polynomial.C (c k))=c k from Polynomial.eval_C,mul_comm]
  choose b e using a
  exact ⟨j,c,(Finset.mem_filter.mp hj).2,fun i k=>u i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩),b,fun i=>(e i).symm⟩

namespace Pivot
variable {V} (p:V.Pivot)
def next := V.W.updateCol p.j p.column

theorem degree (h:IsUnit A) : p.next.det.natDegree<V.W.det.natDegree:=by
  have a:Polynomial.X*p.next.det=Polynomial.C (p.c p.j)*V.W.det:=by
    rw [next,←Matrix.det_updateCol_smul,show (Polynomial.X:P) • p.column=
      (fun k=>∑ i,Polynomial.C (p.c i) • V.W k i) by funext k;exact p.cancel k,
      Matrix.det_updateCol_sum,smul_eq_mul]
  have z:V.W.det≠0:=fun k=>(V.det h).ne_zero (by rw [k,map_zero])
  have t:p.next.det≠0:=by
    intro k;rw [k,mul_zero] at a
    exact mul_ne_zero (Polynomial.C_ne_zero.mpr p.nonzero) z a.symm
  have k:=congrArg Polynomial.natDegree a
  rw [Polynomial.natDegree_X_mul t,Polynomial.natDegree_C_mul p.nonzero] at k
  omega

end Pivot
end Stage
end SharpPeriods.PureBirkhoff
