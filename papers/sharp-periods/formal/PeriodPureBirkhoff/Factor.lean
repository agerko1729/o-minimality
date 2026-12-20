module

public import PeriodPurePlane

@[expose] public section

/-! # Initial polynomial factorization of a Laurent matrix -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureBirkhoff
open Matrix PureCurve LaurentPolynomial
variable {r:Type} [Fintype r] [DecidableEq r]

abbrev M (r A:Type):=Matrix r r A
abbrev w:M r P→ₐ[ℂ]M r L:=incl.mapMatrix
abbrev e:M r P→ₐ[ℂ]M r L:=PureCurve.reverse.mapMatrix
abbrev D (d:r→ℤ):M r L:=diagonal fun i=>T (d i)

theorem unit (p:P) (h:IsUnit (incl p)) (z:Polynomial.eval 0 p≠0):IsUnit p:=by
  rw [Polynomial.isUnit_iff_degree_eq_zero]
  by_contra! n
  obtain ⟨x,hx⟩:=IsAlgClosed.exists_root p n
  have y:x≠0:=by intro a;rw [a] at hx;exact z hx
  let g:L→ₐ[ℂ]ℂ:=PurePlane.laurent (Units.mk0 x y)
  have v:g.comp incl=Polynomial.aeval x:=by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,incl_X,Polynomial.aeval_X,PurePlane.laurent_one];rfl
  have c:g (incl p)=Polynomial.eval x p:=DFunLike.congr_fun v p
  exact (h.map g).ne_zero (c.trans hx)

theorem west (f:P):incl f=Polynomial.toLaurent f:=by
  have v:incl.toRingHom=Polynomial.toLaurent:=by
    apply Polynomial.ringHom_ext
    · intro a
      change incl (Polynomial.C a)=_
      rw [Polynomial.toLaurent_C,←Polynomial.algebraMap_eq,AlgHom.commutes,C_eq_algebraMap]
    exact incl_X.trans Polynomial.toLaurent_X.symm
  exact DFunLike.congr_fun v f

theorem enough (x:L):∃k:ℕ,∀n:ℕ,k≤n → ∃p:P,x*T n=incl p:=by
  obtain ⟨k,f,h⟩:=x.exists_T_pow
  refine ⟨k,fun n a=>⟨f*Polynomial.X^(n-k),?_⟩⟩
  rw [←west] at h
  rw [map_mul,map_pow,incl_X,T_pow,mul_one,h,mul_assoc,←T_add]
  congr 2;omega

variable (A:M r L)

structure Stage where
  W : M r P
  E : M r P
  d : r→ℤ
  right : IsUnit E
  eq : A*e E=w W*D d

theorem start : Nonempty (Stage A):=by
  choose k g using fun i j=>enough (A i j)
  let K:=Finset.univ.sup fun i=>Finset.univ.sup (k i)
  have v (i j):k i j≤K:=(Finset.le_sup (f:=k i) (Finset.mem_univ j)).trans
    (Finset.le_sup (f:=fun i=>Finset.univ.sup (k i)) (Finset.mem_univ i))
  choose f h using fun i j=>g i j K (v i j)
  refine ⟨f,1,fun _=> -(K:ℤ),isUnit_one,?_⟩
  rw [map_one,mul_one]
  ext i j:1
  rw [mul_diagonal]
  change A i j=incl (f i j)*T (-(K:ℤ))
  rw [←h,mul_assoc,←T_add,add_neg_cancel,T_zero,mul_one]

namespace Stage
variable {A} (V:Stage A)
theorem det (h:IsUnit A):IsUnit (incl V.W.det):=by
  have t: IsUnit (A*e V.E).det:=(Matrix.isUnit_iff_isUnit_det _).mp (h.mul (V.right.map e))
  rw [V.eq,det_mul,←incl.map_det] at t
  exact (IsUnit.mul_iff.mp t).1
end Stage

end SharpPeriods.PureBirkhoff
