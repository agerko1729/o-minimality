module

public import PeriodPureDifferent

@[expose] public section

/-! # Matrix changes of basis in a finite free algebra -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureSerre
open PureCurve (P L incl reverse)
open PureBirkhoff (M D w e)
open LaurentPolynomial (T)
variable {J:Type} [Fintype J] [DecidableEq J]

variable {A B R S:Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S] [Algebra R A] [Algebra S B]
    (b:Module.Basis J R A) (c:Module.Basis J S B) (f:R→ₐ[ℂ]S) (g:A→ₐ[ℂ]B)

def change (N:M J R) (h:IsUnit N):Module.Basis J R A :=
  b.map (N.toLinearEquiv b ((Matrix.isUnit_iff_isUnit_det _).mp h))

omit [Algebra ℂ A] [Algebra ℂ R] in
theorem column (N:M J R) (h:IsUnit N) (i:J):change b N h i=∑j,N j i • b j:=by
  rw [change,Module.Basis.map_apply,Matrix.toLinearEquiv_apply,Matrix.toLin_self]

omit [Algebra ℂ A] [Algebra ℂ R] in
theorem coord (N:M J R) (h:IsUnit N) (i j:J):b.equivFun (change b N h j) i=N i j:=by
  rw [column,←Module.Basis.equivFun_symm_apply,LinearEquiv.apply_symm_apply]

theorem transform (l:∀x,g (algebraMap R A x)=algebraMap S B (f x))
    (N:M J R) (h:IsUnit N) (i j:J):
    c.equivFun (g (change b N h j)) i=(PureTrace.transition b c g*f.mapMatrix N) i j:=by
  rw [PureTrace.coordinates b c f g l]
  refine Finset.sum_congr rfl fun k _=>?_
  change _ * f (b.equivFun (change b N h j) k)=_
  rw [coord];rfl

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem transfer (d:Module.Basis J S B) (h:∀i,g (b i)=d i):IsUnit (PureTrace.transition b c g):=by
  have e:PureTrace.transition b c g=c.toMatrix d:=by
    ext i j:1
    change c.equivFun (g (b j)) i=_
    rw [h];rfl
  rw [e]
  exact IsUnit.of_mul_eq_one (d.toMatrix c) (by rw [Module.Basis.toMatrix_mul_toMatrix,Module.Basis.toMatrix_self])

omit [Algebra ℂ R] [Algebra ℂ S] in
theorem diagonal (d:J→S) (h:∀i,g (b i)=d i • c i) : PureTrace.transition b c g=Matrix.diagonal d:=by
  ext i j:1
  change c.equivFun (g (b j)) i=_
  rw [h,map_smul,Pi.smul_apply,smul_eq_mul,Module.Basis.equivFun_self]
  by_cases e:i=j
  · rw [e,ite_eq_left rfl,mul_one,Matrix.diagonal_apply_eq]
  rw [ite_eq_right (Ne.symm e),mul_zero,Matrix.diagonal_apply_ne _ e]

end SharpPeriods.PureSerre
