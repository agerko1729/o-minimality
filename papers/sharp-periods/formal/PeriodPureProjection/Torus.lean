module

public import PeriodPureProjection.Finite

@[expose] public section

/-! # Compatibility with the Laurent coordinate and clearing denominators -/

noncomputable section
open Set
open Function (Injective Surjective)
open scoped Classical
namespace SharpPeriods.PureProjection
open PureNormalization (Poly eval System)
open PureCurve (P L)
variable {I R:Type} [CommRing R] [Algebra ℂ R] (p:I→R) (i j:I)

open PureProj (patch join left right)
open SmoothProj (basic prod_basic)
open Koszul (Face prodAt)
variable [LinearOrder I]

abbrev t:O p i j:=Proj.frac ℂ p _ j i (left i j (mem i))
abbrev v:O p i j:=Proj.frac ℂ p _ i j (right i j (mem j))
theorem cancel : t p i j*v p i j=1:=(Proj.frac_mul ..).trans (Proj.frac_self ..)
def u:(O p i j)ˣ:=Units.mkOfMulEqOne _ _ (cancel p i j)

abbrev c:L→ₐ[ℂ]O p i j:=PurePlane.laurent (u p i j)
abbrev laur:Algebra L (O p i j):=(c p i j).toRingHom.toAlgebra

theorem pos : c p i j (LaurentPolynomial.T 1)=t p i j:=PurePlane.laurent_one _
theorem neg : c p i j (LaurentPolynomial.T (-1))=v p i j:=by
  apply (u p i j).isUnit.mul_left_cancel
  change t p i j * _ =t p i j * _
  rw [cancel,←pos,←map_mul,←LaurentPolynomial.T_add,add_neg_cancel,LaurentPolynomial.T_zero,map_one]

theorem squareW : (f p i j).comp (a p i j)=(c p i j).comp PureCurve.incl:=by
  apply Polynomial.algHom_ext
  rw [AlgHom.comp_apply,AlgHom.comp_apply,a,Polynomial.aeval_X,PureCurve.incl_X,pos]
  exact Proj.res_frac ..

theorem squareE : (g p i j).comp (a p j i)=(c p i j).comp PureCurve.reverse:=by
  apply Polynomial.algHom_ext
  rw [AlgHom.comp_apply,AlgHom.comp_apply,a,Polynomial.aeval_X,PureCurve.reverse_X,neg]
  exact Proj.res_frac ..

theorem clear {S:Face I} (d:basic i≤S) (w:∀a∈S.val,a=i ∨ a=j) (y:patch p S):
    Proj.Cleared (Proj.res ℂ p d) (x p i j) y:=by
  refine Proj.clear_ring _ _ (fun a b k=>?_) y
  rcases w b k with rfl | rfl
  · exact ⟨0,x p _ a,by rw [pow_zero,one_mul];exact Proj.res_frac ..⟩
  refine ⟨1,x p i a,?_⟩
  rw [pow_one,x,x,Proj.res_frac,Proj.res_frac,mul_comm,Proj.frac_mul]

theorem cases (a:I) (h:a∈(join i j).val):a=i ∨ a=j:=by
  rcases Finset.mem_union.mp h with x|x
  · exact Or.inl (Finset.mem_singleton.mp x)
  exact Or.inr (Finset.mem_singleton.mp x)

end SharpPeriods.PureProjection
