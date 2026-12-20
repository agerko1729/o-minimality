module

public import PeriodWeylLocalization.Polynomial

@[expose] public section

/-!
# The graph of a function with Weyl module coefficients
-/

noncomputable section

open Set Filter Function
open scoped Classical

namespace SharpPeriods.WeylLocalization

open SpecializationCenter AlgebraicBundleGrowth AlgebraicBundleShear WeylExtension

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
variable (P : Weyl K n M)

open Finsupp (single)
open Tower (bracket)
open MvPolynomial
variable (g : Poly K n)

def label : Unit ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) Sum.inr
  left_inv a := by rcases a with ⟨⟩ | i <;> rfl
  right_inv i := Fin.cases rfl (fun _ => rfl) i

def graph : Graph K (n+1) Unit (Fin n) := ⟨label,fun _ => g⟩

def sheared : Weyl K (n+1) (Coeff M) := ((graph g).change (extend P true)).weyl

theorem sheared_criterion (h : Criterion P) : Criterion (sheared P g) :=
  ((graph g).change _).criterion (WeylExtension.criterion P true h)

theorem action (i : Symbol (n+1)) :
    (sheared P g).action i = (extend P true).action i +
      evaluate ((graph g).pattern.comm (extend P true)) ((graph g).pattern.correction (graph g).potential i) := by
  rw [sheared,Shear.action]
  rfl

theorem evaluate_lift (f : Poly K n) :
    evaluate ((graph g).pattern.comm (extend P true)) ((graph g).lift f) = lift (pos P f) := by
  have he : (evaluate ((graph g).pattern.comm (extend P true))).comp (graph g).lift = lift.comp (pos P) := by
    apply unique
    intro i
    simp only [AlgHom.comp_apply,Graph.lift,rename_X,evaluate_X,pos_X,Pattern.chosen,Graph.right]
    rfl
  exact DFunLike.congr_fun he f

theorem normal_x : (sheared P g).x 0 = -down K M + lift (pos P g) := by
  change (sheared P g).action (.inl ((graph g).normal ())) = _
  rw [action]
  simp only [Pattern.correction,Sum.elim_inl,Graph.left,ite_true,Graph.normal_deriv,neg_neg,evaluate_lift]
  rfl

theorem tangent_x (i : Fin n) : (sheared P g).x i.succ = lift (P.x i) := by
  change (sheared P g).action (.inl ((graph g).tangent i)) = _
  rw [action]
  simp only [Pattern.correction,Sum.elim_inl,Graph.right,Bool.false_eq_true,ite_false,map_zero,add_zero]
  rfl

theorem tangent_d (i : Fin n) :
    (sheared P g).d i.succ = lift (P.d i) - up K M * lift (pos P (pderiv i g)) := by
  change (sheared P g).action (.inr ((graph g).tangent i)) = _
  rw [action]
  simp only [Pattern.correction,Sum.elim_inr,Graph.right,Bool.false_eq_true,ite_false,Graph.tangent_deriv,
    Fintype.sum_unique,map_neg,map_mul,evaluate_X,Pattern.chosen,Graph.left,ite_true,evaluate_lift,sub_eq_add_neg]
  rfl

end SharpPeriods.WeylLocalization
