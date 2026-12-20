module

public import PeriodSpecializationGraph.Polynomial

@[expose] public section

/-!
# Identifying all differential operators of the graph direct image
-/

namespace SharpPeriods.SpecializationGraph

open Set Function AlgebraicBundleGrowth AlgebraicBundleShear AlgebraicBundleNode WeylExtension SpecializationCanonical

set_option autoImplicit false

noncomputable section

/-!
## Graph direct image under an arbitrary polynomial
-/

section vGraph

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} (P : Weyl K n M)

def label (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n+1) :=
  (Equiv.sumComm _ _).trans ((Equiv.optionEquivSumPUnit _).symm.trans (finSuccEquiv n).symm)

variable (p : MvPolynomial (Fin n) K)

def datum : Graph K (n+1) Unit (Fin n) := ⟨label n,fun _ => p⟩

theorem normal_label : (datum p).normal () = 0 := rfl
theorem tangent_label (i : Fin n) : (datum p).tangent i = i.succ := rfl

def direct := ((datum p).change (extend P true)).weyl
def position := evaluate (show Commuting P Sum.inl from P.xx)

theorem evaluation (q : MvPolynomial (Fin n) K) :
    evaluate ((datum p).pattern.comm (extend P true)) ((datum p).lift q) =
      lift (position P q) := by
  let G := datum p
  have hh : (evaluate (G.pattern.comm (extend P true))).comp G.lift =
      (WeylExtension.lift (K := K) (M := M)).comp (position P) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,AlgHom.comp_apply,Graph.lift,MvPolynomial.rename_X,evaluate_X,position,evaluate_X]
    simp only [Pattern.chosen,Graph.right,Bool.false_eq_true,↓reduceIte]
    exact action_tail P true (.inl i)
  exact DFunLike.congr_fun hh q

theorem action (i : Symbol (n+1)) : (direct P p).action i = (extend P true).action i +
    evaluate ((datum p).pattern.comm (extend P true)) ((datum p).pattern.correction (datum p).potential i) := by
  rw [direct,Shear.action]
  rfl

theorem regular (h : Regular P) : Regular (direct P p) :=
  let g := extension P true h
  let C := (datum p).change (extend P true)
  ⟨C.criterion g.criterion,C.holonomic g.holonomic⟩

theorem canonical [CharZero K] [IsAlgClosed K] [Uncountable K] (h : Regular P) : Nonempty (KM (direct P p)) :=
  exists_filtration (regular P p h).holonomic (regular P p h).criterion

end vGraph

/-!
## Identifying all differential operators of the graph direct image
-/

section vDirect

variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
variable {n : ℕ} (P : Weyl K n M)

variable (p : MvPolynomial (Fin n) K)
theorem target : (direct P p).x 0 = lift (position P p) - down K M := by
  let G := datum p
  change (direct P p).action (.inl (G.normal ())) = _
  rw [action,Pattern.correction,Sum.elim_inl,Graph.left,ite_eq_left rfl,Graph.normal_deriv,
    neg_neg,evaluation,add_comm,sub_eq_add_neg]
  rfl

theorem normal : (direct P p).d 0 = up K M := by
  let G := datum p
  change (direct P p).action (.inr (G.normal ())) = _
  rw [action,Pattern.correction,Sum.elim_inr,Graph.left,ite_eq_left rfl,map_zero,add_zero]
  rfl

theorem coordinate (i : Fin n) : (direct P p).x i.succ = lift (P.x i) := by
  let G := datum p
  change (direct P p).action (.inl (G.tangent i)) = _
  rw [action,Pattern.correction,Sum.elim_inl,Graph.right,ite_eq_right Bool.false_ne_true,map_zero,add_zero]
  rfl

theorem derivative (i : Fin n) : (direct P p).d i.succ =
    lift (P.d i) - up K M * lift (position P (MvPolynomial.pderiv i p)) := by
  let G := datum p
  change (direct P p).action (.inr (G.tangent i)) = _
  rw [action,Pattern.correction,Sum.elim_inr,Graph.right,ite_eq_right Bool.false_ne_true,Graph.tangent_deriv,
    Fintype.sum_unique,map_neg,map_mul,evaluate_X,Pattern.chosen,Graph.left,ite_eq_left rfl,evaluation,
    sub_eq_add_neg]
  rfl

end vDirect

end
end SharpPeriods.SpecializationGraph
