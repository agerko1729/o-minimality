module

public import PeriodRelativeBettiNerve.Nerve
public import PeriodRelativeBettiNerve.Proper

@[expose] public section

/-!
# Proper relations and split Čech fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set CategoryTheory

variable {X Y : TopCat.{0}} (R : Y → X → Prop)

namespace Tuple

variable (a : C(Y,X)) (h : ∀ y, R y (a y))

def cons (n : ℕ) : C(Tuple R n,Tuple R (n+1)) where
  toFun x := ⟨(x.1.1,Fin.cons (a x.1.1) x.1.2),Fin.cases (h _) x.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine continuous_subtype_val.fst.prodMk (continuous_pi ?_)
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact a.continuous.comp continuous_subtype_val.fst
    exact (continuous_apply j).comp continuous_subtype_val.snd

theorem first (n : ℕ) (x : Tuple R n) : act R (0 : Fin (n+1)).succAbove (cons R a h n x) = x := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  change Fin.cons (α := fun _ => X) (a x.1.1) x.1.2 ((0 : Fin (n+1)).succAbove j) = _
  rw [Fin.zero_succAbove,Fin.cons_succ]

theorem later (n : ℕ) (i : Fin (n+1)) (x : Tuple R (n+1)) :
    act R i.succ.succAbove (cons R a h (n+1) x) = cons R a h n (act R i.succAbove x) := by
  refine Subtype.ext (Prod.ext rfl (funext fun j => ?_))
  change Fin.cons (α := fun _ => X) (a _) _ (i.succ.succAbove j) =
    Fin.cons (α := fun _ => X) (a _) (x.1.2 ∘ i.succAbove) j
  refine Fin.cases ?_ (fun k => ?_) j
  · rw [Fin.succ_succAbove_zero,Fin.cons_zero,Fin.cons_zero]
    rfl
  rw [Fin.succ_succAbove_succ,Fin.cons_succ,Fin.cons_succ]
  rfl

theorem closed (n : ℕ) (hc : IsClosed {z : Y × X | R z.1 z.2}) :
    IsClosed {z : Y × (Fin n → X) | ∀ i, R z.1 (z.2 i)} := by
  rw [ofPred_forall]
  exact isClosed_iInter fun i =>
    hc.preimage (show Continuous (fun z : Y × (Fin n → X) => (z.1,z.2 i)) by fun_prop)

end Tuple

theorem splitNerve (a : C(Y,X)) (h : ∀ y, R y (a y)) : (nerve R).Exact :=
  (nerve R).split (Tuple.cons R a h) (Tuple.first R a h) (Tuple.later R a h)

theorem exactFiber (y : Y) (hy : ∃ x, R y x) : ((projection R).res {y}).Exact := by
  obtain ⟨x,hx⟩ := hy
  apply (Object.move (D := nerve (pre R {y})) (regroup R {y}) (fun _ _ _ => rfl)).mp
  apply splitNerve _ (ContinuousMap.const _ x)
  exact fun t => show R t.1 x from (mem_singleton_iff.mp t.2).symm ▸ hx

theorem properNerve [CompactSpace X] (hc : IsClosed {z : Y × X | R z.1 z.2})
    (hs : ∀ y, ∃ x, R y x) (hd : ∀ y n, Deforms (Tuple.base R n ⁻¹' {y})) :
    (nerve R).Exact :=
  (projection R).closed
    (fun i => isClosedMap_fst_of_compactSpace.comp (Tuple.closed R i hc).isClosedMap_subtype_val)
    hd (fun x => exactFiber R x (hs x))

end SharpPeriods.Hyperdescent
