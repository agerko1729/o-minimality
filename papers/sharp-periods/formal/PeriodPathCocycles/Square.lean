module

public import PeriodPathCocycles.Edge

@[expose] public section

/-!
# The period identity on a continuous square
-/

noncomputable section

namespace SharpPeriods.PathCocycles

open Set Function Convexity unitInterval Cycles.Chains
set_option autoImplicit false

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]


def coord (i : Fin 3) : C(Delta 2,I) where
  toFun x := ⟨x.weights i,x.weights_nonneg i,x.weights_apply_le_one i⟩
  continuous_toFun := (continuous_weights i).subtype_mk _

def lower : Simp (I×I) 2 := ⟨fun x => (symm (coord 0 x),coord 2 x),
  (continuous_symm.comp (coord 0).continuous).prodMk (coord 2).continuous⟩

def row (a : C(I×I,X)) (t : I) : Arc X := a.comp ⟨fun x => (x,t),continuous_id.prodMk continuous_const⟩
def col (a : C(I×I,X)) (t : I) : Arc X := a.comp ⟨fun x => (t,x),continuous_const.prodMk continuous_id⟩
def diagonal (a : C(I×I,X)) : Arc X := a.comp ⟨fun x => (x,x),continuous_id.prodMk continuous_id⟩

private theorem other (i : Fin 3) (j : Fin 2) (t : I) :
    coord (i.succAbove j) (front i (param t)) = if j=0 then symm t else t := by
  apply Subtype.ext
  change (front i (param t)).weights (i.succAbove j) = _
  rw [front_other]
  have h : (param t).weights 1=t.val := (StdSimplex.homeomorphI_apply_coe _).symm.trans
    (congrArg Subtype.val (time_param t))
  have k : (param t).weights 0+(param t).weights 1=1 := by
    simp
  fin_cases j
  · change (param t).weights 0=1-t.val
    linarith
  exact h

private theorem self (i : Fin 3) (t : I) : coord i (front i (param t))=0 :=
  Subtype.ext (front_self i _)

theorem lower_edges (a : C(I×I,X)) :
    side (a.comp lower) 2=row a 0 ∧ side (a.comp lower) 0=col a 1 ∧
    side (a.comp lower) 1=diagonal a := by
  have x (i : Fin 3) (t : I) := other i 0 t
  have y (i : Fin 3) (t : I) := other i 1 t
  refine ⟨ContinuousMap.ext fun t => ?_,ContinuousMap.ext fun t => ?_,ContinuousMap.ext fun t => ?_⟩
  · change a (symm (coord 0 _),coord 2 _) = a (t,0)
    rw [show coord 0 (front 2 (param t))=symm t from x 2 t,self,symm_symm]
  · change a (symm (coord 0 _),coord 2 _) = a (1,t)
    rw [self,show coord 2 (front 0 (param t))=t from y 0 t,symm_zero]
  change a (symm (coord 0 _),coord 2 _) = a (t,t)
  rw [show coord 0 (front 1 (param t))=symm t from x 1 t,
    show coord 2 (front 1 (param t))=t from y 1 t,symm_symm]

theorem Closed.triangle {u : Arc X → G} (h : Closed u) (a : C(I×I,X)) :
    u (row a 0)+u (col a 1)=u (diagonal a) := by
  obtain ⟨p,q,r⟩ := lower_edges a
  rw [← p,← q,← r]
  exact h _

theorem Closed.square {u : Arc X → G} (h : Closed u) (a : C(I×I,X)) :
    u (row a 0)+u (col a 1)=u (col a 0)+u (row a 1) :=
  (h.triangle a).trans (h.triangle (a.comp ⟨Prod.swap,continuous_swap⟩)).symm


end SharpPeriods.PathCocycles
