module

public import PeriodPathCocycles.Contract

@[expose] public section

/-!
# Subdivision, reversal, and concatenation of path periods
-/

noncomputable section

namespace SharpPeriods.PathCocycles

open Set Function Convexity unitInterval Cycles.Chains
set_option autoImplicit false

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]


def first : Arc I where
  toFun t := ⟨t.val/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  continuous_toFun := by fun_prop

def last : Arc I where
  toFun t := ⟨(1+t.val)/2,by constructor <;> linarith [t.property.1,t.property.2]⟩
  continuous_toFun := by fun_prop

@[simp] theorem first_zero : first 0=0 := Subtype.ext (zero_div _)
@[simp] theorem last_one : last 1=1 := Subtype.ext (by change (1+1)/2=(1:ℝ);norm_num)
theorem midpoint : first 1=last 0 := Subtype.ext (by change 1/2=(1+0)/(2:ℝ);rw [add_zero])

theorem Closed.halves {u : Arc X → G} (h : Closed u) (a : Arc X) :
    u (a.comp first)+u (a.comp last)=u a := by
  obtain ⟨v,hv⟩ := h.interval a
  rw [hv,hv,first_zero,last_one,midpoint,show u a=v 1-v 0 from hv (.id I)]
  abel

theorem Closed.reverse {u : Arc X → G} (h : Closed u) {x y : X} (p : Path x y) :
    u p.symm.toContinuousMap= -u p.toContinuousMap := by
  obtain ⟨v,hv⟩ := h.interval p.toContinuousMap
  rw [show u p.symm.toContinuousMap=v (symm 1)-v (symm 0) from hv ⟨symm,continuous_symm⟩,
    show u p.toContinuousMap=v 1-v 0 from hv (.id I),symm_one,symm_zero,neg_sub]

theorem Closed.trans {u : Arc X → G} (h : Closed u) {x y z : X} (a : Path x y) (b : Path y z) :
    u (a.trans b).toContinuousMap=u a.toContinuousMap+u b.toContinuousMap := by
  have p : (a.trans b).toContinuousMap.comp first=a.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    change (a.trans b) (first t)=a t
    rw [Path.trans_apply,dite_eq_left (show (first t).val≤1/2 by change t.val/2≤_;linarith [t.2.2])]
    exact congrArg a (Subtype.ext (by change 2*(t.val/2)=t.val;ring))
  have q : (a.trans b).toContinuousMap.comp last=b.toContinuousMap := by
    apply ContinuousMap.ext
    intro t
    change (a.trans b) (last t)=b t
    by_cases e : t=0
    · rw [e,← midpoint,show (a.trans b) (first 1)=a 1 from DFunLike.congr_fun p 1,a.target,b.source]
    have : 0<t.val := lt_of_le_of_ne t.2.1 (fun r => e (Subtype.ext r.symm))
    rw [Path.trans_apply,dite_eq_right (show ¬ (last t).val≤1/2 by change ¬ (1+t.val)/2≤_;linarith)]
    exact congrArg b (Subtype.ext (by change 2*((1+t.val)/2)-1=t.val;ring))
  rw [← h.halves (a.trans b).toContinuousMap,p,q]


end SharpPeriods.PathCocycles
