module

public import PeriodPathCocycles.Transfer
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

/-!
# Periods of a logarithmic differential by continuous lifting
-/

noncomputable section

namespace SharpPeriods.PathCocycles

open Set Function Convexity unitInterval Cycles.Chains
set_option autoImplicit false

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]


def Logs (f v : C(X,ℂ)) := ∀ x,Complex.exp (v x)=f x

theorem Logs.pull {f v : C(X,ℂ)} (h : Logs f v) (a : C(Y,X)) :
    Logs (f.comp a) (v.comp a) := fun x => h (a x)

theorem logs [ContractibleSpace X] (f : C(X,ℂ)) (h : ∀ x,f x≠0) : ∃ v,Logs f v := by
  obtain ⟨x,⟨a⟩⟩ := id_nullhomotopic X
  let g : C(X,{z : ℂ // z≠0}) := ⟨fun t => ⟨f t,h t⟩,f.continuous.subtype_mk _⟩
  let e := Complex.isCoveringMap_exp
  let H := g.comp a.symm.toContinuousMap
  let c := ContinuousMap.const X (Complex.log (f x))
  have q (y : X) : H (0,y) = ⟨Complex.exp (c y),Complex.exp_ne_zero _⟩ := by
    apply Subtype.ext
    change f (a.symm (0,y))=Complex.exp (Complex.log (f x))
    rw [a.symm.apply_zero,Complex.exp_log (h x)]
    rfl
  refine ⟨(e.liftHomotopy H c q).curry 1,fun y => ?_⟩
  have t := congrArg Subtype.val (congrFun (e.liftHomotopy_lifts H c q) (1,y))
  change Complex.exp _ = f (a.symm (1,y)) at t
  rw [a.symm.apply_one] at t
  exact t

theorem Logs.difference [PreconnectedSpace X] {f v w : C(X,ℂ)}
    (h : Logs f v) (g : Logs f w) (x y : X) : v x-v y=w x-w y := by
  have e := Complex.isCoveringMap_exp
  have t : (fun z => v z-v y)=(fun z => w z-w y) := by
    refine e.eq_of_comp_eq (v.continuous.sub continuous_const) (w.continuous.sub continuous_const) ?_ y ?_
    · apply funext
      intro z
      apply Subtype.ext
      change Complex.exp (v z-v y)=Complex.exp (w z-w y)
      rw [Complex.exp_sub,Complex.exp_sub,h,h,g,g]
    exact (sub_self _).trans (sub_self _).symm
  exact congrFun t x

def increment (f : Arc ℂ) : ℂ := by
  classical
  exact if h : ∃ v,Logs f v then h.choose 1-h.choose 0 else 0

theorem Logs.increment_eq {f v : Arc ℂ} (h : Logs f v) : increment f=v 1-v 0 := by
  have e : ∃ v,Logs f v := ⟨v,h⟩
  unfold increment
  rw [dite_eq_left e]
  exact e.choose_spec.difference h 1 0

theorem arc_logs (f : Arc ℂ) (h : ∀ t,f t≠0) : ∃ v,Logs f v := by
  let _ : ContractibleSpace I := (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
  exact logs f h


end SharpPeriods.PathCocycles
