module

public import PeriodPathCocycles.Period
public import PeriodPathCocycles.Half

@[expose] public section

/-!
# The logarithmic cocycle and local primitives of path periods
-/

noncomputable section

namespace SharpPeriods.PathCocycles

open Set Function Convexity unitInterval Cycles.Chains
set_option autoImplicit false

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]


structure Claims : Prop where
  contractible : ∀ (X G : Type) [TopologicalSpace X] [ContractibleSpace X] [AddCommGroup G]
    (u : Arc X → G),Closed u → ∃ v,Primitive u v
  glue : ∀ (X G : Type) [TopologicalSpace X] [AddCommGroup G] {u : Arc X → G}
    {s t : Set X} {v w : X → G},Closed u → IsOpen s → IsOpen t → On s u v → On t u w →
    (∀ x∈s∩t,∀ y∈s∩t,v x-w x=v y-w y) → Exact (s∪t) u
  paths : ∀ (X G : Type) [TopologicalSpace X] [AddCommGroup G] {u : Arc X → G},
    Closed u → ∀ {x y z : X} (a : Path x y) (b : Path y z),
      u (a.trans b).toContinuousMap=u a.toContinuousMap+u b.toContinuousMap ∧
        u a.symm.toContinuousMap= -u a.toContinuousMap
  logarithm : ∀ (X : Type) [TopologicalSpace X] (f : C(X,ℂ)),(∀ x,f x≠0) → Closed (dlog f)
  period : ∀ f : Arc ℂ,(∀ t,f t≠0) → (∃ v,Logs f v) ∧
    (∀ v,Logs f v → increment f=v 1-v 0) ∧ Complex.exp (increment f)=f 1/f 0 ∧
    (f 1=f 0 → ∃ n : ℤ,increment f=(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I))

theorem verified : Claims where
  contractible _ _ _ _ _ _ h := h.contractible
  glue _ _ _ _ _ _ _ _ _ h := h.glue
  paths _ _ _ _ _ h _ _ _ a b := ⟨h.trans a b,h.reverse a⟩
  logarithm _ _ f h := dlog_closed f h
  period f h := ⟨arc_logs f h, fun _ a => a.increment_eq,increment_exp f h,closed_period f h⟩


end SharpPeriods.PathCocycles
