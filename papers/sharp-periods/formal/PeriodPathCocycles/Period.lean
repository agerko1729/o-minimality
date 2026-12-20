module

public import Mathlib.Topology.ContinuousMap.Algebra
public import PeriodPathCocycles.Logarithm

@[expose] public section

/-!
# The logarithmic period is a closed cocycle with integral winding
-/

noncomputable section

namespace SharpPeriods.PathCocycles

open Set Function Convexity unitInterval Cycles.Chains
set_option autoImplicit false

variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y] [AddCommGroup G]


def dlog (f : C(X,ℂ)) (p : Arc X) := increment (f.comp p)

theorem Logs.primitive {f v : C(X,ℂ)} (h : Logs f v) : Primitive (dlog f) v :=
  fun p => (h.pull p).increment_eq

theorem dlog_closed (f : C(X,ℂ)) (h : ∀ x,f x≠0) : Closed (dlog f) := by
  intro a
  let _ := simplex_contractible 2
  obtain ⟨v,hv⟩ := logs (f.comp a) (fun x => h (a x))
  exact hv.primitive.closed (.id (Delta 2))

theorem increment_exp (f : Arc ℂ) (h : ∀ t,f t≠0) :
    Complex.exp (increment f)=f 1/f 0 := by
  obtain ⟨v,hv⟩ := arc_logs f h
  rw [hv.increment_eq,Complex.exp_sub,hv,hv]

theorem increment_log (f : Arc ℂ) (h : ∀ t,f t≠0) (v : ℂ) (hv : Complex.exp v=f 1/f 0) :
    ∃ n : ℤ,increment f=v+(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) :=
  Complex.exp_eq_exp_iff_exists_int.mp ((increment_exp f h).trans hv.symm)

theorem closed_period (f : Arc ℂ) (h : ∀ t,f t≠0) (q : f 1=f 0) :
    ∃ n : ℤ,increment f=(n:ℂ)*(2*(Real.pi:ℂ)*Complex.I) := by
  have := increment_log f h 0 (by rw [q,Complex.exp_zero,div_self (h 0)])
  simpa only [zero_add] using this

theorem increment_mul (f g : Arc ℂ) (h : ∀ t,f t≠0) (k : ∀ t,g t≠0) :
    increment (f*g)=increment f+increment g := by
  obtain ⟨v,hv⟩ := arc_logs f h
  obtain ⟨w,hw⟩ := arc_logs g k
  have t : Logs (f*g) (v+w) := fun x => (Complex.exp_add _ _).trans (congrArg₂ (·*·) (hv x) (hw x))
  rw [t.increment_eq,hv.increment_eq,hw.increment_eq]
  change v 1+w 1-(v 0+w 0)=_
  abel

theorem increment_quot (f g k : Arc ℂ) (h : ∀ t,f t≠0) (p : ∀ t,g t≠0)
    (q : ∀ t,k t=f t/g t) : increment k=increment f-increment g := by
  have e : k*g=f := ContinuousMap.ext fun t => by
    change k t*g t=f t
    rw [q,div_mul_cancel₀ _ (p t)]
  have z : ∀ t,k t≠0 := fun t => (q t).symm ▸ div_ne_zero (h t) (p t)
  exact eq_sub_of_add_eq ((increment_mul k g z p).symm.trans (congrArg increment e))


end SharpPeriods.PathCocycles
