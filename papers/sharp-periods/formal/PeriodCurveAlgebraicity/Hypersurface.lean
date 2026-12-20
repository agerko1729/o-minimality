module

public import PeriodCurveComparisons
public import PeriodGeometricEvaluation

@[expose] public section

/-!
# An empty-interior semialgebraic set lies in a polynomial hypersurface
-/

noncomputable section

namespace SharpPeriods.CurveAlgebraicity

open Set Function Filter
open SharpLN.LN AlgebraicBundleSheet Cycles Cycles.Chains Volumes Boxes Charts
open scoped BigOperators Classical Topology
set_option autoImplicit false

open MvPolynomial
variable {n : ℕ}

theorem stays (p : RPoly n) (x : RealSpace n) (h : eval x p ≠ 0) :
    ∀ᶠ y in 𝓝 x, (0 < eval x p ↔ 0 < eval y p) := by
  rcases lt_or_gt_of_ne h with a|a
  · filter_upwards [(continuous_eval p).continuousAt.eventually_lt continuousAt_const a] with _ b
    exact iff_of_false (not_lt.mpr a.le) (not_lt.mpr b.le)
  filter_upwards [continuousAt_const.eventually_lt (continuous_eval p).continuousAt a] with _ b
  exact iff_of_true a b

theorem hypersurface {U:Set (RealSpace n)} (s : ∃d,Signs U d) (z : interior U=∅) :
    ∃p:RPoly n,p≠0 ∧ ∀x∈U,eval x p=0 := by
  obtain ⟨_,w,b,_⟩ := s
  let v := w.erase 0
  refine ⟨∏p∈v,p,Finset.prod_ne_zero_iff.mpr (fun _ h => (Finset.mem_erase.mp h).1),fun x t => ?_⟩
  rw [eval_prod]
  by_contra h
  have a : ∀ᶠ y in 𝓝 x,Agrees w x y := by
    apply (eventually_all_finset w).mpr
    intro p hp
    by_cases k:p=0
    · simp [k]
    exact stays p x (Finset.prod_ne_zero_iff.mp h p (Finset.mem_erase.mpr ⟨k,hp⟩))
  have u : x∈interior U := mem_interior_iff_mem_nhds.mpr (a.mono fun _ r => (b _ _ r).mp t)
  rw [z] at u
  exact u


end SharpPeriods.CurveAlgebraicity
