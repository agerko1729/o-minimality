module

public import PeriodContinuation.Language
public import PeriodContinuation.Cover
public import PeriodRealized

@[expose] public section

/-!
# Scalar continuation and the sharp filtration on period languages
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Continuation

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes SharpPeriods.Horizontal SharpLN.Filtration

/-- Adding these horizontal evaluations to any admitted period
language preserves effectiveness and all the quantitative estimates
for the three period presentations and the integral graphs. -/
theorem enlarged {L : Assignment} (h : Common.Scope L) :
    Realized.Conclusion (Templates.Together L FlatGraphs) :=
  Realized.conclusion (flat_scope h)

theorem periods (K : ℕ → ℕ) : Realized.Conclusion (Templates.Together (Realized.Generators K) FlatGraphs) :=
  enlarged (Realized.scope_periods K)

end SharpPeriods.Continuation
