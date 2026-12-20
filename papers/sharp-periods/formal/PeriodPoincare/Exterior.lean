module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic

@[expose] public section

/-!
# Contraction in the alternating differential
-/

noncomputable section

open Set Filter Metric
open scoped Classical Topology BigOperators

namespace SharpPeriods.Poincare

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

open ContinuousAlternatingMap
variable {k : ℕ} {x y : E}

abbrev Alt (E H : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [NormedSpace ℂ H] (k : ℕ) := E [⋀^Fin k]→L[ℂ] H

abbrev curry : Alt E H (k+1) →L[ℂ] (E →L[ℂ] Alt E H k) :=
  curryLeftLI.toContinuousLinearMap

def insert (v : E) : Alt E H (k+1) →L[ℂ] Alt E H k :=
  (ContinuousLinearMap.apply ℂ _ v).comp curry

/-- Expand the alternating sum with a new first argument. -/
theorem insert_alternate (B : E →L[ℂ] Alt E H (k+1)) (v : E) :
    insert v (alternatizeUncurryFin B) + alternatizeUncurryFin ((insert v).comp B) = B v := by
  ext w
  change alternatizeUncurryFin B (Fin.cons v w) +
    alternatizeUncurryFin ((insert v).comp B) w = B v w
  rw [alternatizeUncurryFin_apply, alternatizeUncurryFin_apply, Fin.sum_univ_succ]
  have h (i : Fin (k+1)) : i.succ.removeNth (Fin.cons (α := fun _ => E) v w) =
      Fin.cons v (i.removeNth w) := by
    funext j
    cases j using Fin.cases <;> simp [Fin.removeNth]
  simp [h, insert, curry, pow_succ, Matrix.vecCons]

end SharpPeriods.Poincare
