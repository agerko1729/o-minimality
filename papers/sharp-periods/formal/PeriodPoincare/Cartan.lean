module

public import PeriodPoincare.Exterior
public import PeriodPoincare.Euler

@[expose] public section

/-!
# Cartan’s identity for the Euler vector field
-/

noncomputable section

open Set Filter Metric
open scoped Classical Topology BigOperators

namespace SharpPeriods.Poincare

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

open ContinuousAlternatingMap
variable {k : ℕ} {x y : E}

variable {ω : E → Alt E H (k+1)}

def contract (x : E) (ω : E → Alt E H (k+1)) (y : E) : Alt E H k :=
  (ω y).curryLeft (y-x)

theorem contract_analytic (h : AnalyticAt ℂ ω y) : AnalyticAt ℂ (contract x ω) y :=
  ((curry (E := E) (H := H) (k := k)).analyticAt_bilinear _).comp (h.prod (analyticAt_id.sub analyticAt_const))

theorem exterior_analytic [CompleteSpace H] {α : E → Alt E H k} (h : AnalyticAt ℂ α y) :
    AnalyticAt ℂ (extDeriv α) y := by
  let A := alternatizeUncurryFinCLM ℂ E H (n := k)
  have ha := A.analyticAt (𝕜 := ℂ) (F := Alt E H (k+1)) (fderiv ℂ α y)
  exact ha.comp h.fderiv

theorem derivative_contract (h : AnalyticAt ℂ ω y) :
    fderiv ℂ (contract x ω) y = (ω y).curryLeft + (insert (y-x)).comp (fderiv ℂ ω y) := by
  let C := curry (E := E) (H := H) (k := k)
  have hC := C.hasFDerivAt (x := ω y)
  have hω := hC.comp (𝕜 := ℂ) (G := E →L[ℂ] Alt E H k) y h.differentiableAt.hasFDerivAt
  have t := hω.clm_apply
    ((hasFDerivAt_id y).sub_const x)
  exact t.fderiv

/-- Cartan's identity for the radial vector field includes
the contribution of the degree of the form. -/
theorem cartan (h : AnalyticAt ℂ ω y) :
    extDeriv (contract x ω) y + contract x (extDeriv ω) y = euler x (k+1) ω y := by
  unfold extDeriv
  rw [derivative_contract h, alternatizeUncurryFin_add, alternatizeUncurryFin_curryLeft]
  change (k+1) • ω y + _ + insert (y-x) (alternatizeUncurryFin (fderiv ℂ ω y)) = _
  rw [add_assoc, add_comm (alternatizeUncurryFin _), insert_alternate]
  exact add_comm _ _

theorem closed_cartan (h : AnalyticAt ℂ ω y) (he : extDeriv ω y = 0) :
    extDeriv (contract x ω) y = euler x (k+1) ω y := by
  rw [← cartan h, contract, he, curryLeft_zero, zero_apply, add_zero]

end SharpPeriods.Poincare
