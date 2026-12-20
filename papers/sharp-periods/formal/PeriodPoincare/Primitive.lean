module

public import PeriodPoincare.Cartan
public import PeriodPoincare.Unique

@[expose] public section

/-!
# The holomorphic Poincaré lemma in all degrees
-/

noncomputable section

open Set Filter Metric
open scoped Classical Topology BigOperators

namespace SharpPeriods.Poincare

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

open ContinuousAlternatingMap
variable {k : ℕ} {x y : E}

variable [CompleteSpace H] {ω : E → Alt E H (k+1)}

/-- Radial weight and exterior differentiation commute when the
weight is the form degree, which increases by one. -/
theorem euler_d (h : AnalyticAt ℂ ω y) :
    extDeriv (euler x (k+1) ω) y = euler x (k+2) (extDeriv ω) y := by
  have e : euler x (k+1) ω =ᶠ[𝓝 y] extDeriv (contract x ω) + contract x (extDeriv ω) :=
    h.eventually_analyticAt.mono fun _ v => (cartan v).symm
  have ha := contract_analytic (x := x) h
  have he := exterior_analytic h
  rw [e.extDeriv_eq, extDeriv_add (exterior_analytic ha).differentiableAt
    (contract_analytic he).differentiableAt,
    extDeriv_extDeriv_apply (ha.contDiffAt (n := ⊤)) le_top, zero_add]
  exact closed_cartan he (extDeriv_extDeriv_apply (h.contDiffAt (n := ⊤)) le_top)

/-- Local holomorphic Poincaré lemma in every positive degree,
with Banach coefficients. The primitive is obtained by radial
contraction after inverting the Euler operator. -/
theorem primitive (h : AnalyticAt ℂ ω x) (hclosed : extDeriv ω =ᶠ[𝓝 x] 0) :
    ∃ g : E → Alt E H k, AnalyticAt ℂ g x ∧ extDeriv g =ᶠ[𝓝 x] ω := by
  obtain ⟨v, hv, e⟩ := exists_euler (k+1) (Nat.succ_pos _) h
  have hz : euler x (k+2) (extDeriv v) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hv.eventually_analyticAt, eventually_eventually_nhds.mpr e, hclosed] with y hy ey cy
    have eg : euler x (k+1) v =ᶠ[𝓝 y] ω := ey
    exact (euler_d hy).symm.trans (eg.extDeriv_eq.trans cy)
  have hd := (exterior_analytic hv).eventually_analyticAt.mono fun _ v => v.differentiableAt
  have c := euler_unique (k+1) hd hz
  refine ⟨contract x v, contract_analytic hv, ?_⟩
  filter_upwards [hv.eventually_analyticAt, c, e] with y hy cy ey
  exact (closed_cartan hy cy).trans ey

end SharpPeriods.Poincare
