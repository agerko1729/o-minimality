module

public import PeriodPureLogarithm.Integral

@[expose] public section

/-! # Coordinate derivatives and primitive functions -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureLogarithm
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

def jac (A:Atlas X)(x:X)(z:ℂ):=deriv (trans (A.chart x) (A.chart (A.chart x z))) z
def density (A:Atlas X)(b:X→ℂ)(x:X)(z:ℂ):=b (A.chart x z)*jac A x z

variable {z:ℂ}{a b:X→ℂ}
theorem derivative (h:z∈(A.chart x).source)(t:Regular A (A.chart x z) a):
    deriv (a ∘ A.chart x) z=density A (fun x=>D A x a) x z:=(transport A.compatible h rfl t).2

theorem inverse (h:z∈(A.chart x).source):(A.chart x).symm ∘ A.chart x =ᶠ[𝓝 z] id:=
  Filter.mem_of_superset ((A.chart x).open_source.mem_nhds h) fun _ u=>(A.chart x).left_inv u

theorem jac_ne (h:z∈(A.chart x).source):jac A x z≠0:=by
  have v:AnalyticAt ℂ ((A.chart x).symm ∘ A.chart x) z:=analyticAt_id.congr (inverse h).symm
  have t:=derivative h (regularAt h v)
  rw [(inverse h).deriv_eq,deriv_id,density] at t
  exact right_ne_zero_of_mul (t ▸ one_ne_zero)

theorem from_chart (h:z∈(A.chart x).source)
    (p:∀ᶠw in 𝓝 z,HasDerivAt (a ∘ A.chart x) (density A b x w) w):Integrates A b (A.chart x z) a:=by
  have q:∀ᶠw in 𝓝 z,Regular A (A.chart x w) a ∧ D A (A.chart x w) a=b (A.chart x w):=by
    filter_upwards [p,eventually_mem_nhds_iff.mpr p,(A.chart x).open_source.mem_nhds h] with w k m hw
    have u:Regular A (A.chart x w) a:=regularAt hw
      (DifferentiableOn.analyticAt (fun _ j=>j.differentiableAt.differentiableWithinAt) m)
    exact ⟨u,mul_right_cancel₀ (jac_ne hw) ((derivative hw u).symm.trans k.deriv)⟩
  have t:∀ᶠw in 𝓝 ((A.chart x).symm (A.chart x z)),Regular A (A.chart x w) a ∧ D A (A.chart x w) a=b (A.chart x w):=by
    rwa [(A.chart x).left_inv h]
  filter_upwards [(A.chart x).open_target.mem_nhds ((A.chart x).map_source h),
    ((A.chart x).symm.continuousAt ((A.chart x).map_source h)).eventually t] with y hy k
  rwa [(A.chart x).right_inv hy] at k

theorem primitives {g:ℂ→ℂ}(h:AnalyticAt ℂ g (center A x)):
    ∃p:X→ℂ,Regular A x p ∧ ∀ᶠz in 𝓝 (center A x),HasDerivAt (p ∘ A.chart x) (g z) z:=by
  obtain ⟨r,hr,t⟩:=Metric.mem_nhds_iff.mp h.eventually_analyticAt
  obtain ⟨a,k⟩:=(show DifferentiableOn ℂ g (Metric.ball (center A x) r) from
    fun _ u=>(t u).differentiableAt.differentiableWithinAt).isExactOn_ball
  let p:=a ∘ (A.chart x).symm
  have u:∀ᶠz in 𝓝 (center A x),HasDerivAt (p ∘ A.chart x) (g z) z:=by
    filter_upwards [Metric.ball_mem_nhds _ hr,(A.chart x).open_source.mem_nhds (middle _ _)] with z hz w
    exact (k z hz).congr_of_eventuallyEq ((inverse w).mono fun _ e=>congrArg a e)
  exact ⟨p,DifferentiableOn.analyticAt (fun _ j=>j.differentiableAt.differentiableWithinAt) u,u⟩

end SharpPeriods.PureLogarithm
