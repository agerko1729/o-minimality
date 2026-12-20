module

public import PeriodPurePole.Multiplier

@[expose] public section

/-! # The simple zero of a holomorphic coordinate -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PurePole
open PureLogarithm PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

variable {B:Atlas X}(h:PureLogarithm.Compatible A B) (k:PureLogarithm.Compatible B A)

def changeChart (A B:Atlas X)(x:X):=trans (A.chart x) (B.chart x)
theorem starts (A B:Atlas X)(x:X):center A x∈(changeChart A B x).source:=
  ⟨middle _ _,by change A.chart x (center A x)∈(B.chart x).target;rw [pivot];exact B.center x⟩
theorem to_center (A B:Atlas X)(x:X):changeChart A B x (center A x)=center B x:=congrArg (B.chart x).symm (pivot _ _)

include h k in
theorem order_one (x:X):Order (coord B x ∘ A.chart x) (center A x) 1:=by
  let b:=changeChart A B x
  let c:=changeChart B A x
  have w:=starts A B x
  have t:AnalyticAt ℂ b (center A x):=h _ _ _ w
  have u:AnalyticAt ℂ c (b (center A x)):=k _ _ _ (b.map_source w)
  have e:c ∘ b=ᶠ[𝓝 (center A x)]id:=Filter.mem_of_superset (b.open_source.mem_nhds w)
    fun _ q=>b.left_inv q
  have l:=e.deriv_eq
  rw [deriv_comp _ u.differentiableAt t.differentiableAt,deriv_id] at l
  have s:deriv b (center A x)≠0:=right_ne_zero_of_mul (l.symm ▸ one_ne_zero)
  change Order (fun z=>b z-center B x) _ 1
  exact Order.one (t.sub analyticAt_const) (sub_eq_zero.mpr (to_center ..)) (by rw [deriv_sub_const];exact s)

include h in
theorem log_across (t:Small B x){y:X}(hy:y∈t.toDisk.U)(hz:y∈(A.chart x).target)(hw:y∈(B.chart x).target):
    ∀ᶠz in 𝓝 ((A.chart x).symm y),HasDerivAt (branch B x y ∘ A.chart x)
      (deriv (coord B x ∘ A.chart x) z/(coord B x (A.chart x z))) z:=by
  let g:=changeChart A B x
  let w:=(A.chart x).symm y
  have j:g w=(B.chart x).symm y:=congrArg (B.chart x).symm ((A.chart x).right_inv hz)
  have b:w∈g.source:=⟨(A.chart x).map_target hz,by change A.chart x w∈(B.chart x).target;rw [(A.chart x).right_inv hz];exact hw⟩
  have m:=branch_derivative t hy
  rw [←j] at m
  filter_upwards [g.open_source.mem_nhds b,(g.continuousAt b).eventually m] with z a p
  have r:=((p.comp z (h _ _ _ a).differentiableAt.hasDerivAt).congr_of_eventuallyEq
    (PureSurface.near a (branch B x y)))
  change HasDerivAt _ (deriv (fun v=>g v-center B x) z/(g z-center B x)) z
  rw [deriv_sub_const,div_eq_mul_inv,mul_comm]
  exact r

end SharpPeriods.PurePole
