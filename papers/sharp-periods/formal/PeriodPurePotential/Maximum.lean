module

public import PeriodAlgebraicBundleSheet.Analytic
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

/-! # The maximum principle for imaginary parts of holomorphic functions. -/

noncomputable section

open Set Function Filter
open scoped Topology Classical
namespace SharpPeriods.PurePotential
open AlgebraicBundleSheet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem maximum {g : E → ℂ} {x : E} (h : AnalyticAt ℂ g x)
    (hm : IsLocalMax (Complex.im ∘ g) x) : ∀ᶠy in 𝓝 x,g y=g x := by
  let a : E → ℂ := fun y => -Complex.I * (g y - g x)
  have ha : AnalyticAt ℂ a x := analyticAt_const.mul (h.sub analyticAt_const)
  have ax : a x = 0 := by simp [a]
  have m : IsLocalMax (norm ∘ Complex.exp ∘ a) x := by
    filter_upwards [hm] with y hy
    simpa [a,Complex.norm_exp] using hy
  have b := Complex.eventually_eq_of_isLocalMax_norm
    (ha.cexp.eventually_analyticAt.mono fun _ h => h.differentiableAt) m
  have c : ∀ᶠy in 𝓝 x, (a y).im ∈ Ioo (-Real.pi) Real.pi :=
    (Complex.continuous_im.continuousAt.comp ha.continuousAt).eventually
      (isOpen_Ioo.mem_nhds (by simp [ax,Real.pi_pos]))
  filter_upwards [b,c] with y he hy
  have e : a y = a x := Complex.exp_inj_of_neg_pi_lt_of_le_pi hy.1 hy.2.le
    (by simp [ax,Real.pi_pos]) (by simp [ax,Real.pi_pos.le]) he
  rw [ax] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))

variable {X : Type} [TopologicalSpace X]
def Maximum (u : X → ℝ) := ∀x,IsLocalMax u x → ∀ᶠy in 𝓝 x,u y=u x

theorem constant [LocallyConnectedSpace X] [CompactSpace X] {u : X → ℝ}
    (hc : Continuous u) (h : Maximum u) : IsLocallyConstant u := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  let C := connectedComponent x
  have cl : IsClosed C := isClosed_connectedComponent
  have op : IsOpen C := isOpen_connectedComponent
  obtain ⟨a,ha,m⟩ := cl.isCompact.exists_isMaxOn connectedComponent_nonempty hc.continuousOn
  let V := C ∩ {y | u y = u a}
  have c : IsClopen V := by
    refine ⟨cl.inter (isClosed_eq hc continuous_const),isOpen_iff_mem_nhds.mpr ?_⟩
    rintro y ⟨hy,e⟩
    have hm : IsMaxOn u C y := fun _ hz => le_trans (m hz) e.ge
    filter_upwards [op.mem_nhds hy,h y (hm.isLocalMax (op.mem_nhds hy))] with z hz f
    exact ⟨hz,f.trans e⟩
  have e : C ⊆ V := isPreconnected_connectedComponent.subset_isClopen c ⟨a,ha,ha,rfl⟩
  filter_upwards [op.mem_nhds mem_connectedComponent] with y hy
  exact (e hy).2.trans (e mem_connectedComponent).2.symm

end SharpPeriods.PurePotential
