module

public import PeriodAdmissibleBetti.Power

@[expose] public section

/-!
# Holomorphic changes of parameter on the original disc
-/

noncomputable section

namespace SharpPeriods.AdmissibleBetti

open Set Function AlgebraicGeometry GeometricPeriods RelativeBetti
open RelativeBetti.Monodromy (forms moveQ scalar rank exponent)
open MixedComparison (V)
open scoped Schemes
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (s : Schemes.Point S)

variable {P s} {l : ℕ} {W : Filtration P l} {c : Fin l → ℤ}
open AdmissibleOperator (monodromy)
open AdmissibleWeights (Chain Passes candidate)
open RelativeMonodromy (Relative)
variable {γ : Path s s}
open Monodromy (punctured parameter translate left periodic Lifted)
variable {r q : ℝ} (f : C(punctured r,Schemes.Point S)) (g : C(punctured q,Schemes.Point S))
open Filter
open scoped Topology

theorem small {p : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (0:ℂ),p z) :
    ∀ᶠ q in atBot,∀ z : punctured q,p z.val := by
  obtain ⟨v,hv,t⟩ := Metric.mem_nhds_iff.mp h
  filter_upwards [eventually_le_atBot (Real.log v)] with q hq z
  apply t
  rw [Metric.mem_ball,dist_zero_right]
  exact lt_of_lt_of_le z.property.2 (by rw [← Real.exp_log hv];exact Real.exp_le_exp.mpr hq)

theorem factor {p : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) (h0 : p 0=0) (hv : ¬ ∀ᶠ z in 𝓝 (0:ℂ),p z=0) :
    ∃ m : ℕ,m≠0 ∧ ∃ v : ℂ → ℂ, AnalyticAt ℂ v 0 ∧
    ∀ᶠ z in 𝓝 (0:ℂ),p z=z^m * Complex.exp (v z) := by
  obtain ⟨m,a,ha,hb,h⟩ := hp.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hv
  have hm : m≠0 := by
    rintro rfl
    exact hb (by simpa [h0] using h.self_of_nhds.symm)
  let v := fun z => Complex.log (a 0)+Complex.log (a z/a 0)
  have t : AnalyticAt ℂ v 0 := analyticAt_const.add (ha.div_const.clog (by simp [hb]))
  refine ⟨m,hm,v,t,?_⟩
  filter_upwards [h,ha.continuousAt.eventually_ne hb] with z hz hn
  dsimp only [v]
  rw [Complex.exp_add,Complex.exp_log hb,Complex.exp_log (div_ne_zero hn hb),mul_div_cancel₀ _ hb]
  simpa only [sub_zero,smul_eq_mul] using hz

theorem analytic (w : Weights W c) (h : DiscMonodromy.Meromorphic f)
    {p : ℂ → ℂ} (hp : AnalyticAt ℂ p 0) (h0 : p 0=0) (hn : ¬ ∀ᶠ z in 𝓝 (0:ℂ),p z=0) :
    ∀ᶠ q in atBot,∃! b : C(punctured q,punctured r),
      (∀ z,(b z).val=p z.val) ∧ (All (f.comp b) W c ↔ All f W c) := by
  obtain ⟨m,hm,v,hv,eq⟩ := factor hp h0 hn
  have hy : ∀ᶠ z in 𝓝 (0:ℂ),‖p z‖<Real.exp r :=
    hp.continuousAt.norm.eventually_lt continuousAt_const (by rw [h0,norm_zero];exact Real.exp_pos r)
  filter_upwards [small eq,small hy,small hp.eventually_analyticAt,small hv.eventually_analyticAt]
    with q u a s t
  have hs (z : punctured q) : p z.val ∈ punctured r := by
    refine ⟨?_,a z⟩
    rw [u z]
    exact mul_ne_zero (pow_ne_zero _ z.property.1) (Complex.exp_ne_zero _)
  let b : C(punctured q,punctured r) :=
    ⟨fun z => ⟨p z.val,hs z⟩,
      (continuous_iff_continuousAt.mpr fun z => (s z).continuousAt.comp continuous_subtype_val.continuousAt).subtype_mk _⟩
  let y : C(punctured q,ℂ) :=
    ⟨fun z => v z.val,continuous_iff_continuousAt.mpr fun z => (t z).continuousAt.comp continuous_subtype_val.continuousAt⟩
  refine ⟨b,⟨fun _ => rfl,twisted f w h b y hm u⟩,?_⟩
  exact fun _ ⟨ha,_⟩ => ContinuousMap.ext fun z => Subtype.ext (ha z)


end SharpPeriods.AdmissibleBetti
