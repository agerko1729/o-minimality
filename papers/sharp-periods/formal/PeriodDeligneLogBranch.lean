module

public import PeriodDeligneAnalyticCoordinates

@[expose] public section

/-! # Single-valued logarithms on the upper half-plane -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLogBranch
open CategoryTheory AlgebraicGeometry Schemes Filter
open scoped Schemes AlgebraicGeometry Topology
open PureCharts (SpaceOf)
open ProperPrimitives (At)
open AlgebraicBundle (Op Probe)
open PureLogarithm (Regular coord branch Log)
open RelativeBetti.DiscMonodromy (enter)
variable {X:Space} {x:Point X} {A:PureDisk.Atlas (SpaceOf X)}

open CompactRows (High atDisc)
open AlgebraicBundle.Arc (logCoord)
open Complex
variable {c:ℝ}
abbrev expression (c:ℝ) (r:ℂ→ℂ) (k:ℂ) (z:ℂ):=r (atDisc (c:=c) z)+logCoord c z*k
theorem continuous : Continuous (atDisc (c:=c)) := by unfold atDisc logCoord;fun_prop
theorem expands {u:ℂ→ℂ} (a:AnalyticAt ℂ u 0) (b:∀ᶠ z in 𝓝[≠] 0,u z≠0) :
    ∃ (r:ℂ→ℂ) (k:ℂ),AnalyticAt ℂ r 0 ∧ ∃ d,0≤d ∧ ∀z,High z d →
      ContinuousAt (expression c r k) z ∧ exp (expression c r k z)=u (atDisc (c:=c) z) := by
  have h:¬∀ᶠ z in 𝓝 0,u z=0:=by
    intro p;obtain ⟨_,q,e⟩:=((p.filter_mono nhdsWithin_le_nhds).and b).exists;exact e q
  obtain ⟨n,g,t,w,s⟩:=a.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  let r:=fun z=>log (g 0)+log (g z/g 0)
  have e:AnalyticAt ℂ r 0:=analyticAt_const.add (t.div_const.clog (by simp [w]))
  have p:∀ᶠ z in 𝓝[≠] 0,AnalyticAt ℂ r z ∧ exp (r z)*z^n=u z:=by
    filter_upwards [e.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (t.continuousAt.eventually_ne w).filter_mono nhdsWithin_le_nhds,s.filter_mono nhdsWithin_le_nhds] with z g' l s'
    refine ⟨g',?_⟩
    dsimp only [r]
    rw [exp_add,exp_log w,exp_log (div_ne_zero l w),mul_div_cancel₀ _ w,s',sub_zero,smul_eq_mul,mul_comm]
  obtain ⟨d,i,j⟩:=CompactRows.deep (c:=c) p
  refine ⟨r,n,e,d,i,fun z y => ⟨?_,?_⟩⟩
  · have q:Continuous (logCoord c):=by unfold logCoord;fun_prop
    exact ((j z y).1.continuousAt.comp continuous.continuousAt).add (q.continuousAt.mul continuousAt_const)
  rw [expression,exp_add,mul_comm (logCoord c _),exp_nat_mul]
  exact (j z y).2

theorem equal {f g:ℂ→ℂ} {z:ℂ} (hf:ContinuousAt f z) (hg:ContinuousAt g z) {b:ℂ}
    (e:∀ᶠ w in 𝓝 z,exp (f w)=b*exp (g w)) : ∀ᶠ w in 𝓝 z,f w-g w=f z-g z := by
  let r:=fun w=>f w-g w-(f z-g z)
  have j:r z=0:=sub_self _
  have h:ContinuousAt r z:=(hf.sub hg).sub continuousAt_const
  have t:∀ᶠ w in 𝓝 z,(r w).im∈Ioo (-Real.pi) Real.pi:=by
    apply (continuous_im.continuousAt.comp h).eventually
    exact isOpen_Ioo.mem_nhds (by simp [j,Real.pi_pos])
  filter_upwards [t,e] with w hw ew
  apply sub_eq_zero.mp
  change r w=0
  have n:exp (r w)=1:=by
    unfold r
    rw [exp_sub,exp_sub,exp_sub,ew,e.self_of_nhds,mul_div_cancel_right₀ _ (exp_ne_zero _),
      mul_div_cancel_right₀ _ (exp_ne_zero _),div_self]
    intro k;rw [k,zero_mul] at ew;exact exp_ne_zero _ ew
  rw [←log_exp hw.1 hw.2.le,n,log_one]

def Claims:=∀{c:ℝ} {u:ℂ→ℂ},AnalyticAt ℂ u 0 → (∀ᶠ z in 𝓝[≠] 0,u z≠0) →
    ∃ (r:ℂ→ℂ) (k:ℂ),AnalyticAt ℂ r 0 ∧ ∃ d,0≤d ∧ ∀z,High z d →
      ContinuousAt (expression c r k) z ∧ exp (expression c r k z)=u (atDisc (c:=c) z)
theorem verified : Claims:=@expands

end SharpPeriods.DeligneLogBranch
