module

public import PeriodDeligneLogBranch

@[expose] public section

/-! # Local primitives along a punctured holomorphic arc -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLogTrace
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

open PureMeridian (dir)
open PureGerms (Near)
open PureMarks (W)
open DeligneLogBranch (expression)
open PureCup (Raw)
variable {M:Finset (Point X)} {f:Raw (SpaceOf X) 1}
theorem oriented {v:ℂ} (h:v≠0) : dir (decide (v∈slitPlane))*v∈slitPlane := by
  by_cases b:v∈slitPlane
  · simp [dir,b]
  simp only [dir,decide_eq_true_eq,b,ite_false,neg_mul,one_mul]
  rw [mem_slitPlane_iff] at b ⊢
  push Not at b
  left;rw [neg_re]
  have t:v.re≠0:=fun q=>h (Complex.ext q b.2)
  exact neg_pos.mpr (lt_of_le_of_ne b.1 t)

def Trace (f:Raw (SpaceOf X) 1) (s:ℂ→Point X) (r:ℂ→ℂ) (z:ℂ) :=
    ∃a,Near f (s z) a ∧ ∀ᶠw in 𝓝 z,a (s w)-r w=a (s z)-r z

variable {s:ℂ→Point X} {u:ℂ→Point X} {v:ℂ} (h:PureCharts.Algebraic A)
    (hc:HodgeComparison.Curve u 0) (eq:∀ᶠ z in 𝓝[≠] 0,s z=u z)
    (av:∀ᶠ z in 𝓝[≠] 0,s z∈W (X:=SpaceOf X) M)
    (loc:PureLogarithm.Local A M f (u 0) v) (low:u 0∈W (X:=SpaceOf X) M→v=0)
include h hc eq av loc low in
theorem arc : ∃(r:ℂ→ℂ) (k:ℂ),AnalyticAt ℂ r 0 ∧ (v=0 → k=0) ∧
    ∃d,0≤d ∧ ∀z,High z d → Trace f (s ∘ atDisc (c:=c)) (expression c r k) z := by
  obtain ⟨a,ha,ha'⟩:=loc
  let x:=u 0
  let g:=coord A x ∘ u
  have p:AnalyticAt ℂ (a ∘ u) 0:=At.curve (DeligneAnalyticCoordinates.regular h ha) hc
  have q:AnalyticAt ℂ g 0:=At.curve (DeligneAnalyticCoordinates.coordinate h) hc
  have e:∀ᶠz in 𝓝[≠] 0,s z=u z ∧ Near f (s z) (a+v • branch A x (s z)) ∧
      (v≠0 → g z≠0) := by
    have K:=HodgeComparison.curve_continuous hc
    filter_upwards [eq,av,(K.eventually ha').filter_mono nhdsWithin_le_nhds,
      (K.eventually ((A.chart x).open_target.mem_nhds (A.center x))).filter_mono nhdsWithin_le_nhds] with z hz w m t
    rw [hz] at w ⊢
    exact ⟨rfl,m w,fun j l => j (low ((show u z=u 0 from (A.chart x).symm.injOn t (A.center x) (sub_eq_zero.mp l)) ▸ w))⟩
  obtain ⟨d,b,e'⟩:=CompactRows.deep (c:=c) e
  let y:=s ∘ atDisc (c:=c)
  have j (z:ℂ) (r:High z d) : ∀ᶠw in 𝓝 z,High w d:=
    (isOpen_lt continuous_const continuous_im).mem_nhds r
  by_cases t:v=0
  · refine ⟨_,0,p,fun _=>rfl,d,b,fun z hz=>⟨a,by simpa [t] using (e' z hz).2.1,?_⟩⟩
    filter_upwards [j z hz] with w hw
    simp only [Function.comp_apply,expression,mul_zero,add_zero,(e' z hz).1,(e' w hw).1,sub_self]
  obtain ⟨r,k,l,D,m,n⟩:=DeligneLogBranch.expands (c:=c) q (e.mono fun _ w=>w.2.2 t)
  refine ⟨fun z=>a (u z)+v*r z,v*k,p.add (analyticAt_const.mul l),fun h' => (t h').elim,
    max d D,b.trans (le_max_left _ _),fun z hz=>?_⟩
  have hd:High z d:=(le_max_left _ _).trans_lt hz
  have hD:High z D:=(le_max_right _ _).trans_lt hz
  let B:=dir (decide (coord A x (y z)∈slitPlane))
  let L:=expression c r k
  let G:=fun w=>B*exp (L w)
  have E (w:ℂ) (hw:High w (max d D)):G w=B*coord A x (y w) := by
    dsimp only [G,L,y,Function.comp_apply]
    rw [(n w ((le_max_right _ _).trans_lt hw)).2,(e' w ((le_max_left _ _).trans_lt hw)).1]
    rfl
  have ck:ContinuousAt G z:=continuousAt_const.mul (continuous_exp.continuousAt.comp (n z hD).1)
  have N:G z∈slitPlane:=by
    rw [E z hz]
    apply oriented
    change coord A x (s (atDisc _))≠0
    rw [(e' z hd).1]
    exact (e' z hd).2.2 t
  have u':∀ᶠw in 𝓝 z,exp (log (G w))=B*exp (L w):=
    (ck.eventually (isOpen_slitPlane.mem_nhds N)).mono fun _ k' => exp_log (slitPlane_ne_zero k')
  have w':=DeligneLogBranch.equal (ck.clog N) (n z hD).1 u'
  refine ⟨_,(e' z hd).2.1,?_⟩
  have a' (w:ℂ) (hw:High w (max d D)) :
      (a+v • branch A x (y z)) (y w)-expression c (fun t=>a (u t)+v*r t) (v*k) w=v*(log (G w)-L w) := by
    rw [E w hw]
    change a (y w)+v*log (B*coord A x (y w))-(a (u (atDisc w))+v*r (atDisc w)+logCoord c w*(v*k))=_
    rw [←(e' w ((le_max_left _ _).trans_lt hw)).1]
    unfold y L expression;dsimp only [Function.comp_apply];ring
  filter_upwards [w',(isOpen_lt continuous_const continuous_im).mem_nhds hz] with w ew hw
  exact (a' w hw).trans ((congrArg (v*·) ew).trans (a' z hz).symm)

end SharpPeriods.DeligneLogTrace


end

/-! ## Analytic plus logarithmic expansion -/

noncomputable section
set_option autoImplicit false
open Set Function
open scoped Classical
namespace SharpPeriods.DeligneLogTrace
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

open PureMeridian (dir)
open PureGerms (Near)
open PureMarks (W)
open DeligneLogBranch (expression)
open PureCup (Raw)
variable {M:Finset (Point X)} {f:Raw (SpaceOf X) 1}
def Claims:=∀{X:Space} {A:PureDisk.Atlas (SpaceOf X)} {c:ℝ} {M:Finset (Point X)} {f:Raw (SpaceOf X) 1}
  {s u:ℂ→Point X} {v:ℂ}, PureCharts.Algebraic A → HodgeComparison.Curve u 0 →
  (∀ᶠ z in 𝓝[≠] 0,s z=u z) → (∀ᶠ z in 𝓝[≠] 0,s z∈W (X:=SpaceOf X) M) →
  PureLogarithm.Local A M f (u 0) v → (u 0∈W (X:=SpaceOf X) M→v=0) →
  ∃(r:ℂ→ℂ) (k:ℂ),AnalyticAt ℂ r 0 ∧ (v=0 → k=0) ∧
    ∃d,0≤d ∧ ∀z,High z d → Trace f (s ∘ atDisc (c:=c)) (expression c r k) z
theorem verified : Claims := @arc

end SharpPeriods.DeligneLogTrace
