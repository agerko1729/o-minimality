module

public import PeriodPathCocycles.Period
public import PeriodPurePole.Multiplier
public import PeriodPurePunctured.Period

@[expose] public section

/-!
# A meromorphic unit has logarithmic derivative of simple pole order
-/

namespace SharpPeriods.BoundaryLogarithms

open Set Function Filter Topology CategoryTheory

set_option autoImplicit false

noncomputable section

/-!
## Singular integrals of logarithmic derivatives by continuous lifting
-/

section d76inc

open scoped Classical
open PathCocycles (Arc param increment Logs)
open PureMarks (W)
open PureGerms (Near)
open Cycles.Chains (Simp)
open PureDisk (Atlas delta)
open PureCup (Raw)
open PureLogarithm (center pivot middle Regular Integral Log D density)
variable {X:TopCat.{0}}{A:Atlas X}{M:Finset X}{x:X}{a u:X→ℂ}

/-- On paths lying in the domain of a nonvanishing function, use the
increment of a lift through the exponential covering map. -/
def raw (u:X→ℂ):Raw X 1:=fun σ=>
  if h:Continuous (u ∘ σ ∘ param) then increment ⟨_,h⟩ else 0

theorem edge (σ:Simp X 1)(p:Arc ℂ)(h:∀t,u (σ (param t))=p t):raw u σ=increment p:=by
  have e:u ∘ σ ∘ param=p:=funext h
  have k:Continuous (u ∘ σ ∘ param):=by rw [e];exact p.continuous
  unfold raw
  rw [dite_eq_left k]
  exact congrArg increment (ContinuousMap.ext h)

theorem cont (h:Regular A x a):ContinuousAt a x:=by
  let c:=A.chart x
  have w:ContinuousAt ((a ∘ c) ∘ c.symm) x:=h.continuousAt.comp (c.symm.continuousAt (A.center x))
  exact w.congr_of_eventuallyEq (Filter.mem_of_superset (c.open_target.mem_nhds (A.center x))
    (fun _ b=>(congrArg a (c.right_inv b)).symm))

theorem local_log (h:Regular A x a)(v:∀ᶠy in 𝓝 x,Complex.exp (a y)=u y):Near (raw u) x a:=by
  refine ⟨_,h.near.and v,fun σ w=>?_⟩
  let r:=σ.comp param
  have t:Continuous (a ∘ r):=continuous_iff_continuousAt.mpr fun z=>(show ContinuousAt a (r z) from cont (w (param z)).1).comp r.continuous.continuousAt
  let p:Arc ℂ:=⟨_,t⟩
  let b:Arc ℂ:=⟨_,Complex.continuous_exp.comp t⟩
  have n:Logs b p:=fun _=>rfl
  rw [edge σ b (fun j=>(w (param j)).2.symm),n.increment_eq]
  change a (σ (param 1))-a (σ (param 0))=_
  rw [PathCocycles.finish,PathCocycles.origin]
  rfl

end d76inc

/-!
## The ordinary logarithmic derivative in conformal coordinates
-/

section d76diff

open scoped Classical
open PathCocycles (Arc param increment Logs)
open PureMarks (W)
open PureGerms (Near)
open Cycles.Chains (Simp)
open PureDisk (Atlas delta)
open PureCup (Raw)
open PureLogarithm (center pivot middle Regular Integral Log D density)
variable {X:TopCat.{0}}{A:Atlas X}{M:Finset X}{x:X}{a u:X→ℂ}

abbrev coeff (A:Atlas X)(u:X→ℂ)(x:X):=D A x u / u x
def UnitOn (A:Atlas X)(M:Finset X)(u:X→ℂ):=∀x∈W M,Regular A x u ∧ u x≠0

theorem derivative (h:Regular A x a)(v:∀ᶠy in 𝓝 x,Complex.exp (a y)=u y):
    D A x a=coeff A u x:=by
  have t:=v.self_of_nhds
  have d:=h.differentiableAt.hasDerivAt.cexp
  have n:∀ᶠy in 𝓝 (A.chart x (center A x)),Complex.exp (a y)=u y:=by rwa [pivot]
  have r:(u ∘ A.chart x)=ᶠ[𝓝 (center A x)] fun y=>Complex.exp ((a ∘ A.chart x) y):=
    (((A.chart x).continuousAt (middle ..)).eventually n).mono (fun _ w=>w.symm)
  have l:=r.deriv_eq.trans d.deriv
  change D A x u=Complex.exp (a (A.chart x (center A x)))*D A x a at l
  rw [pivot] at l
  unfold coeff
  rw [l,←t,mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

theorem integrates (h:UnitOn A M u):Integral A M (coeff A u) (raw u):=by
  intro x hx
  obtain ⟨g,b⟩:=h x hx
  let a:=fun y=>Complex.log (u y/u x)+Complex.log (u x)
  have m:Regular A x a:=by
    have p:((u ∘ A.chart x) (center A x)/u x)∈Complex.slitPlane:=by
      rw [comp_apply,pivot,div_self b];exact Complex.one_mem_slitPlane
    exact ((g.div analyticAt_const b).clog p).add analyticAt_const
  have k:∀ᶠy in 𝓝 x,Complex.exp (a y)=u y:=by
    filter_upwards [(cont g).eventually_ne b] with y hy
    unfold a
    rw [Complex.exp_add,Complex.exp_log (div_ne_zero hy b),Complex.exp_log b,div_mul_cancel₀ _ b]
  refine ⟨a,local_log m k,?_⟩
  filter_upwards [m.near,eventually_mem_nhds_iff.mpr k] with y hy ty
  exact ⟨hy,derivative hy ty⟩

theorem expression (h:UnitOn A M u){z:ℂ}(t:z∈(A.chart x).source)(r:A.chart x z∈W M):
    density A (coeff A u) x z=deriv (u ∘ A.chart x) z/u (A.chart x z):=by
  rw [PureLogarithm.derivative t (h _ r).1]
  unfold density coeff
  ring

end d76diff

/-!
## A meromorphic unit has logarithmic derivative of simple pole order
-/

section d76ratio

open scoped Classical
open PathCocycles (Arc param increment Logs)
open PureMarks (W)
open PureGerms (Near)
open Cycles.Chains (Simp)
open PureDisk (Atlas delta)
open PureCup (Raw)
open PureLogarithm (center pivot middle Regular Integral Log D density)
variable {X:TopCat.{0}}{A:Atlas X}{M:Finset X}{x:X}{a u:X→ℂ}

def QuotientAt (v:ℂ→ℂ)(z:ℂ):=∃a b:ℂ→ℂ,AnalyticAt ℂ a z ∧ AnalyticAt ℂ b z ∧
  (¬ a=ᶠ[𝓝 z]0) ∧ (¬ b=ᶠ[𝓝 z]0) ∧ ∀ᶠw in 𝓝 z,w≠z → b w≠0 → v w=a w/b w

theorem poles {v:ℂ→ℂ}{z:ℂ}(h:QuotientAt v z):
    ∃q:ℤ,PurePole.Simple (fun s=>deriv v s/v s) z q:=by
  obtain ⟨a,b,ha,hb,ta,tb,e⟩:=h
  obtain ⟨n,p⟩:=PurePole.order ha ta
  obtain ⟨m,l⟩:=PurePole.order hb tb
  obtain ⟨r,hr,f⟩:=p.derivative
  obtain ⟨s,hs,g⟩:=l.derivative
  refine ⟨(n:ℤ)-m,r-s,hr.sub hs,?_⟩
  filter_upwards [ha.eventually_analyticAt,hb.eventually_analyticAt,eventually_mem_nhds_iff.mpr e,f,g] with w x y t r' s' h'
  obtain ⟨u,j⟩:=r' h'
  obtain ⟨b',k⟩:=s' h'
  have q:v=ᶠ[𝓝 w] a/b:=by
    filter_upwards [t,eventually_ne_nhds h',y.continuousAt.eventually_ne b'] with _ i c d
    exact i c d
  have d:deriv v w/v w=deriv a w/a w-deriv b w/b w:=by
    rw [q.deriv_eq,q.self_of_nhds,(x.differentiableAt.hasDerivAt.div y.differentiableAt.hasDerivAt b').deriv,Pi.div_apply]
    field_simp
  rw [d,j,k,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,Pi.sub_apply]
  ring

def AtInfinity (A:Atlas X)(M:Finset X)(u:X→ℂ):=
    ∀x∉W M,QuotientAt (u ∘ A.chart x) (center A x)

theorem regular (h:UnitOn A M u)(w:x∈W M):PureLogarithm.Simple A M (coeff A u) x 0:=by
  obtain ⟨r,t⟩:=h x w
  have b:(u ∘ A.chart x) (center A x)≠0:=by rwa [comp_apply,pivot]
  refine ⟨_,r.deriv.div r b,?_⟩
  filter_upwards [(A.chart x).open_source.mem_nhds (middle A x)] with z hz hx
  rw [zero_mul,add_zero]
  exact expression h hz hx

theorem point (h:UnitOn A M u)(v:AtInfinity A M u)(x:X):∃n:ℤ,
    (x∈W M→n=0) ∧ PureLogarithm.Simple A M (coeff A u) x n:=by
  by_cases a:x∈W M
  · exact ⟨0,fun _=>rfl,by rw [Int.cast_zero];exact regular h a⟩
  obtain ⟨n,g,hg,l⟩:=poles (v x a)
  refine ⟨n,fun e=>(a e).elim,g,hg,?_⟩
  filter_upwards [(A.chart x).open_source.mem_nhds (middle A x),l] with z hz r t
  have b:z≠center A x:=fun b=>a (by rwa [b,pivot] at t)
  rw [expression h hz t,←div_eq_mul_inv]
  exact r b

theorem logarithmic [T1Space X](h:UnitOn A M u)(v:AtInfinity A M u):Log A M (raw u):=by
  choose n b q using point h v
  exact PureLogarithm.characterization.mpr ⟨coeff A u,fun x=>n x,integrates h,fun x hx=>by simp [b x hx],q⟩

end d76ratio

end
end SharpPeriods.BoundaryLogarithms
