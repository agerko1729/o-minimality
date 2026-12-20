module

public import PeriodPureLogarithm.Simple

@[expose] public section

/-! # Equivalence of logarithmic primitives and simple poles -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureLogarithm
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

variable {a b p:X→ℂ}{v:ℂ}

theorem diff_same (A:Atlas X)(h:Same x a p):D A x a=D A x p:=by
  have e:∀ᶠy in 𝓝 (A.chart x (center A x)),a y-p y=a x-p x:=by rw [pivot];exact h
  have t:a ∘ A.chart x=ᶠ[𝓝 (center A x)] fun z=>(p ∘ A.chart x) z+(a x-p x):=
    (((A.chart x).continuousAt (middle _ _)).eventually e).mono fun _ k=>sub_eq_iff_eq_add'.mp k
  rw [D,t.deriv_eq,deriv_add_const];rfl

theorem integralD (h:Integral A M b f)(hx:x∈W M)(k:Near f x a):D A x a=b x:=by
  obtain ⟨l,t,r⟩:=h x hx
  exact (diff_same A (k.same t (paths (A.chart x) (A.center x)))).trans r.self_of_nhds.2

theorem differential [T1Space X](h:Log A M f):∃b,Integral A M b f:=by
  have w (x:X):∃p:X→ℂ,x∈W M→Regular A x p ∧ Near f x p:=by
    obtain ⟨v,t,p,j,k⟩:=h x
    refine ⟨p,fun m=>⟨j,?_⟩⟩
    simpa only [t m,zero_smul,add_zero] using k.self_of_nhds m
  choose p hp using w
  refine ⟨fun x=>D A x (p x),fun x m=>⟨p x,(hp x m).2,?_⟩⟩
  filter_upwards [(opens M).mem_nhds m,(hp x m).1.near,(hp x m).2.continue] with y hy t k
  exact ⟨t,diff_same A (k.same (hp y hy).2 (paths (A.chart y) (A.center y)))⟩

theorem local_simple (h:Integral A M b f)(k:Local A M f x v)(l:x∈W M→v=0):Simple A M b x v:=by
  obtain ⟨p,hp,t⟩:=k
  obtain ⟨d,_⟩:=small A x univ_mem
  refine ⟨deriv (p ∘ A.chart x),hp.deriv,?_⟩
  have m:=middle A x
  have u:∀ᶠy in 𝓝 (A.chart x (center A x)),y∈d.toDisk.full ∧
      (y∈W M→Near f y (p+v • branch A x y)):=by
    rw [pivot]
    exact Filter.Eventually.and (d.c.open_target.mem_nhds d.mem) t
  filter_upwards [(A.chart x).open_source.mem_nhds m,hp.eventually_analyticAt,((A.chart x).continuousAt m).eventually u]
    with z hz pz r rw'
  let y:=A.chart x z
  have j:∀ᶠw in 𝓝 z, HasDerivAt ((v • branch A x y) ∘ A.chart x) (v*(w-center A x)⁻¹) w:=by
    by_cases e:y=x
    · have n:x∈W M:=e ▸ rw'
      rw [l n,zero_smul];exact .of_forall fun _=>by rw [zero_mul];exact hasDerivAt_const _ _
    have k:y∈d.toDisk.U:=by rw [d.set_U];exact ⟨r.1,e⟩
    have n:=branch_derivative d k
    rw [show (A.chart x).symm y=z from (A.chart x).left_inv hz] at n
    exact n.mono fun _ w=>w.const_mul v
  have n:AnalyticAt ℂ ((v • branch A x y) ∘ A.chart x) z:=
    DifferentiableOn.analyticAt (fun _ k=>k.differentiableAt.differentiableWithinAt) j
  have e:=derivative (a:=p+v • branch A x y) hz (regularAt hz (pz.add n))
  change deriv ((p+v • branch A x y) ∘ A.chart x) z=D A y (p+v • branch A x y)*jac A x z at e
  rw [integralD h rw' (r.2 rw')] at e
  exact e.symm.trans (pz.differentiableAt.hasDerivAt.add j.self_of_nhds).deriv

theorem characterization [T1Space X] :Log A M f ↔∃b v,Integral A M b f ∧ LogForm A M b v:=by
  constructor
  · intro h
    obtain ⟨b,k⟩:=differential h
    choose v p q using h
    exact ⟨b,v,k,p,fun x=>local_simple k (q x) (p x)⟩
  rintro ⟨b,v,t,k,h⟩
  exact fun x=>⟨v x,k x,localForm t ((h x).primitive (k x))⟩

end SharpPeriods.PureLogarithm
