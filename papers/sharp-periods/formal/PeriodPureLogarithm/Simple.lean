module

public import PeriodPureLogarithm.Charts

@[expose] public section

/-! # Periods of differential forms with at most simple poles -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureLogarithm
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

variable {b:X→ℂ}{v:ℂ}

theorem branch_derivative (d:Small A x){y:X}(hy:y∈d.toDisk.U):
    ∀ᶠz in 𝓝 ((A.chart x).symm y),HasDerivAt (branch A x y ∘ A.chart x) (z-center A x)⁻¹ z:=by
  let D:=d.toDisk
  let q:=D.side (D.choose y)
  have k:q.symm y∈q.source:=q.map_target (D.chosen hy)
  change d.c.symm y∈q.source at k
  rw [d.inverse] at k
  filter_upwards [q.open_source.mem_nhds k] with z hz
  have t:=D.logDeriv hz
  change HasDerivAt (D.germ y ∘ d.c) (z-d.a)⁻¹ z at t
  rwa [equal d hy.1,d.map,d.pivot] at t

def Simple (A:Atlas X)(M:Finset X)(b:X→ℂ)(x:X)(v:ℂ):=∃g:ℂ→ℂ,AnalyticAt ℂ g (center A x) ∧
  ∀ᶠz in 𝓝 (center A x),A.chart x z∈W M →density A b x z=g z+v*(z-center A x)⁻¹

theorem Simple.primitive [T1Space X](p:Simple A M b x v)(k:x∈W M→v=0):Primitive A M b x v:=by
  obtain ⟨g,hg,s⟩:=p
  obtain ⟨a,ha,t⟩:=primitives hg
  obtain ⟨d,_⟩:=small A x univ_mem
  refine ⟨a,ha,?_⟩
  have l:=((A.chart x).symm.continuousAt (A.center x)).eventually (eventually_mem_nhds_iff.mpr (s.and t))
  filter_upwards [l,d.c.open_target.mem_nhds d.mem,(A.chart x).open_target.mem_nhds (A.center x)] with y r hy w m
  let z:=(A.chart x).symm y
  have hz: z∈(A.chart x).source:=(A.chart x).map_target w
  have e:A.chart x z=y:=(A.chart x).right_inv w
  have q:∀ᶠu in 𝓝 z,A.chart x u∈W M:=((A.chart x).continuousAt hz).preimage_mem_nhds ((opens M).mem_nhds (e.symm ▸ m))
  have n:∀ᶠu in 𝓝 z,HasDerivAt ((v • branch A x y) ∘ A.chart x) (v*(u-center A x)⁻¹) u:=by
    by_cases j:y=x
    · rw [k (j ▸ m),zero_smul];exact .of_forall fun _=>by rw [zero_mul];exact hasDerivAt_const _ _
    have o:y∈d.toDisk.U:=by rw [d.set_U];exact ⟨hy,j⟩
    exact (branch_derivative d o).mono fun _ b=>b.const_mul v
  have u:Integrates A b (A.chart x z) (a+v • branch A x y):=by
    apply from_chart hz
    filter_upwards [r,q,n] with a' r' q' n'
    rw [r'.1 q']
    exact r'.2.add n'
  rwa [e] at u

def LogForm (A:Atlas X)(M:Finset X)(b v:X→ℂ):=(∀x∈W M,v x=0) ∧ ∀x,Simple A M b x (v x)

theorem simple [T1Space X](S:PureMarks.System A M){v:X→ℂ}(h:LogForm A M b v):
    ∃u∈flag A M,(∃f,ReadsIn M f u ∧ Integral A M b f) ∧ ∀x:M,S.periods u x=v x*Disk.unitPeriod:=
  representative S v h.1 (fun x=>(h.2 x).primitive (h.1 x))

end SharpPeriods.PureLogarithm
