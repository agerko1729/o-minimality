module

public import PeriodPureLogarithm.Analytic

@[expose] public section

/-! # Ordinary singular integration of global holomorphic forms -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureLogarithm
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

variable {a b t:X→ℂ}

def Integrates (A:Atlas X)(b:X→ℂ)(x:X)(t:X→ℂ):=
  ∀ᶠy in 𝓝 x,Regular A y t ∧ D A y t=b y

theorem Integrates.compare {l:X→ℂ}(h:Integrates A b x t)(k:Integrates A b x l):Same x t l:=
  constant ((h.and k).mono fun _ ⟨v,w⟩=>⟨v.1,w.1,v.2.trans w.2.symm⟩)

def Integral (A:Atlas X)(M:Finset X)(b:X→ℂ)(f:Raw X 1):=
  ∀x∈W M,∃a,Near f x a ∧ Integrates A b x a

def Primitive (A:Atlas X)(M:Finset X)(b:X→ℂ)(x:X)(v:ℂ):=
  ∃a:X→ℂ,Regular A x a ∧ ∀ᶠy in 𝓝 x,y∈W M → Integrates A b y (a+v • branch A x y)

theorem localForm (h:Integral A M b f){v:ℂ}(k:Primitive A M b x v):Local A M f x v:=by
  obtain ⟨a,hx,p⟩:=k
  refine ⟨a,hx,?_⟩
  filter_upwards [p] with y hy w
  obtain ⟨l,s,t⟩:=h y w
  exact s.change (t.compare (hy w))

theorem integrate [T1Space X](h:∀x∈W M,∃l,Integrates A b x l):∃f:Raw X 1,ClosedIn (W M) f ∧ Integral A M b f:=by
  have p (x:X):∃l,x∈W M→Integrates A b x l:=by
    by_cases k:x∈W M
    · obtain ⟨l,s⟩:=h x k
      exact ⟨l,fun _=>s⟩
    exact ⟨0,fun v=>(k v).elim⟩
  choose a ha using p
  have e:∀x∈W M,∀ᶠy in 𝓝 x,Same y (a x) (a y):=by
    intro x hx
    filter_upwards [(opens M).mem_nhds hx,eventually_mem_nhds_iff.mpr (ha x hx)] with y hy t
    exact Integrates.compare (show Integrates A b y (a x) from t) (ha y hy)
  obtain ⟨f,d,s⟩:=glueIn (opens M) a e
  exact ⟨f,d,fun x hx=>⟨_,s x hx,ha x hx⟩⟩

theorem unique (h:Integral A M b f)(k:Integral A M b g)
    (c:ClosedIn (W M) f)(d:ClosedIn (W M) g):raw (W M) f=raw (W M) g:=by
  apply coincide (closed_iff.mp c) (closed_iff.mp d)
  intro x
  obtain ⟨p,t,v⟩:=h x x.prop
  obtain ⟨l,s,w⟩:=k x x.prop
  exact ((t.change (v.compare w)).map (i (W M))).agree (s.map (i (W M)))

theorem representative [T1Space X](S:PureMarks.System A M) (v:X→ℂ)
    (k:∀x∈W M,v x=0)(h:∀x,Primitive A M b x (v x)):
    ∃u∈flag A M,(∃f,ReadsIn M f u ∧ Integral A M b f) ∧ ∀x:M,S.periods u x=v x*Disk.unitPeriod:=by
  have t (x:X)(hx:x∈W M):∃l,Integrates A b x l:=by
    obtain ⟨a,_,p⟩:=h x
    exact ⟨_,p.self_of_nhds hx⟩
  obtain ⟨f,d,j⟩:=integrate t
  obtain ⟨u,p⟩:=exists_class (closed_iff.mp d)
  have r (x):=localForm j (h x)
  exact ⟨u,⟨f,p,fun x=>⟨v x,k x,r x⟩⟩,⟨f,p,j⟩,fun x=>detect S p x (r x)⟩

end SharpPeriods.PureLogarithm
