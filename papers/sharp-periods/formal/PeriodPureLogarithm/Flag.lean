module

public import PeriodPureResidues

@[expose] public section

/-! # Hodge step defined by local logarithmic primitives -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureLogarithm
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

def coord (A:Atlas X)(x y:X):=(A.chart x).symm y-(A.chart x).symm x
def branch (A:Atlas X)(x y z:X):=log (dir (decide (coord A x y∈slitPlane))*coord A x z)

theorem value (d:Small A x):d.toDisk.v=coord A x:=by
  funext y;rw [Disk.v,d.inverse,d.pivot];rfl

theorem equal (d:Small A x){y:X}(h:y∈d.toDisk.full):d.toDisk.germ y=branch A x y:=by
  funext z
  simp [Disk.germ,Disk.choose,Disk.branch,Disk.target,h,dir,value,branch]

def Regular (A:Atlas X)(x:X)(a:X→ℂ):=AnalyticAt ℂ (a ∘ A.chart x) ((A.chart x).symm x)
def Local (A:Atlas X)(M:Finset X)(f:Raw X 1)(x:X)(v:ℂ):=∃a:X→ℂ,Regular A x a ∧
  ∀ᶠy in 𝓝 x,y∈W M → Near f y (a+ v • branch A x y)
def Log (A:Atlas X)(M:Finset X)(f:Raw X 1):=∀x,∃v,(x∈W M→v=0) ∧ Local A M f x v

theorem Local.add {u v:ℂ}(h:Local A M f x u)(k:Local A M g x v):Local A M (f+g) x (u+v):=by
  obtain ⟨a,p,t⟩:=h
  obtain ⟨b,q,s⟩:=k
  refine ⟨a+b,p.add q,?_⟩
  filter_upwards [t,s] with y hy ky w
  rw [add_smul,add_add_add_comm]
  exact (hy w).add (ky w)

theorem Local.smul {v:ℂ}(h:Local A M f x v)(t:ℂ):Local A M (t • f) x (t*v):=by
  obtain ⟨a,p,k⟩:=h
  refine ⟨t • a,analyticAt_const.mul p,?_⟩
  filter_upwards [k] with y hy w
  rw [mul_smul,←smul_add]
  exact (hy w).smul t

theorem local_zero {a:X→ℂ}(t:Regular A x a)(p:Near f x a):Local A M f x 0:=
  ⟨a,t,p.continue.mono fun _ k _=>by rwa [zero_smul,add_zero]⟩

theorem raw_ambient (h:Has A f):Log A M f:=fun x=>by
  obtain ⟨a,k,p⟩:=h x
  exact ⟨0,fun _=>rfl,local_zero k p⟩

def flag (A:Atlas X)(M:Finset X):Submodule ℂ (PureMarks.H M) where
  carrier:={u|∃f,ReadsIn M f u ∧ Log A M f}
  zero_mem':=by
    obtain ⟨f,k,l⟩:=(periods A).zero_mem
    exact ⟨f,by simpa only [map_zero] using PureGerms.read (i (W M)) k,raw_ambient l⟩
  add_mem':=by
    rintro _ _ ⟨f,k,p⟩ ⟨g,l,q⟩
    refine ⟨f+g,k.add l,fun x=>?_⟩
    obtain ⟨v,s,h⟩:=p x
    obtain ⟨w,t,r⟩:=q x
    exact ⟨_,fun a=>by rw [s a,t a,add_zero],h.add r⟩
  smul_mem':=by
    rintro t _ ⟨f,k,p⟩
    refine ⟨t • f,k.smul t,fun x=>?_⟩
    obtain ⟨v,s,h⟩:=p x
    exact ⟨_,fun a=>by rw [s a,mul_zero],h.smul t⟩

theorem ambient {u:V X 1}(h:u∈periods A):res M u∈flag A M:=by
  obtain ⟨f,k,l⟩:=h
  exact ⟨f,PureGerms.read (i _) k,raw_ambient l⟩

end SharpPeriods.PureLogarithm
