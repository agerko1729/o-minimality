module

public import PeriodPureMarks.Extension

@[expose] public section

/-! # Integral restriction and extension -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMarks
open PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}

namespace System
variable {M:Finset X}(S:System A M)

theorem discrete {u:H M}(h:ReadsIn M f u)(v:S.periods u=0)(k:Integral (raw (W M) f))(x:X):
    ∃a:X→ℂ,Pulls f a (S.inner x) ∧ ∀y,IntVal (a y):=by
  obtain ⟨b,l⟩:=S.innerPrimitive h v x
  obtain ⟨p,hp⟩:=(S.connected x).nonempty
  let a:=fun y=>if y∈S.inner x then b y-b p else 0
  refine ⟨a,fun σ s=>?_,fun y=>?_⟩
  · rw [l _ s]
    simp only [delta,a,atV,ite_eq_left (s (.single 1)),ite_eq_left (s (.single 0))];ring
  by_cases m:y∈S.inner x
  · obtain ⟨σ,t,u',w⟩:=path ((S.connected x).joinedIn _ hp _ m)
    have z:IntVal (f σ):=k (lift σ fun j=>(t j).2)
    rw [l σ t,delta,u',w] at z
    rwa [show a y=b y-b p from ite_eq_left m]
  exact ⟨0,by rw [show a y=0 from ite_eq_right m,Int.cast_zero]⟩

theorem integral {u:H M}(t:u∈RelativeBetti.lattice (P (Space M)) 1)(p:S.periods u=0):
    ∃v∈RelativeBetti.lattice (P X) 1,res M v=u:=by
  obtain ⟨f,h,k⟩:=exists_integral t
  rw [←raw_up f] at h k
  choose a ha ia using S.discrete h p k
  obtain ⟨g,c,b,l⟩:=S.fill (closed_iff.mpr h.closed)
    (a:=a) (fun x _ m n=>⟨_,(S.open_inner x).mem_nhds ⟨m,n⟩,ha x⟩)
  have d:Integral g:=by
    apply integral_of_local c
    intro x
    obtain ⟨U,e,s⟩:=b x
    exact ⟨U,e,fun σ v=>by rw [s _ v];exact (ia x _).sub (ia x _)⟩
  obtain ⟨w,j⟩:=exists_class c
  exact ⟨w,(lattice_iff _).mpr ⟨_,j,d⟩,PureCup.unique (PureGerms.read (i _) j) (show Reads (raw (W M) g) u from l.symm ▸ h)⟩

include S in
theorem lattice (v:V X 1):res M v∈RelativeBetti.lattice (P (Space M)) 1 ↔ v∈RelativeBetti.lattice (P X) 1:=by
  refine ⟨fun t=>?_,PureGerms.integral (i _)⟩
  obtain ⟨w,h,k⟩:=S.integral t (S.vanishing v)
  rwa [S.injection k] at h

end System
end SharpPeriods.PureMarks
