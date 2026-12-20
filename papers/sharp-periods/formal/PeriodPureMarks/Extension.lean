module

public import PeriodPureMarks.Restriction

@[expose] public section

/-! # The kernel of the meridian period map -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMarks
open PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}

namespace System
variable {M:Finset X}(S:System A M)

def Extends (f:Raw X 1)(a:X→X→ℂ):=∀x y,y∈(S.d x).full →y∈W M→Near f y (a x)

theorem fill (h:ClosedIn (W M) f){a:X→X→ℂ}(k:S.Extends f a):∃g:Raw X 1,
    diff g=0 ∧ (∀x,Near g x (a x)) ∧ raw (W M) g=raw (W M) f:=by
  have l:Coherent a:=by
    intro x
    filter_upwards [(S.c x).open_target.mem_nhds (S.patch x).mem] with y hy
    by_cases m:y∈M
    · rw [S.unique m (subset_closure hy)]
      exact .of_forall fun _=>by rw [sub_self,sub_self]
    exact (k x y hy m).same (k y y (S.patch y).mem m) (paths (A.chart y) (A.center y))
  obtain ⟨g,⟨t,p⟩,_⟩:=glue l
  refine ⟨g,t,p,coincide (PureLocal.closed_pull (i (W M)) t) (closed_iff.mp h) fun x=>?_⟩
  exact ((p x).map (i (W M))).agree ((k x x (S.patch x).mem x.prop).map (i (W M)))

def inner (x:X):=(S.d x).full ∩ W M
theorem marked (x:X)(h:x∈M):S.inner x=(S.d x).U:=by
  rw [inner,(S.patch x).set_U]
  refine subset_antisymm (fun y k=>⟨k.1,fun t=>k.2 (mem_singleton_iff.mp t ▸ h)⟩) ?_
  rw [←(S.patch x).set_U]
  exact fun _ v=>⟨v.1,S.punctures _ v⟩

theorem free (x:X)(h:x∈W M):S.inner x=(S.d x).full:=inter_eq_left.mpr (S.outside h)

theorem open_inner (x:X):IsOpen (S.inner x):=by
  by_cases t:x∈M
  · rw [marked _ _ t];exact (S.d x).opens
  rw [free _ _ t];exact (S.c x).open_target

theorem connected (x:X):IsPathConnected (S.inner x):=by
  by_cases t:x∈M
  · rw [marked _ _ t];exact (S.d x).joined
  rw [free _ _ t,Disk.full,←(S.c x).image_source_eq_target]
  have h:Convex ℝ (S.c x).source:=by rw [(S.d x).source];exact convex_ball ..
  exact (h.isPathConnected ⟨_,(S.d x).src⟩).image' (S.c x).continuousOn

theorem innerPrimitive {u:H M}(h:ReadsIn M f u)(v:S.periods u=0)(x:X):
    ∃a:X→ℂ,Pulls f a (S.inner x):=by
  have t:=closed_iff.mpr h.closed
  by_cases j:x∈M
  · rw [marked _ _ j]
    refine ((S.d x).classification (t.mono (S.punctures x))).mp ?_
    exact (S.eval h ⟨x,j⟩).symm.trans (congrFun v ⟨x,j⟩)
  rw [free _ _ j];exact S.ordinary x (t.mono (S.outside j))

theorem extension {u:H M}(h:ReadsIn M f u)(v:S.periods u=0):∃g:Raw X 1,diff g=0 ∧ raw (W M) g=raw (W M) f:=by
  choose a ha using S.innerPrimitive h v
  obtain ⟨g,c,_,k⟩:=S.fill (closed_iff.mpr h.closed)
    (a:=a) (fun x _ t w=>⟨_,(S.open_inner x).mem_nhds ⟨t,w⟩,ha x⟩)
  exact ⟨g,c,k⟩

theorem kernel :S.periods.ker=(res M).range:=by
  refine le_antisymm (fun u v=>?_) ?_
  · have h:=Disk.represents u
    obtain ⟨f,c,k⟩:=S.extension h v
    obtain ⟨w,t⟩:=exists_class c
    exact ⟨w,PureCup.unique (PureGerms.read (i _) t) (show Reads (raw (W M) f) u from k.symm ▸ h)⟩
  rintro _ ⟨w,rfl⟩
  exact S.vanishing w

end System
end SharpPeriods.PureMarks
