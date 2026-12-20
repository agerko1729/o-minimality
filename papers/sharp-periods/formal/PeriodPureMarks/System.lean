module

public import PeriodPureMarks.Disk

@[expose] public section

/-! # Coordinate disks adapted to a finite set of punctures -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureMarks
open PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}

abbrev W (M:Finset X):Set X:=(M:Set X)ᶜ
abbrev Space (M:Finset X):=PureGerms.Part (W M)
abbrev H (M:Finset X):=V (Space M) 1
abbrev res (M:Finset X):V X 1→ₗ[ℂ]H M:=PureGerms.cut (W M) 1
abbrev ReadsIn (M:Finset X)(f:Raw X 1)(u:H M):=Reads (raw (W M) f) u

theorem opens [T1Space X](M:Finset X):IsOpen (W M):=M.finite_toSet.isClosed.isOpen_compl

structure System (A:Atlas X)(M:Finset X) where
  patch : ∀x:X,Small A x
  avoid : ∀x:X,closure (patch x).toDisk.full ⊆ W (M.erase x)

theorem select [RegularSpace X] [T1Space X](A:Atlas X)(M:Finset X):Nonempty (System A M):=by
  have p (x:X):∃d:Small A x,closure d.toDisk.full⊆W (M.erase x):=by
    have h:W (M.erase x)∈𝓝 x:=(opens _).mem_nhds (by simp [W])
    obtain ⟨t,u,v⟩:=exists_mem_nhds_isClosed_subset h
    obtain ⟨a,l⟩:=small A x u
    exact ⟨a,(closure_minimal l v.1).trans v.2⟩
  choose d k using p
  exact ⟨⟨d,k⟩⟩

namespace System
variable {M:Finset X}(S:System A M)
abbrev d (x:X):=(S.patch x).toDisk
abbrev c (x:X):=(S.d x).c

theorem unique {x y:X}(k:y∈M)(p:y∈closure (S.d x).full):y=x:=by
  by_contra h
  exact S.avoid x p (Finset.mem_erase.mpr ⟨h,k⟩)

theorem punctures (x:X):(S.d x).U⊆W M:=by
  intro y p k
  exact p.2 ((S.unique k (subset_closure p.1)).trans (S.patch x).center.symm)

theorem outside {x:X}(k:x∈W M):(S.d x).full⊆W M:=by
  intro y p b
  exact k (S.unique b (subset_closure p) ▸ b)

theorem compat :Conformal S.c:=by
  intro x y z h
  unfold c d at *
  rw [(S.patch x).agree,(S.patch y).agree] at h ⊢
  exact A.compatible x y z ⟨h.1.1,h.2.1⟩

def periods :H M→ₗ[ℂ](M→ℂ):=LinearMap.pi fun x:M=>(S.d x).period (S.punctures x)
theorem eval {u:H M}(h:ReadsIn M f u)(x:M):S.periods u x=(S.d x).read f:=(S.d x).apply (S.punctures x) h

theorem choice (T:System A M):S.periods=T.periods:=by
  apply LinearMap.ext
  intro u
  have p:=Disk.represents u
  have c:=closed_iff.mpr p.closed
  funext x
  rw [S.eval p,T.eval p]
  exact (S.patch x).independent (T.patch x) (c.mono (S.punctures x)) (c.mono (T.punctures x))

theorem integers {u:H M}(p:u∈RelativeBetti.lattice (P (Space M)) 1)(x:M):IntVal (S.periods u x):=
  (S.d x).integral (S.punctures x) p

theorem real (u:H M)(x:M):S.periods (conjugation (Space M) 1 u) x=Star.star (S.periods u x):=
  (S.d x).real (S.punctures x) u

end System
end SharpPeriods.PureMarks
