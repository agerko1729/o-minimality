module

public import PeriodPureLogarithm.Flag

@[expose] public section

/-! # Strict restriction of the holomorphic step across punctures -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureLogarithm
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
variable {X:TopCat.{0}} {x:X} {f g:Raw X 1}
variable {A:Atlas X}
variable {M:Finset X}

variable (S:PureMarks.System A M) {u:PureMarks.H M}

theorem detect (h:ReadsIn M f u)(x:M){v:ℂ}(k:Local A M f x v):S.periods u x=v*Disk.unitPeriod:=by
  obtain ⟨a,_,k⟩:=k
  obtain ⟨t,l⟩:=small A x (inter_mem ((S.c x).open_target.mem_nhds (S.patch x).mem) k)
  have q:t.toDisk.full⊆(S.d x).full:=fun _ b=>(l b).1
  have w:t.toDisk.U⊆W M:=(t.restrict (S.patch x) q).trans (S.punctures x)
  have d:=closed_iff.mpr h.closed
  rw [S.eval h,←t.nested (S.patch x) q (d.mono (S.punctures x))]
  apply t.toDisk.detect (d.mono w) (a:=a)
  intro y hy
  rw [equal _ hy.1]
  exact (l hy.1).2 (w hy)

theorem coefficients (h:ReadsIn M f u)(l:Log A M f):∀x,Local A M f x (PureResidues.coeff S f x):=by
  intro x
  obtain ⟨v,p,k⟩:=l x
  unfold PureResidues.coeff
  split
  next hx=>
    have t:=detect S h ⟨x,hx⟩ k
    rw [S.eval h] at t
    rwa [Disk.coeff,t,mul_div_cancel_right₀ _ Disk.unitPeriod_ne_zero]
  next hx=>rwa [p hx] at k

theorem regular [T1Space X](h:ReadsIn M f u)(k:∀x,Local A M f x 0):u∈(periods A).map (res M):=by
  choose a p q using k
  simp only [zero_smul,add_zero] at q
  have b (x:X)(t:x∈W M):Near f x (a x):=(q x).self_of_nhds t
  have t:Coherent a:=by
    intro x
    filter_upwards [q x,(opens (M.erase x)).mem_nhds (by simp [W])] with y v w
    by_cases d:y=x
    · subst y
      exact .of_forall fun _=>by rw [sub_self,sub_self]
    have l:y∈W M:=fun e=>w (Finset.mem_erase.mpr ⟨d,e⟩)
    exact (v l).same (b y l) (paths (A.chart y) (A.center y))
  obtain ⟨g,⟨d,l⟩,_⟩:=glue t
  have e:raw (W M) g=raw (W M) f:=coincide (PureLocal.closed_pull (i (W M)) d) h.closed
    fun x=>((l x).map (i (W M))).agree ((b x x.prop).map (i (W M)))
  obtain ⟨w,hg⟩:=exists_class d
  exact ⟨w,⟨g,hg,fun x=>⟨a x,p x,l x⟩⟩,PureCup.unique (PureGerms.read (i _) hg)
    (show Reads (raw (W M) g) u from e.symm ▸ h)⟩

theorem kernel [T1Space X]:flag A M ⊓ S.periods.ker=(periods A).map (res M):=by
  refine le_antisymm ?_ ?_
  · rintro u ⟨⟨f,h,l⟩,v⟩
    refine regular h fun x=>?_
    obtain ⟨c,t,k⟩:=l x
    by_cases d:x∈M
    · have z: c*Disk.unitPeriod=0:=(detect S h ⟨x,d⟩ k).symm.trans (congrFun v ⟨x,d⟩)
      rwa [(mul_eq_zero.mp z).resolve_right Disk.unitPeriod_ne_zero] at k
    rwa [t d] at k
  rintro _ ⟨u,j,rfl⟩
  exact ⟨ambient j,S.vanishing u⟩

include S in
theorem strict [T1Space X]:(flag A M).comap (res M)=periods A:=by
  refine le_antisymm ?_ (fun _ h=>ambient (M:=M) h)
  intro v h
  have k:res M v∈flag A M ⊓ S.periods.ker:=⟨h,S.vanishing v⟩
  rw [kernel S] at k
  obtain ⟨u,l,e⟩:=k
  rwa [S.injection e] at l

end SharpPeriods.PureLogarithm
