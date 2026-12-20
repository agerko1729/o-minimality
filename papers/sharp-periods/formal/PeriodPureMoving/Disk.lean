module

public import PeriodPureIndex

@[expose] public section

/-! # Correcting the position of a marked point in a coordinate disk -/

noncomputable section
open Set Function Filter CategoryTheory
open scoped Classical Topology
namespace SharpPeriods.PureMoving
open PureMarks PureDisk PureIndex PureMeridian
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {A:Atlas X}
variable {S:Type} [TopologicalSpace S] {p:S}

structure DiskShift (A:Atlas X)(x:X) (U:Set X) where
  f:C(X,ℝ)
  inside:∀ᶠw in 𝓝 x,f w=1
  outside:∀z∉U∩(A.chart x).target,∀ᶠw in 𝓝 z,f w=0

theorem shift [NormalSpace X][RegularSpace X](A:Atlas X){U:Set X}(u:U∈𝓝 x):Nonempty (DiskShift A x U):=by
  obtain ⟨V,v,p',r⟩:=exists_mem_nhds_isClosed_subset (inter_mem u ((A.chart x).open_target.mem_nhds (A.center x)))
  obtain ⟨D,d,j,k⟩:=exists_mem_nhds_isClosed_subset (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr v))
  obtain ⟨f,b,c,_⟩:=exists_continuous_zero_one_of_isClosed (s:=(interior V)ᶜ) isOpen_interior.isClosed_compl j
    (Set.disjoint_left.mpr fun _ e t=>e (k t))
  refine ⟨⟨f,Filter.Eventually.mono d (fun _ t=>c t),fun z t=>?_⟩⟩
  filter_upwards [p'.isOpen_compl.mem_nhds (show z∉V from fun e=>t (r e))] with w l
  exact b fun e=>l (interior_subset e)

namespace DiskShift
variable {U:Set X}(c:C(S,X))(d:DiskShift A (c p) U)
local notation "B" => A.chart (c p)

def argument (z:S×X):ℂ:= (B).symm z.2-d.f z.2 • coord A (c p) (c z.1)
def move (z:S×X):X:=if z.2∈(B).target then B (d.argument c z) else z.2

theorem fixed (w:X):d.move c (p,w)=w:=by
  by_cases h:w∈(B).target
  · simp only [move,ite_eq_left h,argument,coord,sub_self,smul_zero,sub_zero]
    exact (B).right_inv h
  simp only [move,ite_eq_right h]

theorem zero (z:S×X)(k:d.f z.2=0):d.move c z=z.2:=by
  by_cases h:z.2∈(B).target
  · simp only [move,ite_eq_left h,argument,k,zero_smul,sub_zero]
    exact (B).right_inv h
  simp only [move,ite_eq_right h]

def Good (z:S×X):=z.2∈(B).target ∧ c z.1∈(B).target ∧ d.argument c z∈(B).source

theorem regular {z:S×X}(u:z.2∈(B).target)(v:c z.1∈(B).target):
    ContinuousAt (d.argument c) z :=
  (((B).symm.continuousAt u).comp continuousAt_snd).sub ((d.f.continuous.continuousAt.comp continuousAt_snd).smul
    (((continuous_coord v).comp c.continuous.continuousAt).comp continuousAt_fst))

theorem good (w:X)(u:w∈(B).target):∀ᶠz in 𝓝 (p,w),d.Good c z:=by
  have t:d.argument c (p,w)∈(B).source:=by
    simp only [argument,coord,sub_self,smul_zero,sub_zero]
    exact (B).map_target u
  have v:=A.center (c p)
  exact ((continuousAt_snd.eventually ((B).open_target.mem_nhds u)).and
    ((((c.continuous.comp continuous_fst).continuousAt (x:=(p,w))).eventually ((B).open_target.mem_nhds v)).and
      ((d.regular c (z:=(p,w)) u v).eventually ((B).open_source.mem_nhds t))))

theorem near (w:X):∀ᶠz in 𝓝 (p,w),ContinuousAt (d.move c) z:=by
  by_cases s:w∈(B).target
  · filter_upwards [d.good c w s] with z k
    apply (((B).continuousAt k.2.2).comp (d.regular c k.1 k.2.1)).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually ((B).open_target.mem_nhds k.1)] with l u
    exact ite_eq_left u
  have t : d.move c =ᶠ[𝓝 (p,w)] Prod.snd :=
    (continuousAt_snd.eventually (d.outside w fun e=>s e.2)).mono fun z k=>d.zero c z k
  filter_upwards [eventually_eventually_nhds.mpr t] with z h
  exact continuousAt_snd.congr_of_eventuallyEq h
end DiskShift
end SharpPeriods.PureMoving
end

noncomputable section
open Set Function Filter CategoryTheory
open scoped Classical Topology
namespace SharpPeriods.PureMoving
open PureMarks PureDisk PureIndex PureMeridian
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {A:Atlas X}
variable {S:Type} [TopologicalSpace S] {p:S}

namespace DiskShift
variable {U:Set X}(c:C(S,X))(d:DiskShift A (c p) U)
local notation "B" => A.chart (c p)

theorem at_center {z:S×X}(h:d.Good c z)(k:d.f z.2=1):d.move c z=c p ↔ z.2=c z.1:=by
  rw [move,ite_eq_left h.1]
  have l: (B) (d.argument c z)=c p ↔ d.argument c z=(B).symm (c p):=by
    constructor
    · intro a
      exact ((B).left_inv h.2.2).symm.trans (congrArg (B).symm a)
    · intro a
      rw [a,(B).right_inv (A.center _)]
  rw [l,argument,k,one_smul,coord,sub_eq_iff_eq_add,add_sub_cancel]
  exact ⟨fun e=>(B).symm.injOn h.1 h.2.1 e,congrArg (B).symm⟩

variable [T2Space X]
theorem diff {f g:S→X}{q:S}(h:ContinuousAt f q)(k:ContinuousAt g q)(e:f q≠g q):
    ∀ᶠz in 𝓝 q,f z≠g z:= (h.prodMk k).eventually (isClosed_diagonal.isOpen_compl.mem_nhds e)

theorem at_mark (w:X):∀ᶠz in 𝓝 (p,w),d.move c z=c p ↔ z.2=c z.1:=by
  by_cases n:w=c p
  · subst w
    filter_upwards [d.good c _ (A.center _),continuousAt_snd.eventually d.inside] with z h k
    exact d.at_center c h k
  have l:= (d.near c w).self_of_nhds
  have r:ContinuousAt (fun z:S×X=>c z.1) (p,w):=(c.continuous.comp continuous_fst).continuousAt
  filter_upwards [l.eventually_ne ((d.fixed c w).trans_ne n), diff continuousAt_snd r n] with z b j
  exact iff_of_false b j

theorem away (a:C(S,X))(e:a p∉U)(w:X):
    ∀ᶠz in 𝓝 (p,w),d.move c z=a z.1 ↔ z.2=a z.1:=by
  by_cases n:w=a p
  · subst w
    filter_upwards [continuousAt_snd.eventually (d.outside _ fun l=>e l.1)] with z k
    rw [d.zero c z k]
  have r:ContinuousAt (fun z:S×X=>a z.1) (p,w):=(a.continuous.comp continuous_fst).continuousAt
  filter_upwards [diff (d.near c w).self_of_nhds r ((d.fixed c w).trans_ne n),
    diff continuousAt_snd r n] with z b j
  exact iff_of_false b j
end DiskShift

theorem uniform [CompactSpace X]{Q:S×X→Prop}(q:∀w:X,∀ᶠz in 𝓝 (p,w),Q z):
    ∀ᶠs in 𝓝 p,∀w:X,Q (s,w):=by
  have a:=isCompact_univ.eventually_forall_of_forall_eventually (P:=fun s w=>Q (s,w)) (fun w _=>q w)
  exact a.mono fun _ t w=>t w (mem_univ _)
end SharpPeriods.PureMoving
