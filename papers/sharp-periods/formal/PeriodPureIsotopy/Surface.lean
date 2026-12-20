module

public import PeriodPureIsotopy.Plane

@[expose] public section

/-! # An invertible displacement inside a single coordinate disk -/

noncomputable section
open Set Function Filter CategoryTheory Metric
open scoped Classical Topology
namespace SharpPeriods.PureIsotopy
open PureMoving (Labels uniform freeze)
open PureDisk (Atlas)
variable {X:TopCat.{0}} {S:Type} [TopologicalSpace S] {p:S}

variable {A:Atlas X}{x:X}{U:Set X}
local notation "B" => A.chart x
local notation "a" => OpenPartialHomeomorph.symm (A.chart x) x

structure Disk (A:Atlas X)(x:X)(U:Set X) where
  r:ℝ
  pos:0<r
  inside:closedBall ((A.chart x).symm x) r⊆(A.chart x).source
  relative:MapsTo (A.chart x) (closedBall ((A.chart x).symm x) r) U

theorem disk (A:Atlas X){x:X}{U:Set X}(p:U∈𝓝 x):Nonempty (Disk A x U):=by
  let f:=A.chart x
  have k:=f.map_target (A.center x)
  have l:U∈𝓝 (f (f.symm x)):=by rwa [f.right_inv (A.center x)]
  obtain ⟨r,h,t⟩:=Metric.mem_nhds_iff.mp (inter_mem (f.open_source.mem_nhds k) ((f.continuousAt k).eventually l))
  have m:= (closedBall_subset_ball (half_lt_self h)).trans t
  exact ⟨⟨r/2,half_pos h,fun _ j=>(m j).1,fun _ j=>(m j).2⟩⟩

namespace Disk
variable (d:Disk A x U){v:ℂ}
abbrev support := B '' closedBall a d.r

theorem closed [T2Space X]:IsClosed d.support :=
  ((isCompact_closedBall _ _).image_of_continuousOn ((B).continuousOn.mono d.inside)).isClosed
theorem target:d.support⊆(B).target :=image_subset_iff.mpr fun _ h=>(B).map_source (d.inside h)
theorem subset:d.support⊆U:=image_subset_iff.mpr d.relative

def map (v:ℂ)(w:X):=if w∈(B).target then B (slide a d.r v ((B).symm w)) else w

theorem unchanged {w:X}(k:w∉d.support):d.map v w=w:=by
  unfold map
  split_ifs with t
  · rw [outside (fun p=>k ⟨_,p,(B).right_inv t⟩),(B).right_inv t]
  rfl

theorem initial (w:X):d.map 0 w=w:=by
  unfold map
  split_ifs with t
  · rw [slide,smul_zero,add_zero,(B).right_inv t]
  rfl

variable (p':‖v‖≤1/2)
include p'
theorem source {w:X}(h:w∈(B).target):slide a d.r v ((B).symm w)∈(B).source:=
  (keeps p' d.inside _).mpr ((B).map_target h)

theorem preserve (w:X):d.map v w∈(B).target ↔w∈(B).target:=by
  unfold map
  split_ifs with t
  · exact iff_of_true ((B).map_source (d.source p' t)) t
  exact Iff.rfl

theorem bij:Bijective (d.map v):=by
  constructor
  · intro y z h
    have j:y∈(B).target↔z∈(B).target:=by rw [←d.preserve p' y,←d.preserve p' z,h]
    by_cases k:y∈(B).target
    · have l:=j.mp k
      rw [map,map,ite_eq_left k,ite_eq_left l] at h
      exact (B).symm.injOn k l ((bijective a d.r p').1 ((B).injOn (d.source p' k) (d.source p' l) h))
    rwa [map,map,ite_eq_right k,ite_eq_right (mt j.mpr k)] at h
  intro y
  by_cases k:y∈(B).target
  · obtain ⟨z,t⟩:=(bijective a d.r p').2 ((B).symm y)
    have j:z∈(B).source:=(keeps p' d.inside _).mp (t.symm ▸ (B).map_target k)
    refine ⟨B z,?_⟩
    rw [map,ite_eq_left ((B).map_source j),(B).left_inv j,t,(B).right_inv k]
  exact ⟨y,d.unchanged fun l=>k (d.target l)⟩
end Disk
end SharpPeriods.PureIsotopy
end

noncomputable section
open Set Function Filter CategoryTheory Metric
open scoped Classical Topology
namespace SharpPeriods.PureIsotopy
open PureMoving (Labels uniform freeze)
open PureDisk (Atlas)
variable {X:TopCat.{0}} {S:Type} [TopologicalSpace S] {p:S}

variable {A:Atlas X}{x:X}{U:Set X}
local notation "B" => A.chart x
local notation "a" => OpenPartialHomeomorph.symm (A.chart x) x

namespace Disk
variable (d:Disk A x U)
theorem continuous [T2Space X]{v:ℂ}(t:‖v‖≤1/2)(w:X):
    ContinuousAt (fun z:ℂ×X=>d.map z.1 z.2) (v,w):=by
  by_cases k:w∈(B).target
  · have g:Continuous (fun z:ℂ × ℂ=>slide a d.r z.1 z.2):=by unfold slide cut;fun_prop
    have h:ContinuousAt (fun z:ℂ×X=>(z.1,(B).symm z.2)) (v,w):=
      continuousAt_fst.prodMk (((B).symm.continuousAt k).comp_of_eq continuousAt_snd rfl)
    apply (((B).continuousAt (d.source t k)).comp_of_eq (g.continuousAt.comp h) rfl).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually ((B).open_target.mem_nhds k)] with z r
    exact ite_eq_left r
  apply continuousAt_snd.congr_of_eventuallyEq
  filter_upwards [continuousAt_snd.eventually (d.closed.isOpen_compl.mem_nhds (show w∉d.support from fun l=>k (d.target l)))] with z r
  exact d.unchanged r

def vector (y:X):=d.r⁻¹ • ((B).symm y-a)
theorem zero:d.vector x=0:=by simp [vector]
theorem center {y:X}(k:y∈(B).target):d.map (d.vector y) x=y:=by
  rw [map,ite_eq_left (A.center _),slide,cut,dist_self,sub_zero,max_eq_left d.pos.le,
    vector,smul_smul,mul_inv_cancel₀ d.pos.ne',one_smul,add_sub_cancel,(B).right_inv k]

theorem vector_cont {y:X}(k:y∈(B).target):ContinuousAt d.vector y:=
  (continuousAt_const (y:=d.r⁻¹)).smul (((B).symm.continuousAt k).sub continuousAt_const)

theorem moves [T2Space X](b:C(S,X))(s:b p=x):∃g:S×X→X,(∀w,g (p,w)=w)∧
    ∀ᶠt in 𝓝 p,(∀w,ContinuousAt g (t,w))∧Bijective (fun w=>g (t,w))∧g (t,x)=b t∧∀w∉d.support,g (t,w)=w:=by
  let f:S→ℂ:=d.vector ∘ b
  have q:b p∈(B).target:=by rw [s];exact A.center x
  have r:ContinuousAt f p:=(d.vector_cont q).comp b.continuous.continuousAt
  have k:f p=0:=by rw [show f p=d.vector (b p) from rfl,s,d.zero]
  refine ⟨fun z=>d.map (f z.1) z.2,fun w=>by change d.map (f p) w=w;rw [k,d.initial],?_⟩
  filter_upwards [b.continuous.continuousAt.eventually ((B).open_target.mem_nhds q),
    r.norm.eventually_lt_const (show ‖f p‖<1/2 by rw [k,norm_zero];norm_num)] with t v j
  refine ⟨fun w=>?_,d.bij j.le,d.center v,fun _ m=>d.unchanged m⟩
  have h:ContinuousAt (fun z:S×X=>(f z.1,z.2)) (t,w):=
    (((d.vector_cont v).comp b.continuous.continuousAt).comp_of_eq continuousAt_fst rfl).prodMk continuousAt_snd
  exact (d.continuous j.le w).comp_of_eq h rfl
end Disk
end SharpPeriods.PureIsotopy
