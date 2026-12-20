module

public import PeriodPureIndex.Local

@[expose] public section

/-! # A continuous ratio with a prescribed nearby zero and pole -/

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureIndex
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {f:Raw X 1} {a b:X→ℂ} {A:Atlas X} {M:Finset X}


open Disk (unitPeriod unitPeriod_ne_zero)
open RelativeBetti (lattice)

variable {l n:ℤ} {p q:X→ℤ}

theorem size (d:Small A x):y∈d.toDisk.full ↔ y∈(A.chart x).target ∧ ‖coord A x y‖<d.r:=by
  rw [Disk.full,d.agree,disk_target,d.pivot,mem_inter_iff,mem_preimage,Metric.mem_ball,dist_eq_norm]
  rfl

structure Cut (A:Atlas X)(x:X) where
  d:Small A x
  φ:C(X,ℝ)
  bound:∀z,φ z∈Icc 0 1
  inside:∀z∈d.toDisk.full,φ z=1
  outside:∀z∉(A.chart x).target,∀ᶠw in 𝓝 z,φ w=0

theorem cut [NormalSpace X][RegularSpace X](A:Atlas X)(x:X):Nonempty (Cut A x):=by
  obtain ⟨V,v,p,r⟩:=exists_mem_nhds_isClosed_subset ((A.chart x).open_target.mem_nhds (A.center x))
  obtain ⟨U,u,j,k⟩:=exists_mem_nhds_isClosed_subset (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr v))
  obtain ⟨f,b,c,q⟩:=exists_continuous_zero_one_of_isClosed (s:=(interior V)ᶜ) isOpen_interior.isClosed_compl j
    (Set.disjoint_left.mpr fun _ a t=>a (k t))
  obtain ⟨d,h⟩:=small A x u
  refine ⟨⟨d,f,q,fun z t=>c (h t),fun z t=>?_⟩⟩
  filter_upwards [p.isOpen_compl.mem_nhds (show z∉V from fun e=>t (r e))] with w l
  exact b fun e=>l (interior_subset e)

variable (c:Cut A x)
def ratio (y z:X):ℂ:=1 - c.φ z • coord A x y / coord A x z

theorem expression (y:X){z:X}(h:z∈c.d.toDisk.full)(k:z≠x):
    ratio c y z=(coord A x z-coord A x y)/coord A x z:=by
  rw [ratio,c.inside _ h,one_smul,sub_div,div_self (coord_ne ((size _).mp h).1 k)]

theorem ordinary (h:y∈c.d.toDisk.full){z:X}(e:z≠x)(f:z≠y):Unit (ratio c y) z:=by
  by_cases r:z∈(A.chart x).target
  · have n:=coord_ne r e
    have k:ContinuousAt (fun w=>c.φ w • coord A x y) z:=c.φ.continuous.continuousAt.smul continuousAt_const
    refine ⟨continuousAt_const.sub (k.div (continuous_coord r) n),fun t=>?_⟩
    have i:c.φ z • coord A x y=coord A x z:=by
      have q:=sub_eq_zero.mp t
      exact (div_eq_one_iff_eq n).mp q.symm
    have l:z∈c.d.toDisk.full:=by
      refine (size _).mpr ⟨r,lt_of_le_of_lt ?_ ((size _).mp h).2⟩
      rw [←i,norm_smul,Real.norm_eq_abs,abs_of_nonneg (c.bound z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (c.bound z).2
    rw [c.inside z l,one_smul] at i
    exact f ((A.chart x).symm.injOn r ((size _).mp h).1 (sub_left_inj.mp i.symm))
  apply Unit.congr (a:=1) ⟨continuousAt_const,one_ne_zero⟩
  filter_upwards [c.outside z r] with w e'
  simp only [ratio,e',zero_smul,zero_div,sub_zero,Pi.one_apply]

end SharpPeriods.PureIndex
end

noncomputable section
open Set Function Filter CategoryTheory Complex
open scoped Classical Topology
namespace SharpPeriods.PureIndex
open PureMarks PureMeridian PureSurface PureCup PureDisk PureGerms Cycles.Chains Cycles.Transport
open PureLogarithm (coord)
variable {X:TopCat.{0}} {x y:X} {f:Raw X 1} {a b:X→ℂ} {A:Atlas X} {M:Finset X}


open Disk (unitPeriod unitPeriod_ne_zero)
open RelativeBetti (lattice)

variable {l n:ℤ} {p q:X→ℤ}

abbrev point (x:X):X→ℤ:=fun y=>if y=x then 1 else 0
def Can (A:Atlas X)(x y:X):=Achieves A (point y-point x)
theorem Can.refl (A:Atlas X)(x:X):Can A x x:=by rw [Can,sub_self];exact achieves A
theorem Can.symm (k:Can A x y):Can A y x:=by
  simpa only [Can,neg_one_smul,neg_sub] using Achieves.scale k (-1)
theorem Can.trans {z:X}(k:Can A x y)(l:Can A y z):Can A x z:=by
  simpa only [Can,sub_add_sub_cancel] using Achieves.add l k

variable [T1Space X]
theorem move (c:Cut A x)(h:y∈c.d.toDisk.full):Can A x y:=by
  by_cases e:y=x
  · subst y;exact Can.refl A x
  refine ⟨ratio c y,fun z=>?_⟩
  by_cases f:z=x
  · subst z
    rw [Pi.sub_apply,point,point,ite_eq_right (Ne.symm e),ite_eq_left rfl,zero_sub]
    let b:=fun w=>coord A x w-coord A x y
    refine ⟨b,?_⟩
    filter_upwards [c.d.c.open_target.mem_nhds c.d.mem,eventually_ne_nhds (Ne.symm e)] with w k l
    have r:=((size c.d).mp k).1
    refine ⟨⟨(continuous_coord r).sub continuousAt_const,sub_ne_zero.mpr fun s=>?_⟩,fun t=>?_⟩
    · exact l ((A.chart x).symm.injOn r ((size _).mp h).1 (sub_left_inj.mp s))
    rw [expression c y k t,zpow_neg_one,div_eq_inv_mul]
  by_cases t:z=y
  · subst z
    rw [Pi.sub_apply,point,point,ite_eq_left rfl,ite_eq_right e,sub_zero]
    have i:Has A (coord A x) y 0:=by
      apply Has.zero
      filter_upwards [(A.chart x).open_target.mem_nhds ((size _).mp h).1,eventually_ne_nhds e] with w r s
      exact ⟨continuous_coord r,coord_ne r s⟩
    have j:=(translate ((size c.d).mp h).1).mul (i.pow (-1))
    rw [zero_mul,add_zero] at j
    refine j.congr ?_
    filter_upwards [c.d.c.open_target.mem_nhds h,eventually_ne_nhds e] with w k l _
    change ratio c y w= (coord A x w-coord A x y)*coord A x w^(-1:ℤ)
    rw [expression c y k l,zpow_neg_one,div_eq_mul_inv]
  rw [Pi.sub_apply,point,point,ite_eq_right t,ite_eq_right f,sub_zero]
  apply Has.zero
  filter_upwards [eventually_ne_nhds f,eventually_ne_nhds t] with w r s
  exact ordinary c h r s

end SharpPeriods.PureIndex
