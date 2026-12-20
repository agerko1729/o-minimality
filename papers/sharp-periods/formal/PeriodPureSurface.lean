module

public import PeriodPureSurface.Exchange

@[expose] public section

/-! # Stokes' theorem on compact complex curves. -/

noncomputable section

open Set Function Filter Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureSurface

variable {X J : Type} [TopologicalSpace X]

namespace Partition
variable [Fintype J] {c : J → Chart X} (r : Partition c) (a : Form c)

theorem left_sum (i : J) (z : ℂ) : ∑j,r.left a i j z=0 := by
  by_cases h : z∈(c i).source
  · have e : (fun z => ∑j,r.at' i j z) = fun _ => (1:ℝ) := funext fun _ => r.cover _
    have b : ∑j,fderiv ℝ (r.at' i j) z=0 := by
      rw [←fderiv_fun_sum (fun j _ => (r.local' i j z h).differentiableAt (by norm_num)),e]
      simp
    simp only [left,←Finset.mul_sum,exterior,wedge,Finset.sum_sub_distrib,←Finset.sum_mul,
      ←sum_apply,b,zero_apply,zero_mul,sub_self,mul_zero]
  have e : r.own i z=0 := indicator_of_notMem h _
  simp only [left,e,zero_mul,Finset.sum_const_zero]

theorem right_sum (i : J) (z : ℂ) : ∑j,r.right a i j z=exterior (r.own i) (a.a i) z := by
  simp only [right,←Finset.sum_mul,at',comp_apply,r.cover,one_mul]

variable [CompactSpace X]

theorem boundary (hc : Conformal c) : ∑i,∫z,exterior (r.own i) (a.a i) z=0 := by
  have e (i) : (∫z,exterior (r.own i) (a.a i) z)=∑j,∫z,r.left a j i z := by
    simp only [←r.right_sum a i,integral_finsetSum _ (fun j _ => (r.integ a i j).2),←r.exchange a _ _ hc]
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [←integral_finsetSum _ (fun j _ => (r.integ a i j).1)]
  simp only [left_sum,integral_zero]

def density (i : J) (z : ℂ) := r.own i z * curl (a.a i) z

theorem equation (i : J) : Continuous (r.density a i) ∧ Integrable (r.density a i) ∧
    (∫z,r.density a i z)+(∫z,exterior (r.own i) (a.a i) z)=0 :=
  by_parts ((r.smooth i).of_le (by norm_num)) (r.own_compact i).1
    (fun z hz => a.smooth i z ((r.own_compact i).2 hz))

theorem stokes (hc : Conformal c) : ∑i,∫z,r.density a i z=0 := by
  conv_lhs => rw [←add_zero (∑i,∫z,r.density a i z),←r.boundary a hc,←Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ => (r.equation a i).2.2

include r in
theorem obstruction (hc : Conformal c) (h : ∀i z,z∈(c i).source → 0≤curl (a.a i) z) (x : X) :
    ∃i, x∈(c i).target ∧ curl (a.a i) ((c i).symm x)=0 := by
  have non (i) : 0≤r.density a i := by
    intro z
    by_cases e : z∈(c i).source
    · change 0≤ r.own i z*curl (a.a i) z
      rw [own,(cut_near _ _ e).self_of_nhds]
      exact mul_nonneg (r.nonneg _ _) (h i z e)
    have t : r.own i z=0 := indicator_of_notMem e _
    simp [density,t]
  have van (i) (z) : r.density a i z=0 := by
    by_contra p
    have q := integral_pos_of_integrable_nonneg_nonzero (r.equation a i).1 (r.equation a i).2.1 (non i) p
    have a' := Finset.sum_pos' (s:=Finset.univ) (fun i _ => integral_nonneg (μ:=volume) (non i))
      ⟨i,Finset.mem_univ _,q⟩
    rw [r.stokes a hc] at a'
    exact lt_irrefl _ a'
  obtain ⟨i,hi,hx⟩ := r.pos x
  have e := van i ((c i).symm x)
  rw [density,own,(cut_near _ _ ((c i).map_target hx)).self_of_nhds,comp_apply,(c i).right_inv hx] at e
  exact ⟨i,hx,(mul_eq_zero.mp e).resolve_left hi.ne'⟩

end Partition

def Form.reindex {L : Type} {c : J → Chart X} (a : Form c) (q : L → J) : Form (c ∘ q) where
  a i := a.a (q i)
  smooth i := a.smooth (q i)
  change i j := a.change (q i) (q j)

theorem obstruction [CompactSpace X] [T2Space X] (c : J → Chart X) (hc : Conformal c)
    (cov : ∀x,∃i,x∈(c i).target) (a : Form c)
    (h : ∀i z,z∈(c i).source → 0≤curl (a.a i) z) (x : X) :
    ∃i,x∈(c i).target ∧ curl (a.a i) ((c i).symm x)=0 := by
  obtain ⟨s,q,⟨r⟩⟩ := partition hc cov
  obtain ⟨i,t,v⟩ := r.obstruction (a.reindex q) (fun i j => hc (q i) (q j)) (fun i => h (q i)) x
  exact ⟨q i,t,v⟩

structure Claims : Prop where
  partition : ∀ {X J : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (c : J → Chart X),
    Conformal c → (∀x,∃i,x∈(c i).target) → ∃ (s : Finset X) (q : ↥s → J),Nonempty (Partition (c ∘ q))
  stokes : ∀ {X J : Type} [TopologicalSpace X] [CompactSpace X] [Fintype J]
    (c : J → Chart X) (r : Partition c) (a : Form c),
    Conformal c → ∑i,∫z,r.density a i z=0
  obstruction : ∀ {X J : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (c : J → Chart X),
    Conformal c → (∀x,∃i,x∈(c i).target) → ∀a : Form c,
    (∀i z,z∈(c i).source → 0≤curl (a.a i) z) → ∀x,∃i,x∈(c i).target ∧ curl (a.a i) ((c i).symm x)=0

theorem verified : Claims where
  partition _ := partition
  stokes _ r a := r.stokes a
  obstruction := obstruction

end SharpPeriods.PureSurface
