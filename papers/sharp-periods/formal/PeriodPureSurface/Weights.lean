module

public import PeriodPureSurface.Chart

@[expose] public section

/-! # A finite partition of unity subordinate to complex charts. -/

noncomputable section

open Set Function Filter Complex MeasureTheory
open scoped Classical Topology ContDiff
namespace SharpPeriods.PureSurface

variable {X J : Type} [TopologicalSpace X]

theorem locally_zero {u : Chart X} {f : X → ℝ} {z : ℂ} (hz : z∈u.source)
    (he : u z∉tsupport f) : f ∘ u =ᶠ[𝓝 z] 0 :=
  (u.continuousAt hz).eventually (notMem_tsupport_iff_eventuallyEq.mp he)

theorem local_all {c : J → Chart X} (h : Conformal c) {f : X → ℝ} {j : J}
    (k : tsupport f ⊆ (c j).target) (p : Local (c j) f) (i : J) : Local (c i) f := by
  intro z hz
  by_cases b : c i z∈(c j).target
  · exact (transition ⟨hz,b⟩ (h i j z ⟨hz,b⟩) p).1
  exact contDiffAt_const.congr_of_eventuallyEq (locally_zero hz (mt (k ·) b))

theorem bump [T2Space X] (u : Chart X) {x : X} (hx : x∈u.target) :
    ∃f : X → ℝ, tsupport f ⊆ u.target ∧ Local u f ∧ 0≤f ∧ f x=1 ∧ Continuous f := by
  let z := u.symm x
  obtain ⟨r,hr,k⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (show u.source ∈ 𝓝 z from u.open_source.mem_nhds (u.map_target hx))
  let b : ContDiffBump z := ⟨r/2,r,by positivity,by linarith⟩
  let f := u.target.indicator (b ∘ u.symm)
  have eq (y : X) (h : y∈u.target) : f =ᶠ[𝓝 y] b ∘ u.symm := by
    filter_upwards [u.open_target.mem_nhds h] with t ht
    exact indicator_of_mem ht _
  have e : support f ⊆ u '' Metric.closedBall z r := by
    intro y hy
    have h : y∈u.target := by by_contra a; exact hy (indicator_of_notMem a _)
    have q : u.symm y∈tsupport (b : ℂ → ℝ) :=
      subset_tsupport _ (fun p => hy ((eq y h).self_of_nhds.trans p))
    rw [b.tsupport_eq] at q
    exact ⟨_,q,u.right_inv h⟩
  have k' : tsupport f ⊆ u.target :=
    (closure_minimal e ((isCompact_closedBall _ _).image_of_continuousOn (u.continuousOn.mono k)).isClosed).trans
      (image_subset_iff.mpr fun _ h => u.map_source (k h))
  refine ⟨f,k',?_,?_,?_,?_⟩
  · intro w hw
    have hc : ContDiff ℝ 2 (b : ℂ → ℝ) := b.contDiff (n:=2)
    apply hc.contDiffAt.congr_of_eventuallyEq
    filter_upwards [u.open_source.mem_nhds hw] with t ht
    exact ((eq _ (u.map_source ht)).self_of_nhds).trans (congrArg b (u.left_inv ht))
  · intro y
    by_cases p : y∈u.target
    · rw [(eq y p).self_of_nhds]
      exact b.nonneg
    have a : f y=0 := indicator_of_notMem p _
    simp only [a,Pi.zero_apply,le_refl]
  · rw [(eq _ hx).self_of_nhds]
    exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  refine continuous_iff_continuousAt.mpr fun y => ?_
  by_cases p : y∈u.target
  · exact (b.continuous.continuousAt.comp (u.symm.continuousAt p)).congr_of_eventuallyEq (eq y p)
  exact continuousAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (mt (k' ·) p))


structure Partition [Fintype J] (c : J → Chart X) where
  w : J → X → ℝ
  cover : ∀x,∑i,w i x=1
  nonneg : ∀i x,0≤w i x
  supports : ∀i,tsupport (w i) ⊆ (c i).target
  local' : ∀i j,Local (c i) (w j)

theorem partition [T2Space X] [CompactSpace X] {c : J → Chart X} (a : Conformal c)
    (h : ∀x,∃i,x∈(c i).target) :
    ∃ (s : Finset X) (q : ↥s → J),Nonempty (Partition (c ∘ q)) := by
  choose i hi using h
  choose f hf hp hn eq hc using fun x => bump (c (i x)) (hi x)
  let u := fun x => {y | 0<f x y}
  have k (x : X) : x∈u x := by change 0<f x x; rw [eq]; norm_num
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover u (fun x => isOpen_lt continuous_const (hc x))
    (fun y _ => mem_iUnion_of_mem y (k y))
  let g (y : X) := ∑x : s,f x y
  have p (y : X) : 0<g y := by
    obtain ⟨x,hx,z⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact Finset.sum_pos' (fun x _ => hn x y) ⟨⟨x,hx⟩,Finset.mem_univ _,z⟩
  let q : s → J := fun j => i j
  let w : s → X → ℝ := fun x y => f x y / g y
  refine ⟨s,q,⟨w,fun x => ?_,fun j y => div_nonneg (hn j y) (p y).le,fun j => ?_,fun j l z hz => ?_⟩⟩
  · dsimp only [w]
    rw [←Finset.sum_div]; exact div_self (p x).ne'
  · refine (closure_mono (show support (w j) ⊆ support (f j) from ?_)).trans (hf j)
    intro x h' k'
    exact h' (by simp [w,k'])
  · have t (x : s) := local_all a (hf x) (hp x) (i j) z hz
    exact (t l).div (ContDiffAt.sum fun x (_ : x∈Finset.univ) => t x) (p _).ne'

namespace Partition
variable [Fintype J] {c : J → Chart X} (r : Partition c)

theorem pos (x : X) : ∃i,0<r.w i x ∧ x∈(c i).target := by
  have h : ∃i,0<r.w i x := by
    by_contra! b
    have := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => b i)
    rw [r.cover] at this
    exact not_le_of_gt zero_lt_one this
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi,r.supports i (subset_tsupport _ hi.ne')⟩

abbrev at' (i j : J) := r.w j ∘ c i
abbrev own (i : J) := cut (c i) (r.w i)

theorem value (i j : J) {z : ℂ} (p : z∈domain (c i) (c j)) :
    r.at' i j z = r.own j (trans (c i) (c j) z) :=
  (congrArg (r.w j) (same p).symm).trans (cut_near _ _ (next p)).self_of_nhds.symm

theorem own_compact [CompactSpace X] (i : J) :
    HasCompactSupport (r.own i) ∧ tsupport (r.own i) ⊆ (c i).source :=
  cut_support _ _ (isClosed_tsupport _).isCompact (r.supports i)

theorem smooth [CompactSpace X] (i : J) : ContDiff ℝ 2 (r.own i) :=
  cut_smooth (r.local' i i) (r.own_compact i).2

end Partition
end SharpPeriods.PureSurface
