module

public import Speissegger.Recovery.SphereVisit

@[expose] public section

/-!
# Relatively open chart disks with preconnected frontier

At any prescribed outer tolerance there is a uniform inner
radius on the compact sphere. Each small metric ball can thus
be enclosed by a definable disk that stays near the ball.
-/

noncomputable section
open Set Filter Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin

namespace Speissegger.Sphere.Itinerary

set_option autoImplicit false

variable {n : Space} {z : Plane} {r : ℝ} {L : Set Atom}

def disk (n : Space) (z : Plane) (r : ℝ) := paint n '' Metric.ball z r

theorem paint_continuous (n : Space) : Continuous (paint n) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (analytic_reflect analyticAt_const (analytic_embed analyticAt_id)).continuousAt

theorem paint_injective (hn : n ∈ globe) : Function.Injective (paint n) :=
  (show Function.LeftInverse (read n) (paint n) from read_paint hn).injective

theorem disk_globe (hn : n ∈ globe) : disk n z r ⊆ globe := by
  rintro _ ⟨p,_,rfl⟩
  exact (paint_visible hn p).1

theorem disk_definable (n : Space) (z : Plane) (r : ℝ) : Definable L (disk n z r) :=
  ((paint_definable (DefMap.const n) DefMap.var).restrict
    (Speissegger.Itinerary.plane_ball z r) (subset_univ _)).image

theorem disk_open (hn : n ∈ globe) : IsClosed (globe \ disk n z r) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  by_cases hg : p ∈ globe
  · obtain ⟨u,hu,rfl⟩ := (show p ∈ disk n z r by by_contra h; exact hp ⟨hg,h⟩)
    have hv := paint_visible hn u
    have ha : read n (paint n u) ∈ Metric.ball z r := by rwa [read_paint hn]
    have h₁ := (read_continuousAt hn hv) (Metric.isOpen_ball.mem_nhds ha)
    have h₂ : ({pole n}ᶜ : Set Space) ∈ 𝓝 (paint n u) := isOpen_compl_singleton.mem_nhds hv.2
    filter_upwards [h₁,h₂] with w h₁ h₂
    rintro ⟨hw,hne⟩
    exact hne ⟨read n w,h₁,paint_read hn ⟨hw,h₂⟩⟩
  exact mem_of_superset (globe_compact.isClosed.isOpen_compl.mem_nhds hg)
    (fun _ h h' => h h'.1)

theorem disk_border (hn : n ∈ globe) (hr : 0 < r) :
    border (disk n z r) = paint n '' Metric.sphere z r := by
  let K := paint n '' Metric.closedBall z r
  have hk : IsClosed K := ((isCompact_closedBall z r).image (paint_continuous n)).isClosed
  have he : globe ∩ disk n z r = disk n z r := inter_eq_right.mpr (disk_globe hn)
  rw [border,he]
  ext p
  constructor
  · rintro ⟨hp,hn'⟩
    have hsub : disk n z r ⊆ K := image_mono Metric.ball_subset_closedBall
    obtain ⟨q,hq,rfl⟩ := closure_minimal hsub hk hp
    refine ⟨q,?_,rfl⟩
    exact le_antisymm hq (le_of_not_gt (fun h => hn' ⟨q,h,rfl⟩))
  rintro ⟨q,hq,rfl⟩
  have hcl : q ∈ closure (Metric.ball z r) := by
    rw [closure_ball z hr.ne']
    exact Metric.sphere_subset_closedBall hq
  refine ⟨(paint_continuous n).continuousAt.continuousWithinAt.mem_closure hcl
    (fun _ h => mem_image_of_mem _ h),?_⟩
  rintro ⟨q',hq',heq⟩
  have := paint_injective hn heq
  subst q'
  exact (show dist q z = r from hq).not_lt hq'

theorem disk_preconnected (hn : n ∈ globe) (hr : 0 < r) : IsPreconnected (border (disk n z r)) := by
  rw [disk_border hn hr]
  have h := Speissegger.Itinerary.plane_boundary z hr
  rw [frontier_ball z hr.ne'] at h
  exact h.image _ (paint_continuous n).continuousOn

structure Encloses (L : Set Atom) (D : Set Space) (p : Space) (r ρ : ℝ) : Prop where
  known : Definable L D
  openRel : IsClosed (globe \ D)
  borderConn : IsPreconnected (border D)
  inner : Metric.ball p r ∩ globe ⊆ D
  outer : D ⊆ Metric.ball p ρ

theorem disk_basis {p : Space} {ρ : ℝ} (hp : p ∈ globe) (hρ : 0 < ρ) :
    ∃ r > (0:ℝ), ∃ D, Encloses L D p r ρ := by
  obtain ⟨n,hn,hp'⟩ := exists_visible hp
  let z := read n p
  have he : paint n z = p := paint_read hn hp'
  have hh : paint n ⁻¹' Metric.ball p ρ ∈ 𝓝 z :=
    (paint_continuous n).continuousAt (by rw [he]; exact Metric.ball_mem_nhds _ hρ)
  obtain ⟨s,hs,hsub⟩ := Metric.mem_nhds_iff.mp hh
  let D := disk n z s
  have hm : p ∈ D := ⟨z,Metric.mem_ball_self hs,he⟩
  have hc : IsClosed (globe \ D) := disk_open hn
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (hc.isOpen_compl.mem_nhds (show p ∉ globe \ D from fun h => h.2 hm))
  refine ⟨r,hr,D,disk_definable n z s,hc,disk_preconnected hn hs,?_,image_subset_iff.mpr hsub⟩
  exact fun _ h => by by_contra hn'; exact hr' h.1 ⟨h.2,hn'⟩

theorem Encloses.move {D : Set Space} {p q : Space} {s r ρ μ : ℝ} (h : Encloses L D p r ρ)
    (h₁ : s + dist q p ≤ r) (h₂ : ρ + dist p q ≤ μ) : Encloses L D q s μ := by
  refine ⟨h.known,h.openRel,h.borderConn,fun w hw => h.inner ⟨?_,hw.2⟩,fun w hw => ?_⟩
  · exact lt_of_le_of_lt (dist_triangle w q p) ((add_lt_add_left hw.1 _).trans_le h₁)
  exact lt_of_le_of_lt (dist_triangle w p q) ((add_lt_add_left (h.outer hw) _).trans_le h₂)

theorem sphere_basis {ρ : ℝ} (hρ : 0 < ρ) : ∃ r > (0:ℝ), ∀ p ∈ globe, ∃ D, Encloses L D p r ρ := by
  have he : ∀ᶠ r : ℝ in 𝓝 0, ∀ p ∈ globe, ∃ D, Encloses L D p r ρ := by
    apply globe_compact.eventually_forall_of_forall_eventually
    intro p hp
    obtain ⟨s,hs,D,hD⟩ := disk_basis (L := L) hp (half_pos hρ)
    let t := min s ρ / 3
    have ht : 0 < t := div_pos (lt_min hs hρ) (by norm_num)
    filter_upwards [Metric.ball_mem_nhds ((0:ℝ),p) ht] with q hq
    have h₁ : q.1 < t := by
      have h : dist q.1 0 < t := (max_lt_iff.mp hq).1
      rw [Real.dist_eq,sub_zero,abs_lt] at h
      exact h.2
    have h₂ : dist q.2 p < t := (max_lt_iff.mp hq).2
    have hl : 3*t ≤ s := by dsimp [t]; linarith [min_le_left s ρ]
    have hr : 3*t ≤ ρ := by dsimp [t]; linarith [min_le_right s ρ]
    exact ⟨D,hD.move (by linarith) (by rw [dist_comm]; linarith)⟩
  obtain ⟨r,hpos,h⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨r,hpos,h⟩

theorem uniform_basis {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > (0:ℝ), r ≤ ρ ∧ ∀ p : Space, ∃ D, Encloses L D p r ρ := by
  obtain ⟨s,hs,h⟩ := sphere_basis (L := L) (half_pos hρ)
  let r := min s ρ / 3
  have hr : 0 < r := div_pos (lt_min hs hρ) (by norm_num)
  have hl : 3*r ≤ s := by dsimp [r]; linarith [min_le_left s ρ]
  have hu : 3*r ≤ ρ := by dsimp [r]; linarith [min_le_right s ρ]
  refine ⟨r,hr,by linarith,fun p => ?_⟩
  by_cases hn : (Metric.ball p r ∩ globe).Nonempty
  · obtain ⟨q,hq,hg⟩ := hn
    change dist q p < r at hq
    obtain ⟨D,hD⟩ := h q hg
    exact ⟨D,hD.move (by rw [dist_comm]; linarith) (by linarith)⟩
  refine ⟨∅,Definable.empty,?_,?_,fun _ hx => (hn ⟨_,hx⟩).elim,empty_subset _⟩
  · simpa only [sdiff_empty] using globe_compact.isClosed
  simp [border,isPreconnected_empty]

end Speissegger.Sphere.Itinerary
