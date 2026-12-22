module

public import Speissegger.Correspondence.Unique
public import Speissegger.Intrinsic.Agreement
public import Speissegger.Intrinsic.Chart
public import Speissegger.COne.Unique

/-! # First exit and regular endpoint limits for a differentiable spherical field -/

@[expose] public section
noncomputable section
open Set Filter Function Topology Dulac Hilbert16 Hilbert16.Interior.Bridge DulacOmin
namespace Speissegger.Sphere


variable {X Y : Space → Space} {H J D : Set Space} {x y z : Space}

/-- The radial extension is continuously differentiable at surface points of the domain. -/
def SmoothWithin (D : Set Space) (X : Space → Space) : Prop :=
  ∀ p ∈ globe, p ∈ D → ContDiffAt ℝ 1 (X ∘ radial) p

theorem SmoothWithin.of_charts
    (hc : ∀ n ∈ globe, ∀ z, paint n z ∈ D → ContDiffAt ℝ 1 (X ∘ paint n) z) :
    SmoothWithin D X := by
  intro p hp hd
  obtain ⟨n,hn,hpn⟩ := exists_visible hp
  have hb : AnalyticAt ℝ (fun q : Space => read n (radial q)) p :=
    (analytic_read hn hpn).comp_of_eq (analytic_radial hp) (radial_eq hp)
  have hh := hc n hn (read n (radial p)) (by simpa only [radial_eq hp,paint_read hn hpn] using hd)
  refine (hh.comp p hb.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [radial_visible hpn] with t ht
  exact congrArg X (paint_read hn ht).symm

lemma radial_agrees (X : Space → Space) : EqOn X (X ∘ radial) globe :=
  fun _ hp => congrArg X (radial_eq hp).symm

lemma Travel.agree (h : Travel X H x y) (he : EqOn X Y globe) : Travel Y H x y := by
  obtain ⟨t,γ,h,hx,hy⟩ := h
  exact ⟨t,γ,h.agree he,hx,hy⟩

theorem Passage.smooth_travel (h : Passage X H x y) (hr : SmoothWithin D X)
    (hx : x ∈ D) (hy : y ∈ D) : Travel X H x y := by
  have he := radial_agrees X
  exact ((h.congr he).travel (hr _ h.1 hx).continuousAt (hr _ h.2.1 hy).continuousAt).agree he.symm

lemma Segment.solution {γ : ℝ → Space} {s t : ℝ} (h : Segment X H γ s t)
    (hr : SmoothWithin D X) (hH : H ⊆ D) (hx : γ s ∈ D) (hy : γ t ∈ D) :
    ∀ r ∈ Icc s t, COne.Solution (X ∘ radial) γ r := by
  intro r hh
  refine ⟨(h.agree (radial_agrees X)).deriv _ hh,hr _ (h.surface hh) ?_⟩
  rcases hh.1.eq_or_lt with he | h₁
  · rwa [← he]
  rcases hh.2.eq_or_lt with he | h₂
  · rwa [he]
  exact hH (h.inside r ⟨h₁,h₂⟩)

theorem Passage.smooth_unique (h : Passage X H x y) (g : Passage X J x z)
    (hr : SmoothWithin D X) (hH : H ⊆ D) (hJ : J ⊆ D) (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D)
    (hy' : y ∉ J) (hz' : z ∉ H) : y = z := by
  obtain ⟨s,γ,h,h₀,h₁⟩ := h.smooth_travel hr hx hy
  obtain ⟨t,η,g,g₀,g₁⟩ := g.smooth_travel hr hx hz
  have hg := h.solution hr hH (h₀.symm ▸ hx) (h₁.symm ▸ hy)
  have he := g.solution hr hJ (g₀.symm ▸ hx) (g₁.symm ▸ hz)
  have heq (r : ℝ) (h₀' : 0 ≤ r) (hs : r ≤ s) (ht : r ≤ t) : γ r = η r :=
    COne.Solution.unique (fun _ h => hg _ (Icc_subset_Icc_right hs h))
      (fun _ h => he _ (Icc_subset_Icc_right ht h)) (h₀.trans g₀.symm) (right_mem_Icc.mpr h₀')
  rcases lt_trichotomy s t with hh | rfl | hh
  · rw [← h₁,heq s h.lt.le le_rfl hh.le] at hy'
    exact (hy' (g.inside _ ⟨h.lt,hh⟩)).elim
  · exact h₁.symm.trans ((heq _ h.lt.le le_rfl le_rfl).trans g₁)
  rw [← g₁,← heq t g.lt.le hh.le le_rfl] at hz'
  exact (hz' (h.inside _ ⟨g.lt,hh⟩)).elim

end Speissegger.Sphere
