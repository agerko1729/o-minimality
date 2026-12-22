module

public import Speissegger.Analytic.Unique
public import Speissegger.Frechet.Interval

@[expose] public section

/-! # Recovering a monotone trajectory by its coordinate -/

noncomputable section
open Set Dulac Hilbert16 DulacOmin DulacOmin.Returns
namespace Speissegger.Frechet
open Geometry

variable {X : Plane → Plane} {H O : Set Plane} {s t : ℝ} {γ : ℝ → Plane} {i : Bool}
  {x y z : Plane}

def Axis (X : Plane → Plane) (i : Bool) (γ : ℝ → Plane) (s t : ℝ) : Prop :=
  ∀ u ∈ Icc s t, axis i (X (γ u)) ≠ 0

theorem Axis.inj (hi : Axis X i γ s t) (h : ∀ q ∈ Icc s t, HasDerivAt γ (X (γ q)) q) :
    InjOn (axis i ∘ γ) (Icc s t) := by
  have hn {a b} (ha : a ∈ Icc s t) (hb : b ∈ Icc s t) (hab : a < b) :
      axis i (γ a) ≠ axis i (γ b) := by
    intro he
    have hv (u) (hu : u ∈ Icc a b) :=
      (axis i).hasFDerivAt.comp_hasDerivAt u (h _ (Icc_subset_Icc ha.1 hb.2 hu))
    obtain ⟨r,hr,hz⟩ := exists_hasDerivAt_eq_zero hab
      (fun u h => (hv u h).continuousAt.continuousWithinAt) he
      (fun u h => hv u (Ioo_subset_Icc_self h))
    exact hi _ (Icc_subset_Icc ha.1 hb.2 (Ioo_subset_Icc_self hr)) hz
  intro a ha b hb he
  rcases lt_trichotomy a b with hab | heq | hba
  · exact (hn ha hb hab he).elim
  · exact heq
  exact (hn hb ha hba he.symm).elim

def Ray (X : Plane → Plane) (H : Set Plane) (i : Bool) (x y : Plane) :=
  ∃ t γ, Segment X H γ 0 t ∧ Axis X i γ 0 t ∧ γ 0 = x ∧ γ t = y

theorem ray_iff : Ray X H i x y ↔
    Surface.Runs X {p | (p ∈ H ∨ p = x ∨ p = y) ∧ axis i (X p) ≠ 0} x y := by
  constructor
  · rintro ⟨t,γ,h,hi,h₀,h₁⟩
    refine ⟨t,γ,h.lt,h₀,h₁,fun s hs => ⟨h.deriv s hs,?_,hi s hs⟩⟩
    rcases hs.1.eq_or_lt with rfl | hl
    · exact .inr (.inl h₀)
    rcases hs.2.eq_or_lt with rfl | hr
    · exact .inr (.inr h₁)
    exact .inl (h.inside s ⟨hl,hr⟩)
  rintro ⟨t,γ,ht,h₀,h₁,hd⟩
  have hi : Axis X i γ 0 t := fun u hu => (hd u hu).2.2
  have hinj := hi.inj (fun u hu => (hd u hu).1)
  refine ⟨t,γ,⟨ht,fun s hs => (hd s hs).1,?_,?_⟩,hi,h₀,h₁⟩
  · intro s hs he
    exact hi s hs (by rw [he,map_zero])
  intro s hs
  have hu := Ioo_subset_Icc_self hs
  rcases (hd _ hu).2.1 with hh | hh | hh
  · exact hh
  · exact (hs.1.ne (hinj (left_mem_Icc.mpr ht.le) hu (congrArg (axis i) (h₀.trans hh.symm)))).elim
  exact (hs.2.ne (hinj hu (right_mem_Icc.mpr ht.le) (congrArg (axis i) (hh.trans h₁.symm)))).elim

theorem ray_of_segment (h : Segment X H γ s t) (hi : Axis X i γ s t) :
    Ray X H i (γ s) (γ t) := by
  refine ⟨t-s,fun u => γ (u+s),Itinerary.shift h,?_,by simp,by simp⟩
  exact fun u hu => hi (u+s) ⟨by linarith [hu.1],by linarith [hu.2]⟩

theorem Ray.unique (h : Ray X H i x y) (k : Ray X H i x z)
    (hX : AnalyticOnNhd ℝ X O) (hO : H ⊆ O) (hx : x ∈ O) (hy : y ∈ O) (hz : z ∈ O)
    (he : axis i y = axis i z) : y = z := by
  obtain ⟨t,γ,h,hi,h₀,h₁⟩ := h
  obtain ⟨u,η,k,ki,k₀,k₁⟩ := k
  let Y := {p | axis i p = axis i y}
  have hγ : γ t ∈ Y := congrArg (axis i) h₁
  have hη : η u ∈ Y := (congrArg (axis i) k₁).trans he.symm
  have hf := Analytic.unique_endpoint (Y := Y) hX h k (h₀.trans k₀.symm)
    (Recovery.segment_maps h (h₀.symm ▸ hx) (h₁.symm ▸ hy) hO)
    (Recovery.segment_maps k (k₀.symm ▸ hx) (k₁.symm ▸ hz) hO) hγ hη
    (fun r hr he => hr.2.ne (hi.inj h.deriv (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr h.lt.le)
      (he.trans hγ.symm)))
    (fun r hr he => hr.2.ne (ki.inj k.deriv (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr k.lt.le)
      (he.trans hη.symm)))
  exact h₁.symm.trans (hf.2.trans k₁)

def coord (i : Bool) (γ : ℝ → Plane) (s t r : ℝ) :=
  (axis i (γ r) - axis i (γ s)) / (axis i (γ t) - axis i (γ s))

theorem Axis.coordinate (hi : Axis X i γ s t) (h : Segment X H γ s t) :
    Change (coord i γ s t) s t 0 1 := by
  have hs := left_mem_Icc.mpr h.lt.le
  have ht := right_mem_Icc.mpr h.lt.le
  have hn := hi.inj h.deriv
  have hz : axis i (γ t)-axis i (γ s) ≠ 0 := sub_ne_zero.mpr fun he => h.lt.ne (hn hs ht he.symm)
  have hγ : ContinuousOn γ (Icc s t) := fun u hu => (h.deriv u hu).continuousAt.continuousWithinAt
  have hc : ContinuousOn (coord i γ s t) (Icc s t) :=
    (((axis i).continuous.comp_continuousOn hγ).sub continuousOn_const).div_const _
  have hv : InjOn (coord i γ s t) (Icc s t) := by
    intro a ha b hb he
    apply hn ha hb
    unfold coord at he
    exact sub_left_inj.mp ((div_left_inj' hz).mp he)
  have h₀ : coord i γ s t s = 0 := by simp [coord]
  have h₁ : coord i γ s t t = 1 := div_self hz
  exact ⟨h.lt,hc,hc.strictMonoOn_of_injOn_Icc h.lt.le (by simp [h₀,h₁]) hv,h₀,h₁⟩

end Speissegger.Frechet
