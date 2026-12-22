module

public import Speissegger.Frechet.FreeSpace
public import Speissegger.ItineraryMatching

@[expose] public section

/-! # Increasing continuous changes of the path parameter -/

noncomputable section
open Set
namespace Speissegger.Frechet

structure Change (f : ℝ → ℝ) (s t u v : ℝ) : Prop where
  lt : s < t
  cont : ContinuousOn f (Icc s t)
  inc : StrictMonoOn f (Icc s t)
  start : f s = u
  stop : f t = v

namespace Change
variable {s t u v w z : ℝ} {f g : ℝ → ℝ} (h : Change f s t u v)
include h

theorem lt' : u < v := by
  rw [← h.start,← h.stop]
  exact h.inc (left_mem_Icc.mpr h.lt.le) (right_mem_Icc.mpr h.lt.le) h.lt

theorem maps : MapsTo f (Icc s t) (Icc u v) := by
  intro x hx
  rw [← h.start,← h.stop]
  exact ⟨h.inc.monotoneOn (left_mem_Icc.mpr h.lt.le) hx hx.1,
    h.inc.monotoneOn hx (right_mem_Icc.mpr h.lt.le) hx.2⟩

theorem surj : SurjOn f (Icc s t) (Icc u v) := by
  rw [← h.start,← h.stop]
  exact intermediate_value_Icc h.lt.le h.cont

theorem interior : MapsTo f (Ioo s t) (Ioo u v) := by
  intro x hx
  rw [← h.start,← h.stop]
  exact ⟨h.inc (left_mem_Icc.mpr h.lt.le) (Ioo_subset_Icc_self hx) hx.1,
    h.inc (Ioo_subset_Icc_self hx) (right_mem_Icc.mpr h.lt.le) hx.2⟩

theorem compose (k : Change g u v w z) : Change (g ∘ f) s t w z :=
  ⟨h.lt,k.cont.comp h.cont h.maps,fun _ hx _ hy hxy => k.inc (h.maps hx) (h.maps hy) (h.inc hx hy hxy),
    (congrArg g h.start).trans k.start,(congrArg g h.stop).trans k.stop⟩

theorem inverse : ∃ g : ℝ → ℝ, Change g u v s t ∧
    (∀ x ∈ Icc s t, g (f x) = x) ∧ (∀ x ∈ Icc u v, f (g x) = x) := by
  classical
  let F := fun x : Icc s t => (⟨f x,h.maps x.property⟩ : Icc u v)
  have hm : StrictMono F := fun x y hxy => h.inc x.property y.property hxy
  have hs : Function.Surjective F := by
    intro y
    obtain ⟨x,hx,he⟩ := h.surj y.property
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let e := StrictMono.orderIsoOfSurjective F hm hs
  let g := fun x : ℝ => if h : x ∈ Icc u v then (e.symm ⟨x,h⟩ : ℝ) else 0
  have he (x) (hx : x ∈ Icc u v) : g x = (e.symm ⟨x,hx⟩ : ℝ) := dite_eq_left hx
  have hg : ContinuousOn g (Icc u v) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hh : (Icc u v).domRestrict g = fun x : Icc u v => (e.symm x : ℝ) :=
      funext fun x => he x x.property
    rw [hh]
    exact continuous_subtype_val.comp e.symm.continuous
  have hi : StrictMonoOn g (Icc u v) := by
    intro x hx y hy hxy
    rw [he _ hx,he _ hy]
    exact e.symm.strictMono (show (⟨x,hx⟩ : Icc u v) < ⟨y,hy⟩ from hxy)
  have hl (x) (hx : x ∈ Icc s t) : g (f x) = x := by
    rw [he _ (h.maps hx)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
  have hr (x) (hx : x ∈ Icc u v) : f (g x) = x := by
    rw [he _ hx]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨x,hx⟩)
  have h₀ := hl _ (left_mem_Icc.mpr h.lt.le)
  have h₁ := hl _ (right_mem_Icc.mpr h.lt.le)
  rw [h.start] at h₀
  rw [h.stop] at h₁
  exact ⟨g,⟨h.lt',hg,hi,h₀,h₁⟩,hl,hr⟩

end Change

def linear (s t x : ℝ) := s+x*(t-s)

theorem change_linear {s t : ℝ} (h : s < t) : Change (linear s t) 0 1 s t := by
  refine ⟨zero_lt_one,?_,?_,by simp [linear],by simp [linear]⟩
  · unfold linear
    fun_prop
  intro x hx y hy hxy
  unfold linear
  linarith [mul_lt_mul_of_pos_right hxy (sub_pos.mpr h)]

variable {γ η : ℝ → Pair} {s t u v ε : ℝ} {f g : ℝ → ℝ}

theorem near_change (hf : Change f 0 1 s t) (hg : Change g 0 1 u v) :
    Near (γ ∘ f) (η ∘ g) ε ↔ Itinerary.Near γ η s t u v ε := by
  constructor
  · rintro ⟨k,hc,hi,h₀,h₁,hd⟩
    obtain ⟨v,hv,_,hr⟩ := hf.inverse
    have hk : Change k 0 1 0 1 := ⟨zero_lt_one,hc,hi,h₀,h₁⟩
    have hh := (hv.compose hk).compose hg
    refine ⟨_,hh.cont,hh.inc,hh.start,hh.stop,fun x hx => ?_⟩
    simpa only [Function.comp_apply,hr x hx] using hd (v x) (hv.maps hx)
  rintro ⟨k,hc,hi,h₀,h₁,hd⟩
  obtain ⟨w,hw,_,hr⟩ := hg.inverse
  have hk : Change k s t u v := ⟨hf.lt',hc,hi,h₀,h₁⟩
  have hh := (hf.compose hk).compose hw
  refine ⟨_,hh.cont,hh.inc,hh.start,hh.stop,fun x hx => ?_⟩
  simpa only [Function.comp_apply,hr _ (hk.maps (hf.maps hx))] using hd _ (hf.maps hx)

end Speissegger.Frechet
