module

public import Speissegger.OrderedMarks.Times
public import Speissegger.Frechet.Local

@[expose] public section

/-!
# Splitting at marked endpoints

At the current start a mark can be consumed without advancing.
Once the finishing time is reached, all remaining marks equal
the outlet. Otherwise the mark is an interior joint.
-/

noncomputable section
open Set Dulac DulacOmin.Returns

namespace Speissegger.OrderedMarks

set_option autoImplicit false

variable {X : Plane → Plane} {H : Set Plane} {γ : ℝ → Plane}
  {s t : ℝ} {x y : Plane} {m k : ℕ} {p : Fin m → Plane}

def Marked (X : Plane → Plane) (H : Set Plane) (x y : Plane) (p : Fin m → Plane) : Prop :=
  ∃ t γ, Segment X H γ 0 t ∧ γ 0 = x ∧ γ t = y ∧ Records γ 0 t p

def Witness (X : Plane → Plane) (H : Set Plane) (k : ℕ) :
    (m : ℕ) → Plane → Plane → (Fin m → Plane) → Prop
  | 0, x, y, _ => Chain X H k x y
  | m+1, x, y, p =>
      (p 0 = x ∧ Witness X H k m x y (fun i => p i.succ)) ∨
      ((∀ i, p i = y) ∧ Chain X H k x y) ∨
      (p 0 ∈ H ∧ Chain X H k x (p 0) ∧ Witness X H k m (p 0) y (fun i => p i.succ))

theorem witnessed (h : Segment X H γ s t) (hk : Frechet.Split X γ k s t)
    (hm : Records γ s t p) : Witness X H k m (γ s) (γ t) p := by
  induction m generalizing s with
  | zero => exact hk.chain h
  | succ m ih =>
    obtain ⟨f,hf,hp⟩ := hm
    have hle (i) : f 0 ≤ f i := hf (Fin.zero_le _)
    obtain ⟨⟨hl,hr⟩,he⟩ := hp 0
    have hs : Records γ (f 0) t (fun i : Fin m => p i.succ) :=
      ⟨fun i => f i.succ,fun _ _ hi => hf (Fin.succ_le_succ_iff.mpr hi),
        fun i => ⟨⟨hle _,(hp _).1.2⟩,(hp _).2⟩⟩
    rcases hl.eq_or_lt with rfl | hl
    · exact .inl ⟨he.symm,ih h hk hs⟩
    rcases hr.eq_or_lt with hr | hr
    · refine .inr (.inl ⟨fun i => ?_,hk.chain h⟩)
      exact (hp i).2.symm.trans (congrArg γ (le_antisymm (hp i).1.2 (hr ▸ hle i)))
    refine .inr (.inr ?_)
    rw [← he]
    exact ⟨h.inside _ ⟨hl,hr⟩,(hk.restrict le_rfl hr.le).chain (h.restrict le_rfl hl hr.le),
      ih (h.restrict hl.le hr le_rfl) (hk.restrict hl.le le_rfl) hs⟩

theorem Marked.attach {q : Fin (m+1) → Plane} (h : Marked X H (q 0) y (fun i => q i.succ))
    (hx : Travel X H x (q 0)) (hj : q 0 ∈ H) : Marked X H x y q := by
  obtain ⟨s,γ,hγ,hx,hz⟩ := hx
  obtain ⟨t,η,hη,hz',hy,hm⟩ := h
  have hu : Segment X univ η 0 t := ⟨hη.lt,hη.deriv,hη.regular,fun _ _ => mem_univ _⟩
  obtain ⟨w,hw,hl,hr⟩ := Itinerary.paste hγ hu (hz.trans hz'.symm)
  have hmid := (hl s (right_mem_Icc.mpr hγ.lt.le)).trans hz
  have hw' : Segment X H w 0 (s+t) := by
    refine ⟨hw.lt,hw.deriv,hw.regular,fun u hu => ?_⟩
    rcases lt_trichotomy u s with h | h | h
    · rw [hl u ⟨hu.1.le,h.le⟩]
      exact hγ.inside _ ⟨hu.1,h⟩
    · rwa [h,hmid]
    have hi : u-s ∈ Ioo 0 t := ⟨sub_pos.mpr h,by linarith [hu.2]⟩
    have he := hr _ (Ioo_subset_Icc_self hi)
    rw [show s+(u-s) = u by ring] at he
    rw [he]
    exact hη.inside _ hi
  exact ⟨s+t,w,hw',(hl _ (left_mem_Icc.mpr hγ.lt.le)).trans hx,
    (hr _ (right_mem_Icc.mpr hη.lt.le)).trans hy,
    (hm.shift hr).prepend ⟨hγ.lt.le,le_add_of_nonneg_right hη.lt.le⟩ hmid⟩

theorem Witness.sound (h : Witness X H k m x y p) : Marked X H x y p := by
  induction m generalizing x with
  | zero =>
    obtain ⟨t,γ,hγ,hx,hy⟩ := Chain.travel h
    exact ⟨t,γ,hγ,hx,hy,Records.last hγ.lt.le (fun i => i.elim0)⟩
  | succ m ih =>
    rcases h with ⟨he,h⟩ | ⟨he,h⟩ | ⟨hz,h,h'⟩
    · obtain ⟨t,γ,hγ,hx,hy,hm⟩ := ih h
      exact ⟨t,γ,hγ,hx,hy,hm.prepend (left_mem_Icc.mpr hγ.lt.le) (hx.trans he.symm)⟩
    · obtain ⟨t,γ,hγ,hx,hy⟩ := h.travel
      exact ⟨t,γ,hγ,hx,hy,Records.last hγ.lt.le (fun i => (he i).trans hy.symm)⟩
    exact (ih h').attach h.travel hz

end Speissegger.OrderedMarks
