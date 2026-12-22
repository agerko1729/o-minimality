module

public import DulacOmin.ReturnChain

@[expose] public section

/-!
# A physical trajectory with an ordered list of restrictions

An itinerary records inlet, open interior and outlet restrictions separately.
The ambient domain in each block is used only to prove the depth bound.
The physical definition uses one solution, with all times in their given order.
Pasting follows `DulacOmin.Returns.Travel.paste` in the Dulac project,
retaining equality with the original paths on their respective intervals.
-/

noncomputable section
open Set Filter Topology Dulac DulacOmin.Returns

namespace Speissegger.Itinerary

set_option autoImplicit false

variable {A : Type} {X : Plane → Plane} {H : Set Plane}
  {γ η : ℝ → Plane} {s t r : ℝ} {x y : Plane}

structure Block (A : Type) where
  inlet : Set (A × Plane)
  inside : Set (A × Plane)
  outlet : Set (A × Plane)
  ambient : Set (A × Plane)

def Tracks (a : A) (γ : ℝ → Plane) : List (Block A) → ℝ → ℝ → Prop
  | [], s, t => s = t
  | b::bs, s, t => ∃ r, s < r ∧ (a,γ s) ∈ b.inlet ∧
      (∀ q ∈ Ioo s r, (a,γ q) ∈ b.inside) ∧ (a,γ r) ∈ b.outlet ∧ Tracks a γ bs r t

def Realizes (X : Plane → Plane) (a : A) (bs : List (Block A)) (x y : Plane) : Prop :=
  ∃ t γ, Segment X univ γ 0 t ∧ γ 0 = x ∧ γ t = y ∧ Tracks a γ bs 0 t

def Certificate (X : Plane → Plane) (a : A) (n : ℕ) : List (Block A) → Plane → Plane → Prop
  | [], x, y => x = y
  | b::bs, x, y => ∃ z, (a,x) ∈ b.inlet ∧ Chain X {w | (a,w) ∈ b.inside} n x z ∧
      (a,z) ∈ b.outlet ∧ Certificate X a n bs z y

variable {a : A} {bs : List (Block A)}

theorem Tracks.le (h : Tracks a γ bs s t) : s ≤ t := by
  induction bs generalizing s with
  | nil => exact le_of_eq h
  | cons b bs ih =>
    obtain ⟨r,hs,_,_,_,hr⟩ := h
    exact hs.le.trans (ih hr)

theorem Tracks.lt (h : Tracks a γ bs s t) (hn : bs ≠ []) : s < t := by
  cases bs with
  | nil => exact (hn rfl).elim
  | cons b bs =>
    obtain ⟨r,hs,_,_,_,hr⟩ := h
    exact hs.trans_le hr.le

theorem Tracks.move (h : Tracks a γ bs s t) (c : ℝ)
    (he : ∀ q ∈ Icc s t, η (c+q) = γ q) : Tracks a η bs (c+s) (c+t) := by
  induction bs generalizing s with
  | nil => exact congrArg (fun z => c+z) h
  | cons b bs ih =>
    obtain ⟨r,hs,h₀,hopen,h₁,ht⟩ := h
    have hr := ht.le
    refine ⟨c+r,by linarith,?_,?_,?_,ih ht (fun q hq => he q ⟨hs.le.trans hq.1,hq.2⟩)⟩
    · rw [he _ ⟨le_rfl,hs.le.trans hr⟩]
      exact h₀
    · intro q hq
      have hq' : q-c ∈ Ioo s r := ⟨by linarith [hq.1],by linarith [hq.2]⟩
      have eq := he _ ⟨hq'.1.le,hq'.2.le.trans hr⟩
      have hc : c+(q-c) = q := by ring
      rw [hc] at eq
      rw [eq]
      exact hopen _ hq'
    rw [he _ ⟨hs.le,hr⟩]
    exact h₁

theorem paste (h : Segment X H γ 0 s) (k : Segment X univ η 0 t) (hj : γ s = η 0) :
    ∃ w, Segment X univ w 0 (s+t) ∧
      (∀ q ∈ Icc 0 s, w q = γ q) ∧ (∀ q ∈ Icc 0 t, w (s+q) = η q) := by
  let w (q : ℝ) := if q ≤ s then γ q else η (q-s)
  have hl {q : ℝ} (hq : q ≤ s) : w q = γ q := ite_eq_left hq
  have hr {q : ℝ} (hq : s ≤ q) : w q = η (q-s) := by
    rcases hq.eq_or_lt with rfl | hq'
    · rw [hl le_rfl,sub_self,hj]
    exact ite_eq_right hq'.not_ge
  have hs := h.lt
  have ht := k.lt
  have hshift (q : ℝ) (hq : q ∈ Icc s (s+t)) :
      HasDerivAt (fun v => η (v-s)) (X (w q)) q := by
    rw [hr hq.1]
    exact (k.deriv _ ⟨sub_nonneg.mpr hq.1,by linarith [hq.2]⟩).comp_sub_const q s
  have hd (q : ℝ) (hq : q ∈ Icc 0 (s+t)) : HasDerivAt w (X (w q)) q := by
    rcases lt_trichotomy q s with hqs | rfl | hsq
    · rw [hl hqs.le]
      exact (h.deriv q ⟨hq.1,hqs.le⟩).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hqs) fun _ hi => hl hi.le)
    · have hright : HasDerivWithinAt w (X (w q)) (Ici q) q :=
        (hshift q ⟨le_rfl,hq.2⟩).hasDerivWithinAt.congr_of_mem
          (fun _ hi => hr hi) (mem_Ici.mpr le_rfl)
      have hleft : HasDerivWithinAt w (X (w q)) (Iic q) q := by
        rw [hl le_rfl]
        exact (h.deriv q ⟨hq.1,le_rfl⟩).hasDerivWithinAt.congr_of_mem
          (fun _ hi => hl hi) (mem_Iic.mpr le_rfl)
      exact (hleft.union hright).hasDerivAt (by simp)
    exact (hshift q ⟨hsq.le,hq.2⟩).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hsq) fun _ hi => hr hi.le)
  refine ⟨w,⟨add_pos hs ht,hd,?_,fun _ _ => mem_univ _⟩,fun _ hq => hl hq.2,?_⟩
  · intro q hq
    rcases le_total q s with hi | hi
    · rw [hl hi]; exact h.regular _ ⟨hq.1,hi⟩
    rw [hr hi]; exact k.regular _ ⟨sub_nonneg.mpr hi,by linarith [hq.2]⟩
  intro q hq
  rw [hr (le_add_of_nonneg_right hq.1),add_sub_cancel_left]

theorem Certificate.realizes {n : ℕ} (h : Certificate X a n bs x y)
    (hne : bs ≠ []) : Realizes X a bs x y := by
  induction bs generalizing x with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
    obtain ⟨z,h₀,hc,h₁,hrest⟩ := h
    obtain ⟨s,γ,hγ,hx,hz⟩ := hc.travel
    have hu : Segment X univ γ 0 s := ⟨hγ.lt,hγ.deriv,hγ.regular,fun _ _ => mem_univ _⟩
    by_cases hempty : bs = []
    · subst bs
      have he : z = y := hrest
      exact ⟨s,γ,hu,hx,hz.trans he,s,hγ.lt,hx.symm ▸ h₀,hγ.inside,hz.symm ▸ h₁,rfl⟩
    obtain ⟨t,η,hη,hz',hy,htrack⟩ := ih hrest hempty
    obtain ⟨w,hw,hw₀,hw₁⟩ := paste hγ hη (hz.trans hz'.symm)
    have wx : w 0 = x := (hw₀ _ (left_mem_Icc.mpr hγ.lt.le)).trans hx
    have wz : w s = z := (hw₀ _ (right_mem_Icc.mpr hγ.lt.le)).trans hz
    have wy : w (s+t) = y := (hw₁ _ (right_mem_Icc.mpr hη.lt.le)).trans hy
    refine ⟨s+t,w,hw,wx,wy,s,hγ.lt,wx.symm ▸ h₀,?_,wz.symm ▸ h₁,?_⟩
    · intro q hq
      rw [hw₀ _ (Ioo_subset_Icc_self hq)]
      exact hγ.inside q hq
    simpa only [add_zero] using htrack.move s hw₁

end Speissegger.Itinerary
