module

public import Speissegger.Analytic.Bounds

@[expose] public section

/-!
# Splitting the original trajectory in physical time

Follow a chain along the given solution by local uniqueness.
Either it covers the whole time interval or it reaches its
final point early. For a boundary return that is impossible.
-/

noncomputable section
open Set Dulac Hilbert16 DulacOmin.Returns
namespace Speissegger.Frechet

def Split (X : Plane → Plane) (γ : ℝ → Plane) : ℕ → ℝ → ℝ → Prop
  | 0,s,t => ∃ i : Bool, ∀ q ∈ Icc s t, Geometry.axis i (X (γ q)) ≠ 0
  | n+1,s,t => Split X γ n s t ∨ ∃ r ∈ Ioo s t, Split X γ n s r ∧ Split X γ n r t

variable {X : Plane → Plane} {γ : ℝ → Plane} {s t u v : ℝ} {n m : ℕ}

theorem Split.next (h : Split X γ n s t) : Split X γ (n+1) s t := .inl h

theorem Split.mono (h : Split X γ n s t) (hn : n ≤ m) : Split X γ m s t := by
  induction m,hn using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.next

theorem Split.restrict (h : Split X γ n s t) (hs : s ≤ u) (ht : v ≤ t) :
    Split X γ n u v := by
  induction n generalizing s t u v with
  | zero =>
    obtain ⟨i,h⟩ := h
    exact ⟨i,fun q hq => h q (Icc_subset_Icc hs ht hq)⟩
  | succ n ih =>
    rcases h with h | ⟨r,hr,h₁,h₂⟩
    · exact (ih h hs ht).next
    by_cases h : v ≤ r
    · exact (ih h₁ hs h).next
    by_cases h' : r ≤ u
    · exact (ih h₂ h' ht).next
    exact .inr ⟨r,⟨lt_of_not_ge h',lt_of_not_ge h⟩,ih h₁ hs le_rfl,ih h₂ le_rfl ht⟩

variable {D H : Set Plane} {p : Plane}

theorem follow (ha : AnalyticOnNhd ℝ X D) (hd : H ⊆ D) (hp : p ∈ D)
    (h : Segment X H γ s t) (hg : MapsTo γ (Icc s t) D)
    (hc : Chain X H n (γ s) p) :
    Split X γ n s t ∨ ∃ r ∈ Ioo s t, γ r = p ∧ Split X γ n s r := by
  induction n generalizing s p with
  | zero =>
    obtain ⟨i,T,f,hT,h₀,h₁,hf⟩ := hc
    let F := fun a : ℝ × Plane => X a.2
    let g := fun a => γ (a+s)
    have hA (z : Plane) (hz : z ∈ D) : AnalyticAt ℝ F (0,z) :=
      (ha z hz).comp_of_eq analyticAt_snd rfl
    have hmem (r) (hr : r ∈ Icc 0 T) : f r ∈ D := by
      rcases (hf r hr).2.1 with hh | hh | hh
      · exact hd hh
      · exact hh.symm ▸ hg (left_mem_Icc.mpr h.lt.le)
      · exact hh.symm ▸ hp
    have hi (r : ℝ) (hr : r ∈ Icc 0 (min (t-s) T)) : GermFlow.Solution F 0 g r := by
      have h' := Icc_subset_Icc_right (min_le_left (t-s) T) hr
      have hr' : r+s ∈ Icc s t := ⟨by linarith [h'.1],by linarith [h'.2]⟩
      exact ⟨(h.deriv _ hr').comp_add_const r s,hA _ (hg hr')⟩
    have hj (r : ℝ) (hr : r ∈ Icc 0 (min (t-s) T)) : GermFlow.Solution F 0 f r := by
      have hr' := Icc_subset_Icc_right (min_le_right (t-s) T) hr
      exact ⟨(hf _ hr').1,hA _ (hmem _ hr')⟩
    have he := GermFlow.Solution.unique hi hj (show g 0 = f 0 by simp [g,h₀])
    have hcut {v : ℝ} (hv : v ≤ t) (hT' : v ≤ T+s) : Split X γ 0 s v := by
      refine ⟨i,fun q hq => ?_⟩
      have hq' : q-s ∈ Icc 0 (min (t-s) T) :=
        ⟨sub_nonneg.mpr hq.1,le_min (by linarith [hq.2]) (by linarith [hq.2])⟩
      have heq : γ q = f (q-s) := by simpa [g] using he hq'
      rw [heq]
      exact (hf _ (Icc_subset_Icc_right (min_le_right _ _) hq')).2.2
    rcases le_or_gt t (T+s) with hl | hl
    · exact .inl (hcut le_rfl hl)
    have hh : T ∈ Icc 0 (min (t-s) T) := ⟨hT.le,le_min (by linarith) le_rfl⟩
    exact .inr ⟨T+s,⟨by linarith,hl⟩,(he hh).trans h₁,hcut hl.le le_rfl⟩
  | succ n ih =>
    rcases hc with hc | ⟨z,hz,h₁,h₂⟩
    · rcases ih hp h hg hc with hs | ⟨r,hr,he,hs⟩
      · exact .inl hs.next
      exact .inr ⟨r,hr,he,hs.next⟩
    rcases ih (hd hz) h hg h₁ with hs | ⟨r,hr,he,hs⟩
    · exact .inl hs.next
    rw [← he] at h₂
    rcases ih hp (h.restrict hr.1.le hr.2 le_rfl)
      (fun _ h => hg (Icc_subset_Icc_left hr.1.le h)) h₂ with hu | ⟨v,hv,hv',hu⟩
    · exact .inl (.inr ⟨r,hr,hs,hu⟩)
    exact .inr ⟨v,⟨hr.1.trans hv.1,hv.2⟩,hv',.inr ⟨r,⟨hr.1,hv.1⟩,hs,hu⟩⟩

theorem split_chain (ha : AnalyticOnNhd ℝ X D) (hd : H ⊆ D)
    (h : Segment X H γ s t) (hg : MapsTo γ (Icc s t) D) (hv : γ t ∉ H)
    (hc : Chain X H n (γ s) (γ t)) : Split X γ n s t := by
  rcases follow ha hd (hg (right_mem_Icc.mpr h.lt.le)) h hg hc with h | ⟨r,hr,he,_⟩
  · exact h
  exact (hv (he ▸ h.inside r hr)).elim

end Speissegger.Frechet
