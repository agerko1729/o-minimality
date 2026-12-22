module

public import Speissegger.COne.Subsegment
public import Speissegger.Frechet.Local

@[expose] public section

/-!
# Uniform subdivisions on the very same time interval

Adapted from Speissegger.Frechet.SplitChain and Split.
-/

noncomputable section
open Set Dulac Hilbert16 Hilbert16.Assembly Hilbert16.Interior.Bridge DulacOmin DulacOmin.Returns
open Speissegger.Itinerary
open Speissegger.Frechet (Split SplitDepth split_list split_block)

namespace Speissegger.COne

set_option autoImplicit false

variable {X : Plane → Plane} {γ : ℝ → Plane} {s t : ℝ} {n : ℕ}
  {H : Set Plane} {p : Plane}

theorem follow (ha : Regular X)
    (h : Segment X H γ s t)
    (hc : Chain X H n (γ s) p) :
    Split X γ n s t ∨ ∃ r ∈ Ioo s t, γ r = p ∧ Split X γ n s r := by
  induction n generalizing s p with
  | zero =>
    obtain ⟨i,T,f,hT,h₀,h₁,hf⟩ := hc
    let g := fun a => γ (a+s)
    have hi (r : ℝ) (hr : r ∈ Icc 0 (min (t-s) T)) : Solution X g r := by
      have h' := Icc_subset_Icc_right (min_le_left (t-s) T) hr
      have hr' : r+s ∈ Icc s t := ⟨by linarith [h'.1],by linarith [h'.2]⟩
      exact ⟨(h.deriv _ hr').comp_add_const r s,ha _ (h.regular _ hr')⟩
    have hj (r : ℝ) (hr : r ∈ Icc 0 (min (t-s) T)) : Solution X f r := by
      have hr' := Icc_subset_Icc_right (min_le_right (t-s) T) hr
      have hn : X (f r) ≠ 0 := fun he => (hf _ hr').2.2 (by rw [he,map_zero])
      exact ⟨(hf _ hr').1,ha _ hn⟩
    have he := Solution.unique hi hj (show g 0 = f 0 by simp [g,h₀])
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
    · rcases ih h hc with hs | ⟨r,hr,he,hs⟩
      · exact .inl hs.next
      exact .inr ⟨r,hr,he,hs.next⟩
    rcases ih h h₁ with hs | ⟨r,hr,he,hs⟩
    · exact .inl hs.next
    rw [← he] at h₂
    rcases ih (h.restrict hr.1.le hr.2 le_rfl) h₂ with hu | ⟨v,hv,hv',hu⟩
    · exact .inl (.inr ⟨r,hr,hs,hu⟩)
    exact .inr ⟨v,⟨hr.1.trans hv.1,hv.2⟩,hv',.inr ⟨r,⟨hr.1,hv.1⟩,hs,hu⟩⟩

theorem split_chain (ha : Regular X)
    (h : Segment X H γ s t) (hv : γ t ∉ H)
    (hc : Chain X H n (γ s) (γ t)) : Split X γ n s t := by
  rcases follow ha h hc with h | ⟨r,hr,he,_⟩
  · exact h
  exact (hv (he ▸ h.inside r hr)).elim

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {V : A × Plane → Plane} {E : Set (A × Ends)} {bs : List (Block A)}

theorem global_split {L : Set Atom} (hb : Tests L)
    (ha : ∀ a, Regular (fun z => V (a,z))) (hv : DefMap L univ V)
    (hu : ∀ b ∈ bs, Definable L b.ambient) (hs : ∀ b ∈ bs, Suitable V E b) :
    ∃ n, ∀ b ∈ bs, SplitDepth V E b n := by
  apply split_list
  intro b hm
  let W := {z : A × Plane | z.2 ∈ closure (sliceAt b.ambient z.1)} ∩ b.ambientᶜ
  have hW : Definable L W := (hu b hm).slice_closure.inter (hu b hm).compl
  obtain ⟨n,hn⟩ := global_subsegment_depth hb ha hv hW
  refine ⟨n,split_block (B := univ) (hs b hm) (fun _ _ => mem_univ _) ?_⟩
  intro a _ γ u v D ho hc hseg hu' hv'
  have hfront : sliceAt W a = frontier D := by
    rw [frontier,ho.interior_eq]
    rfl
  rw [← hfront] at hu' hv' hc
  have hd : Disjoint D (sliceAt W a) := Set.disjoint_left.mpr fun _ hd hw => hw.2 hd
  have hk := hn a D D γ u v u v hc hd hseg hu' hv' le_rfl le_rfl hd hseg
  exact split_chain (ha a) hseg hv'.2 hk

end Speissegger.COne
