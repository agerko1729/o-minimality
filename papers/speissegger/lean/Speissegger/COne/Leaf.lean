module

public import Speissegger.COne.Unique
public import DulacOmin.TangentPaths

@[expose] public section

/-!
# Leaf equivalence and time orientation on a regular set

Adapted from DulacOmin.TangentPaths (0BSD).
-/

noncomputable section
open Set Filter Function Dulac Dulac.Surface Hilbert16 Hilbert16.Assembly
open scoped Topology
open DulacOmin.Tangency (SameLeaf)

namespace Speissegger.COne

set_option autoImplicit false

variable {V : Plane → Plane} {K : Set Plane} {x y z : Plane} {a b : ℝ}

theorem Regular.regularOn (hV : Regular V) (hn : ∀ z ∈ K, (V z).1 ≠ 0) :
    ∀ z ∈ K, ContDiffAt ℝ 1 V z :=
  fun z hz => hV z (fun he => hn z hz (congrArg Prod.fst he))

theorem Regular.continuousOn (hV : Regular V) (hn : ∀ z ∈ K, (V z).1 ≠ 0) :
    ContinuousOn V K := fun z hz => (hV.regularOn hn z hz).continuousAt.continuousWithinAt

private theorem suffix {u : ℝ → Plane} (h : a ≤ b)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (V (u t)) t ∧ u t ∈ K) :
    SameLeaf V K (u a) (u b) := by
  rcases h.eq_or_lt with rfl | hab
  · exact .inl rfl
  refine .inr (.inl ⟨b - a, fun t => u (t + a), sub_pos.mpr hab, by simp, by simp, ?_⟩)
  intro t ht
  obtain ⟨h₁, h₂⟩ := hu (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨h₁.comp_add_const t a, h₂⟩

private theorem same_start (ha : ∀ x ∈ K, ContDiffAt ℝ 1 V x)
    (h : Runs V K x y) (k : Runs V K x z) : SameLeaf V K y z := by
  obtain ⟨a, u, h₁, h₂, h₃, hu⟩ := h
  obtain ⟨b, v, k₁, k₂, k₃, hv⟩ := k
  have H (t) (ht : t ∈ Icc 0 (min a b)) : Solution V u t :=
    ⟨(hu _ ⟨ht.1, ht.2.trans (min_le_left ..)⟩).1,
      (ha _ (hu _ ⟨ht.1, ht.2.trans (min_le_left ..)⟩).2)⟩
  have G (t) (ht : t ∈ Icc 0 (min a b)) : Solution V v t :=
    ⟨(hv _ ⟨ht.1, ht.2.trans (min_le_right ..)⟩).1,
      (ha _ (hv _ ⟨ht.1, ht.2.trans (min_le_right ..)⟩).2)⟩
  have he := Solution.unique H G (h₂.trans k₂.symm)
    (right_mem_Icc.mpr (le_min h₁.le k₁.le))
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, h₃] at he
    rw [he, ← k₃]
    exact suffix hab (fun _ ht => hv _ ⟨h₁.le.trans ht.1, ht.2⟩)
  rw [min_eq_right hba, k₃] at he
  rw [← he, ← h₃]
  exact (suffix hba (fun _ ht => hu _ ⟨k₁.le.trans ht.1, ht.2⟩)).symm

theorem trans_on (h : SameLeaf V K x y) (k : SameLeaf V K y z)
    (ha : ∀ x ∈ K, ContDiffAt ℝ 1 V x) : SameLeaf V K x z := by
  rcases h with rfl | h | h
  · exact k
  · rcases k with rfl | k | k
    · exact .inr (.inl h)
    · exact .inr (.inl (h.trans k))
    simpa using (same_start (V := -V) (fun w hw => (ha w hw).neg) (reverse_run h) (reverse_run k)).neg
  rcases k with rfl | k | k
  · exact .inr (.inr h)
  · exact same_start ha h k
  exact .inr (.inr (k.trans h))

/-- With no zeros of the chosen velocity component the endpoint inequality
determines the sign of elapsed time. -/
theorem forward_sign (h : Runs V K x y) (hV : ContinuousOn V K)
    (l : Plane →L[ℝ] ℝ) (hn : ∀ w ∈ K, l (V w) ≠ 0) :
    0 < l (V x) * (l y - l x) ∧ 0 < l (V y) * (l y - l x) := by
  obtain ⟨T, u, hT, rfl, rfl, hu⟩ := h
  let f := l ∘ u
  let g := l ∘ V ∘ u
  have hc : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).1.continuousAt.continuousWithinAt
  have hf : ContinuousOn f (Icc 0 T) := l.continuous.comp_continuousOn hc
  have hg : ContinuousOn g (Icc 0 T) := l.continuous.comp_continuousOn (hV.comp hc (fun t ht => (hu t ht).2))
  have hd (t) (ht : t ∈ Ioo 0 T) : HasDerivAt f (g t) t :=
    l.hasFDerivAt.comp_hasDerivAt t (hu _ (Ioo_subset_Icc_self ht)).1
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g hT hf hd
  have hi : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
  have hsign {s r} (hs : s ∈ Icc 0 T) (hr : r ∈ Icc 0 T) :
      ¬(g s ≤ 0 ∧ 0 ≤ g r) := by
    intro hh
    obtain ⟨v, hv, hz⟩ := isPreconnected_Icc.intermediate_value hs hr hg hh
    exact hn _ (hu _ hv).2 hz
  have hprod (s) (hs : s ∈ Icc 0 T) : 0 < g s * (f T - f 0) := by
    rw [sub_zero, eq_div_iff hT.ne'] at he
    rw [← he, ← mul_assoc]
    refine mul_pos ?_ hT
    rcases lt_or_gt_of_ne (show g t ≠ 0 from hn _ (hu _ hi).2) with hneg | hpos
    · exact mul_pos_of_neg_of_neg (lt_of_not_ge fun h' => hsign hi hs ⟨hneg.le, h'⟩) hneg
    exact mul_pos (lt_of_not_ge fun h' => hsign hs hi ⟨h', hpos.le⟩) hpos
  exact ⟨hprod _ (left_mem_Icc.mpr hT.le), hprod _ (right_mem_Icc.mpr hT.le)⟩

theorem runs_iff (hV : ContinuousOn V K) (l : Plane →L[ℝ] ℝ) (hn : ∀ w ∈ K, l (V w) ≠ 0) :
    Runs V K x y ↔ SameLeaf V K x y ∧ 0 < l (V x) * (l y - l x) := by
  refine ⟨fun h => ⟨.inr (.inl h), (forward_sign h hV l hn).1⟩, ?_⟩
  rintro ⟨rfl | h | h, hpos⟩
  · simp at hpos
  · exact h
  have hneg := (forward_sign h hV l hn).2
  rw [← neg_sub (l y) (l x), mul_neg, neg_pos] at hneg
  exact (hpos.not_gt hneg).elim

end Speissegger.COne
