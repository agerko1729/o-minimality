module

public import PeriodRelativeBettiMotion.Update

@[expose] public section

/-!
# Exact interpolation when the configuration is separated at the update scale
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter
open scoped Topology Classical

def Apart (S : Config) (r : ℝ) := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 16*r < dist x y

def Near (S T : Config) (r : ℝ) := ∀ x ∈ S, ∃ y ∈ T, dist x y < r / 2

variable {S T : Config} {r : ℝ} {a b : ℂ}

theorem matched_pulse (hS : Apart S r) (hT : Apart T r) (ha : a ∈ S) (hb : b ∈ T)
    (h : dist a b < r / 2) (g : ℂ → ℝ) (hg : g b - g a ≤ dist a b) :
    pulse S T r g a = max 0 (g b - g a) := by
  have hr : 0 < r := by linarith [dist_nonneg (x := a) (y := b)]
  have he : cone r g a (a,b) = g b - g a := by
    simp [cone,min_eq_left (show g b-g a ≤ r-dist a b by linarith)]
  apply le_antisymm
  · refine peak_le _ _ (le_max_left _ _) ?_
    rintro ⟨x,y⟩ hp
    obtain ⟨hx,hy⟩ := Finset.mem_product.mp hp
    by_cases h₁ : x = a
    · subst x
      by_cases h₂ : y = b
      · subst y; rw [he];exact le_max_right _ _
      have hh := hT b hb y hy (Ne.symm h₂)
      have hf := dist_triangle_left b y a
      change min _ (r-dist a y) - dist a a / 16 ≤ _
      linarith [min_le_right (g y - g a) (r-dist a y),le_max_left 0 (g b-g a),dist_self a]
    · have hh := hS a ha x hx (Ne.symm h₁)
      change min _ (r-dist x y) - dist a x / 16 ≤ _
      linarith [min_le_right (g y - g x) (r-dist x y),dist_nonneg (x := x) (y := y),le_max_left 0 (g b-g a)]
  · exact max_le (pulse_nonneg _ _ _ _ _) (he.ge.trans (le_peak (S ×ˢ T) _ (Finset.mem_product.mpr ⟨ha,hb⟩)))

theorem matched_axis (hS : Apart S r) (hT : Apart T r) (ha : a ∈ S) (hb : b ∈ T)
    (h : dist a b < r / 2) (g : ℂ → ℝ) (hg : |g b - g a| ≤ dist a b) :
    axis S T r g a = g b - g a := by
  have h₀ : dist a a < r / 2 := by rw [dist_self]; exact dist_nonneg.trans_lt h
  have hs (f : ℂ → ℝ) : pulse S S r f a = 0 := by
    rw [matched_pulse hS hS ha ha h₀ f (by simp),sub_self,max_self]
  have hn : (-g) b - (-g) a ≤ dist a b := by
    simp only [Pi.neg_apply]
    linarith [(abs_le.mp hg).1]
  unfold axis
  rw [hs,hs,sub_self,sub_zero,matched_pulse hS hT ha hb h g (abs_le.mp hg).2,
    matched_pulse hS hT ha hb h (-g) hn]
  simp only [Pi.neg_apply]
  rcases le_total (g a) (g b) with hh | hh
  · rw [max_eq_right (by linarith),max_eq_left (by linarith),sub_zero]
  · rw [max_eq_left (by linarith),max_eq_right (by linarith)]
    linarith

theorem matched (hS : Apart S r) (hT : Apart T r) (ha : a ∈ S) (hb : b ∈ T)
    (h : dist a b < r / 2) : update S T r a = b := by
  have he : vector S T r a = b-a := by
    apply Complex.ext
    · exact matched_axis hS hT ha hb h Complex.re
        ((Complex.abs_re_le_norm (b-a)).trans_eq ((dist_eq_norm b a).symm.trans (dist_comm b a)))
    · exact matched_axis hS hT ha hb h Complex.im
        ((Complex.abs_im_le_norm (b-a)).trans_eq ((dist_eq_norm b a).symm.trans (dist_comm b a)))
  change a + vector S T r a = b
  rw [he,add_sub_cancel]

theorem match_sets (hS : Apart S r) (hT : Apart T r) (h : Near S T r) (e : S.card = T.card) :
    S.image (update S T r) = T := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨b,hb,he⟩ := h a ha
    rwa [matched hS hT ha hb he]
  · rw [Finset.card_image_of_injective _ (update S T r).injective,e]

end SharpPeriods.RelativeBetti.Motion
