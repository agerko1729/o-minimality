module

public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Extending derivatives to the ends of a graph

An affine extension at each end yields an ordinary two-sided
derivative there. The given function is retained on the
entire closed interval.
-/

noncomputable section
open Set Filter Topology

namespace Speissegger.COne

set_option autoImplicit false

variable {a b : ℝ} {f v : ℝ → ℝ}

theorem extend_deriv (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hv : ContinuousOn v (Icc a b)) (hd : ∀ u ∈ Ioo a b, HasDerivAt f (v u) u) :
    ∃ g, EqOn g f (Icc a b) ∧ ∀ u ∈ Icc a b, HasDerivAt g (v u) u := by
  let A := fun r t => f r + (t - r) * v r
  have hA (r t : ℝ) : HasDerivAt (A r) (v r) t := by
    simpa [A] using (((hasDerivAt_id' t).sub_const r).mul_const (v r)).const_add (f r)
  let g := fun t => if t < a then A a t else if b < t then A b t else f t
  have he : EqOn g f (Icc a b) := fun _ ht => by simp [g,ht.1.not_gt,ht.2.not_gt]
  have hl : EqOn g (A a) (Iic a) := by
    intro t ht
    rcases (show t ≤ a from ht).eq_or_lt with rfl | ht
    · simp [g,A,hab.not_gt]
    simp [g,ht]
  have hr : EqOn g (A b) (Ici b) := by
    intro t ht
    rcases (show b ≤ t from ht).eq_or_lt with rfl | ht
    · simp [g,A,hab.not_gt]
    simp [g,ht,(hab.trans ht).not_gt]
  have hc : ContinuousOn g (Icc a b) := hf.congr he
  have hi (u : ℝ) (hu : u ∈ Ioo a b) : HasDerivAt g (v u) u :=
    (hd u hu).congr_of_eventuallyEq ((isOpen_Ioo.eventually_mem hu).mono
      fun _ h => he (Ioo_subset_Icc_self h))
  have hdiff : DifferentiableOn ℝ g (Ioo a b) := fun _ h => (hi _ h).differentiableAt.differentiableWithinAt
  have hlim (u : ℝ) (hu : u ∈ Icc a b) (U : Set ℝ) (hU : Ioo a b ∈ 𝓝[U] u) :
      Tendsto (deriv g) (𝓝[U] u) (𝓝 (v u)) := by
    have hm : Tendsto id (𝓝[U] u) (𝓝[Icc a b] u) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.mono_left nhdsWithin_le_nhds,
        eventually_of_mem hU (fun _ h => Ioo_subset_Icc_self h)⟩
    exact ((hv u hu).tendsto.comp hm).congr' (eventually_of_mem hU fun _ h => (hi _ h).deriv.symm)
  have ha := left_mem_Icc.mpr hab.le
  have hb := right_mem_Icc.mpr hab.le
  have hleft : HasDerivAt g (v a) a := by
    have hu : Ioo a b ∈ 𝓝[>] a := mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨b,hab,Subset.rfl⟩
    have h₁ := (hA a a).hasDerivWithinAt.congr_of_mem hl (show a ∈ Iic a from le_rfl)
    have h₂ := hasDerivWithinAt_Ici_of_tendsto_deriv hdiff ((hc _ ha).mono Ioo_subset_Icc_self)
      hu (hlim a ha _ hu)
    exact (h₁.union h₂).hasDerivAt (by simp)
  have hright : HasDerivAt g (v b) b := by
    have hu : Ioo a b ∈ 𝓝[<] b := mem_nhdsLT_iff_exists_Ioo_subset.mpr ⟨a,hab,Subset.rfl⟩
    have h₁ := hasDerivWithinAt_Iic_of_tendsto_deriv hdiff ((hc _ hb).mono Ioo_subset_Icc_self)
      hu (hlim b hb _ hu)
    have h₂ := (hA b b).hasDerivWithinAt.congr_of_mem hr (show b ∈ Ici b from le_rfl)
    exact (h₁.union h₂).hasDerivAt (by simp)
  refine ⟨g,he,fun u hu => ?_⟩
  rcases hu.1.eq_or_lt with rfl | hl'
  · exact hleft
  rcases hu.2.eq_or_lt with rfl | hr'
  · exact hright
  exact hi u ⟨hl',hr'⟩

end Speissegger.COne
