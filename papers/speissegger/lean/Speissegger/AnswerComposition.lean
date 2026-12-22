module

public import Speissegger.QuestionComposition
public import Speissegger.AnswerOrientation
public import Speissegger.AnswerSigns

/-! # The one-sided germ of the inverse-coordinate composition -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {X A : Space → Space} {W : Set Space} {C : Set (Set Space)}
    {ξ η : ℝ → Space} {b : ℝ} {f : ℝ → ℝ}

theorem Correspondence.composed (h : Correspondence f) : Composed f := by
  obtain ⟨X,W,C,ξ,η,b,hX,hC,hξ,hη,hb,hi,ht,hn⟩ := h
  let A := Sphere.forward X W C
  have hf : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ∈ Ioo 0 b := ht (Ioo_mem_nhdsGT hb)
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), A (ξ t) = η (f t) ∧ η (f t) ≠ 0 := by
    filter_upwards [hn] with t hn
    refine ⟨hC.intrinsic.forward_eq hX.intrinsic hn,fun he => ?_⟩
    have hh : η (f t) ∈ sphere := hC.2.1 hn.2.1
    rw [he] at hh
    simp [sphere,dot] at hh
  refine ⟨X,W,C,A,ξ,η,b,hX,hC,.inl (forward_eq hX hC).symm,hξ,hη,hb,hi,ht,?_,?_⟩
  · filter_upwards [hu,hf] with t hu hf
    rw [hu.1]
    exact ⟨hu.2,mem_image_of_mem η hf⟩
  filter_upwards [hu,hf] with t hu hf
  change f t = Function.invFunOn η (Ioo 0 b) (A (ξ t))
  rw [hu.1]
  exact (hi.leftInvOn_invFunOn hf).symm

theorem coordinates.correspondence (h : coordinates A ξ η b f)
    (hX : AnalyticField X) (hC : Sections W C) (hA : graph univ A = forwardGraph X W C) :
    Correspondence f := by
  obtain ⟨hξ,hη,hb,hi,ht,hr,hf⟩ := h
  refine ⟨X,W,C,ξ,η,b,hX,hC,hξ,hη,hb,hi,ht,?_⟩
  filter_upwards [hr,hf] with t hr hf
  have hy : η (f t) = A (ξ t) := by
    rw [hf]
    exact Function.invFunOn_eq hr.2
  rw [hy]
  have he : (ξ t,A (ξ t)) ∈ forwardGraph X W C := by
    rw [← hA]
    exact ⟨mem_univ _,rfl⟩
  exact he.resolve_right (fun h => hr.1 h.2)

theorem Composed.correspondence (h : Composed f) : Correspondence f := by
  obtain ⟨X,W,C,A,ξ,η,b,hX,hC,he | he,hf⟩ := h
  · exact hf.correspondence hX hC he
  exact hf.correspondence hX.neg hC (he.trans (backward_eq hX))

end Speissegger.Question

namespace Speissegger
set_option autoImplicit false

theorem composition_identification : Question.CompositionEquivalence := by
  refine ⟨fun _ => ⟨fun h => h.composed,fun h => h.correspondence⟩,?_⟩
  intro X W C A ξ η b f hX hC he hf
  apply hf.correspondence hX hC
  rcases he with h | ⟨hs,h⟩
  · exact h.trans (leaf_identification.2 X W C hX hC).2
  exact h.trans (signed_identification X W C hX hC hs).2

end Speissegger
