module

public import Speissegger.Answer.PlaneChart
public import Speissegger.AnswerComposition

/-! # Lifting an adapted family of ordinary planar cells to the sphere -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


variable {X : Space → Space} {T A : Set Plane} {G : Set (Set Plane)}

theorem lift_subset (A : Set Plane) : liftPoint '' A ⊆ sphere := by
  rintro _ ⟨z,_,rfl⟩
  exact Sphere.embed_mem _

theorem position_lift (z : Plane) : position (liftPoint z) = z := Sphere.project_embed z

def lift_homeo (A : Set Plane) : A ≃ₜ (liftPoint '' A : Set Space) where
  toFun z := ⟨liftPoint z.val,mem_image_of_mem _ z.property⟩
  invFun p := ⟨position p.val,by
    obtain ⟨z,hz,he⟩ := p.property
    rwa [← he,position_lift]⟩
  left_inv z := Subtype.ext (position_lift z.val)
  right_inv p := by
    obtain ⟨z,_,he⟩ := p.property
    apply Subtype.ext
    change liftPoint (position p.val) = p.val
    rw [← he,position_lift]
  continuous_toFun := by
    have hc : Continuous liftPoint :=
      continuous_iff_continuousAt.mpr fun _ => (Sphere.analytic_embed analyticAt_id).continuousAt
    exact (hc.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := by
    have hc : ContinuousOn position (liftPoint '' A) := by
      rw [position_eq]
      rintro _ ⟨z,_,rfl⟩
      exact (flip.continuous.continuousAt.comp
        (Sphere.analytic_read axis_mem (axis_visible z)).continuousAt).continuousWithinAt
    exact hc.domRestrict.subtype_mk _

theorem lift_disjoint (hd : Disjoint T A) (w : Bool) : Disjoint (gates T w) (liftPoint '' A) := by
  apply disjoint_left.mpr
  rintro _ hp ⟨z,hz,rfl⟩
  have hf : liftPoint z ∈ liftPoint '' T := by
    cases w
    · exact hp
    exact (mem_insert_iff.mp hp).resolve_left (Sphere.embed_ne z)
  obtain ⟨t,ht,he⟩ := hf
  have htz : t = z := (show Function.LeftInverse position liftPoint from position_lift).injective he
  exact disjoint_left.mp hd ht (htz.symm ▸ hz)

theorem Adapted.sections (h : Adapted X T G) (w : Bool) :
    Sections (gates T w) (interiors G) := by
  refine ⟨?_,?_,h.2.1.image _,?_,?_⟩
  · cases w
    · exact h.1.lift
    rw [gates,ite_eq_left rfl,insert_eq]
    exact Region.union (Region.point _) h.1.lift
  · cases w
    · exact lift_subset T
    exact insert_subset (by simp [sphere,dot,omitted]) (lift_subset T)
  · rintro _ ⟨A,hA,rfl⟩
    obtain ⟨hd,_,he,_,_⟩ := h.2.2 A hA
    refine ⟨lift_subset A,hd.lift,?_⟩
    rcases he with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact .inl ⟨e.trans (lift_homeo A)⟩
    exact .inr ⟨e.trans (lift_homeo A)⟩
  rintro _ ⟨A,hA,rfl⟩
  exact lift_disjoint (h.2.2 A hA).2.1 w

theorem lift_sign (hf : unchanging A (fun z => (planeField X z).1))
    (hg : unchanging A (fun z => (planeField X z).2)) : signCell X (liftPoint '' A) := by
  have he (z) : chartVelocity axis X (intoChart axis (liftPoint z)) = flip (planeField X z) := by
    rw [into_axis,position_lift,chart_flip]
  refine ⟨axis,axis_mem,?_,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact (axis_visible z).2
  · rcases hf with h | h
    · right
      rintro _ ⟨z,hz,rfl⟩
      change (chartVelocity axis X (intoChart axis (liftPoint z))).1 ≤ 0
      rw [he,flip_eq]
      exact neg_nonpos.mpr (h z hz)
    left
    rintro _ ⟨z,hz,rfl⟩
    change 0 ≤ (chartVelocity axis X (intoChart axis (liftPoint z))).1
    rw [he,flip_eq]
    exact neg_nonneg.mpr (h z hz)
  rcases hg with h | h
  · left
    rintro _ ⟨z,hz,rfl⟩
    change 0 ≤ (chartVelocity axis X (intoChart axis (liftPoint z))).2
    rw [he,flip_eq]
    exact h z hz
  right
  rintro _ ⟨z,hz,rfl⟩
  change (chartVelocity axis X (intoChart axis (liftPoint z))).2 ≤ 0
  rw [he,flip_eq]
  exact h z hz

theorem Adapted.signs (h : Adapted X T G) : ∀ H ∈ interiors G, signCell X H := by
  rintro _ ⟨A,hA,rfl⟩
  obtain ⟨_,_,_,hf,hg⟩ := h.2.2 A hA
  exact lift_sign hf hg

end Speissegger.Question

namespace Speissegger
set_option autoImplicit false

theorem adapted_identification : Question.AdaptedEquivalence := by
  intro X hX
  refine ⟨Question.plane_field_allowed X hX,fun T G h w => ?_⟩
  have hc := h.sections w
  have he := (signed_identification X _ _ hX hc h.signs).2
  refine ⟨hc,h.signs,he,fun d k e => ?_⟩
  rw [he,Question.backward_eq hX]
  exact ⟨.inl (.inr ⟨X,_,_,e,hX,hc,rfl⟩),.inl (.inr ⟨-X,_,_,e,hX.neg,hc,rfl⟩)⟩

end Speissegger
