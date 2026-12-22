module

public import Speissegger.Example.Shape
public import Speissegger.Example.Curve
public import Speissegger.AnswerAdapted

/-! # The full saddle-node correspondence on the open unit interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Example
open Question
set_option autoImplicit false


theorem adapted : Adapted node sides {square} := by
  refine ⟨sides_described,finite_singleton _,?_⟩
  rintro A hA
  rw [mem_singleton_iff.mp hA]
  refine ⟨square_described,disjoint_square,Or.inl square_homeo,.inl ?_,.inr ?_⟩
  · intro z _
    change 0 ≤ (planeField node z).1
    rw [chart_node]
    exact mul_nonneg (gain_pos z).le (sq_nonneg z.1)
  intro z hz
  change (planeField node z).2 ≤ 0
  rw [chart_node]
  exact mul_nonpos_of_nonneg_of_nonpos (gain_pos z).le (neg_nonpos.mpr hz.2.1.le)

theorem lift_injective : Function.Injective liftPoint :=
  (show Function.LeftInverse position liftPoint from position_lift).injective

theorem successor {t : ℝ} (ht : t ∈ unit) :
    next node (gates sides false) (interiors {square}) (entry t) (exit (transit t)) := by
  have hx : entry t ∈ gates sides false :=
    mem_image_of_mem _ (show (t,1) ∈ sides from .inl ⟨ht,rfl⟩)
  have hy : exit (transit t) ∈ gates sides false :=
    mem_image_of_mem _ (show (1,transit t) ∈ sides from .inr ⟨rfl,transit_unit ht⟩)
  have hn : entry t ≠ exit (transit t) := fun he => ht.2.ne (congrArg Prod.fst (lift_injective he))
  have hl : Tendsto (curve t) (leftEnd (some t)) (𝓝 (entry t)) := by
    rw [← curve_start]
    exact (curve_deriv t ht.1).continuousAt.continuousWithinAt
  have hr : Tendsto (curve t) (rightEnd (some 1)) (𝓝 (exit (transit t))) := by
    rw [← curve_end ht.1]
    exact (curve_deriv t zero_lt_one).continuousAt.continuousWithinAt
  refine ⟨hx,hy,hn,liftPoint '' square,⟨square,rfl,rfl⟩,?_⟩
  exact (oriented_curve ht.1).passage (a := some t) (b := some 1)
    (nonempty_Ioo.mpr ht.2) (lift_subset square) (Sphere.embed_mem (t,1))
    (Sphere.embed_mem (1,transit t)) (regular (z := (t,1)) ht.1)
    (regular (z := (1,transit t)) zero_lt_one) hl hr

theorem correspondence : Correspondence transit := by
  refine ⟨node,_,_,entry,exit,1,analytic_node,adapted.sections false,?_,?_,zero_lt_one,?_,
    transit_limit,?_⟩
  · exact Sphere.analytic_embed (analyticAt_id.prod analyticAt_const)
  · exact Sphere.analytic_embed (analyticAt_const.prod analyticAt_id)
  · intro x _ y _ he
    exact congrArg Prod.snd (lift_injective he)
  exact eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ ht => successor ht

end Speissegger.Example

namespace Speissegger
open Example
set_option autoImplicit false

theorem saddle_node : Example.SaddleNode := by
  refine ⟨analytic_node,fun z => ⟨gain_pos z,chart_node z⟩,adapted,?_,correspondence,flat,no_extension⟩
  intro t ht
  have h := successor ht
  exact ⟨transit_unit ht,h,(h.leaf analytic_node (adapted.sections false)).oriented⟩

end Speissegger
