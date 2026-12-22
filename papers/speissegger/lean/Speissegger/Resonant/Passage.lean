module

public import Speissegger.Example.SaddleNode
public import Speissegger.Resonant.Curve
public import Speissegger.AnswerAdapted

/-! # The full resonant saddle correspondence on the open unit interval -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Resonant
open Question
set_option autoImplicit false


theorem adapted : Adapted field sides {square} := by
  refine ⟨Example.sides_described,finite_singleton _,?_⟩
  rintro A hA
  rw [mem_singleton_iff.mp hA]
  refine ⟨Example.square_described,Example.disjoint_square,Or.inl Example.square_homeo,.inl ?_,.inr ?_⟩
  · intro z hz
    change 0 ≤ (planeField field z).1
    rw [chart_field]
    exact mul_nonneg (gain_pos z).le hz.1.1.le
  intro z hz
  change (planeField field z).2 ≤ 0
  rw [chart_field]
  apply mul_nonpos_of_nonneg_of_nonpos (gain_pos z).le
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.2.1.le)
    (add_nonneg zero_le_one (mul_nonneg hz.1.1.le hz.2.1.le))


theorem successor {t : ℝ} (ht : t ∈ unit) :
    next field (gates sides false) (interiors {square}) (entry t) (exit (transit t)) := by
  have hx : entry t ∈ gates sides false :=
    mem_image_of_mem _ (show (t,1) ∈ sides from .inl ⟨ht,rfl⟩)
  have hy : exit (transit t) ∈ gates sides false :=
    mem_image_of_mem _ (show (1,transit t) ∈ sides from .inr ⟨rfl,transit_unit ht⟩)
  have hn : entry t ≠ exit (transit t) := fun he => ht.2.ne (congrArg Prod.fst (Example.lift_injective he))
  have hl : Tendsto (curve t) (leftEnd (some t)) (𝓝 (entry t)) := by
    rw [← curve_start ht.1]
    exact (curve_deriv ht.1 le_rfl).continuousAt.continuousWithinAt
  have hr : Tendsto (curve t) (rightEnd (some 1)) (𝓝 (exit (transit t))) := by
    rw [← curve_end t]
    exact (curve_deriv ht.1 ht.2.le).continuousAt.continuousWithinAt
  refine ⟨hx,hy,hn,liftPoint '' square,⟨square,rfl,rfl⟩,?_⟩
  exact (oriented_curve ht.1).passage (a := some t) (b := some 1)
    (nonempty_Ioo.mpr ht.2) (lift_subset square) (Sphere.embed_mem (t,1))
    (Sphere.embed_mem (1,transit t)) (regular (z := (t,1)) ht.1)
    (regular (z := (1,transit t)) zero_lt_one) hl hr

theorem correspondence : Correspondence transit := by
  refine ⟨field,_,_,entry,exit,1,analytic_field,adapted.sections false,?_,?_,zero_lt_one,?_,
    transit_limit,?_⟩
  · exact Sphere.analytic_embed (analyticAt_id.prod analyticAt_const)
  · exact Sphere.analytic_embed (analyticAt_const.prod analyticAt_id)
  · intro x _ y _ he
    exact congrArg Prod.snd (Example.lift_injective he)
  exact eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ ht => successor ht

end Speissegger.Resonant
