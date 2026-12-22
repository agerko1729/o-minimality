module

public import Speissegger.QuestionAdapted
public import Speissegger.Answer.Sphere

/-! # The unreflected stereographic chart -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Question
set_option autoImplicit false


def axis : Space := ((1,0),0)
def flip : Plane →L[ℝ] Plane :=
  (-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem axis_mem : axis ∈ sphere := by simp [axis,sphere,dot]

theorem reflect_axis (p : Space) : reflect axis p = ((-p.1.1,p.1.2),p.2) := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp [reflect,axis,dot] <;> ring

theorem pole_axis : pole axis = omitted := by simp [pole,reflect_axis,omitted]

theorem flip_eq (z : Plane) : flip z = (-z.1,z.2) := rfl

theorem flip_flip (z : Plane) : flip (flip z) = z := by simp [flip_eq]

theorem from_axis (z : Plane) : fromChart axis (flip z) = liftPoint z := by
  simp [fromChart,flip_eq,reflect_axis,liftPoint,neg_div]

theorem into_axis (p : Space) : intoChart axis p = flip (position p) := by
  simp [intoChart,reflect_axis,flip_eq,position,neg_div]

theorem axis_visible (z : Plane) : liftPoint z ∈ Sphere.visible axis := by
  rw [← from_axis]
  exact Sphere.paint_visible axis_mem (flip z)

theorem position_eq : position = flip ∘ intoChart axis := by
  funext p
  simp only [Function.comp_apply,into_axis,flip_flip]

theorem chart_flip (X : Space → Space) (z : Plane) :
    chartVelocity axis X (flip z) = flip (planeField X z) := by
  unfold planeField chartVelocity
  rw [position_eq,from_axis]
  have hd : DifferentiableAt ℝ (intoChart axis) (liftPoint z) :=
    (Sphere.analytic_read axis_mem (axis_visible z)).differentiableAt
  rw [fderiv_comp _ flip.differentiableAt hd,flip.fderiv]
  exact (flip_flip _).symm

theorem plane_field_allowed (X : Space → Space) (hX : AnalyticField X)
    (k : ℕ) (e : (Fin k → ℝ) →L[ℝ] Plane × Plane) :
    e ⁻¹' graph univ (planeField X) ∈ fields k := by
  let u := (flip.comp (ContinuousLinearMap.fst ℝ Plane Plane)).prod
    (flip.comp (ContinuousLinearMap.snd ℝ Plane Plane))
  refine ⟨X,hX,.inr ⟨axis,axis_mem,u.comp e,?_⟩⟩
  ext z
  change (e z).1 ∈ univ ∧ planeField X (e z).1 = (e z).2 ↔
    flip (e z).1 ∈ univ ∧ chartVelocity axis X (flip (e z).1) = flip (e z).2
  have hf : Function.Injective flip := (show Function.Involutive flip from flip_flip).injective
  simp only [mem_univ,true_and,chart_flip,hf.eq_iff]

theorem Described.lift {A : Set Plane} (h : Described A) : Region (liftPoint '' A) := by
  have he : liftPoint '' A = fromChart axis '' (flip '' A) := by
    rw [← image_comp,show fromChart axis ∘ flip = liftPoint from funext from_axis]
  rw [he]
  apply Region.chart axis_mem
  obtain ⟨k,T,e,ht,rfl⟩ := h
  exact ⟨k,T,flip.comp e,ht,(image_comp flip e T).symm⟩

end Speissegger.Question
