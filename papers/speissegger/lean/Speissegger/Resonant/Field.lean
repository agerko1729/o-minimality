module

public import Speissegger.Resonant.Question
public import Speissegger.Example.Field

/-! # The spherical polynomial lift of the resonant saddle -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Resonant
open Question
set_option autoImplicit false


theorem tangent (p : Space) (hp : p ∈ sphere) : dot p (field p) = 0 := by
  have he : dot p (field p) = (1-dot p p) *
      (p.1.1*((1-p.2)^2*p.1.1)+p.1.2*(-p.1.2*((1-p.2)^2+p.1.1*p.1.2))) := by
    dsimp [dot,field]
    ring
  change dot p p = 1 at hp
  rw [he,hp,sub_self,zero_mul]

theorem analytic_field : AnalyticField field := by
  apply ambientField.intrinsic
  refine ⟨tangent,field,fun _ _ => rfl,?_⟩
  intro s _
  have hp : AnalyticAt ℝ (fun s : Space => s.1.1) s := analyticAt_fst.comp analyticAt_fst
  have hq : AnalyticAt ℝ (fun s : Space => s.1.2) s := analyticAt_snd.comp analyticAt_fst
  have hd : AnalyticAt ℝ (fun s : Space => 1-s.2) s := analyticAt_const.sub analyticAt_snd
  have hA := (hd.pow 2).mul hp
  have hB := hq.neg.mul ((hd.pow 2).add (hp.mul hq))
  have hh := (hp.mul hA).add (hq.mul hB)
  exact (((hd.mul hA).sub (hp.mul hh)).prod ((hd.mul hB).sub (hq.mul hh))).prod (hd.mul hh)

theorem gain_pos (z : Plane) : 0 < gain z := by
  have h := div_pos (show (0:ℝ)<2 by norm_num) (Sphere.size_pos z)
  unfold gain
  apply pow_pos
  change 0 < 1-(1-2/Sphere.size z)
  linarith

theorem chart_field (z : Plane) : planeField field z = gain z • (z.1,-z.2*(1+z.1*z.2)) := by
  rw [Example.ordinary_velocity]
  change Sphere.velocity z (field (Sphere.embed z)) =
    (1-(Sphere.embed z).2)^3 • (z.1,-z.2*(1+z.1*z.2))
  apply Prod.ext <;> dsimp [Sphere.velocity,field,Sphere.embed] <;>
    field_simp [(Sphere.size_pos z).ne'] <;> ring

theorem regular {z : Plane} (hz : 0 < z.1) : field (liftPoint z) ≠ 0 := by
  have he := chart_field z
  intro hn
  rw [planeField,hn,map_zero] at he
  have h : 0 = gain z * z.1 := congrArg Prod.fst he
  exact (mul_pos (gain_pos _) hz).ne h

end Speissegger.Resonant
