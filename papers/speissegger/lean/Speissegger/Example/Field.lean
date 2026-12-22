module

public import Speissegger.Example.Question
public import Speissegger.Answer.Orientation
public import Speissegger.Answer.PlaneChart

/-! # The spherical polynomial lift of the saddle-node -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Example
open Question
set_option autoImplicit false


theorem tangent (p : Space) (hp : p ∈ sphere) : dot p (node p) = 0 := by
  have he : dot p (node p) = (1-dot p p) * (p.1.1*p.1.1^2+p.1.2*(-(1-p.2)*p.1.2)) := by
    dsimp [dot,node]
    ring
  change dot p p = 1 at hp
  rw [he,hp,sub_self,zero_mul]

theorem analytic_node : AnalyticField node := by
  apply ambientField.intrinsic
  refine ⟨tangent,node,fun _ _ => rfl,?_⟩
  intro s _
  have hp : AnalyticAt ℝ (fun s : Space => s.1.1) s := analyticAt_fst.comp analyticAt_fst
  have hq : AnalyticAt ℝ (fun s : Space => s.1.2) s := analyticAt_snd.comp analyticAt_fst
  have hd : AnalyticAt ℝ (fun s : Space => 1-s.2) s := analyticAt_const.sub analyticAt_snd
  have hA := hp.pow 2
  have hB := hd.neg.mul hq
  have hh := (hp.mul hA).add (hq.mul hB)
  exact (((hd.mul hA).sub (hp.mul hh)).prod ((hd.mul hB).sub (hq.mul hh))).prod (hd.mul hh)

theorem ordinary_velocity (X : Space → Space) (z : Plane) :
    planeField X z = Sphere.velocity z (X (liftPoint z)) := by
  let p := liftPoint z
  let γ := fun t : ℝ => t • X p + p
  have he : γ 0 = p := by simp [γ]
  have hd : HasDerivAt γ (X p) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (X p)).add_const p
  have hc : DifferentiableAt ℝ position (γ 0) := by
    rw [position_eq,he]
    exact flip.differentiableAt.comp p (Sphere.analytic_read axis_mem (axis_visible z)).differentiableAt
  have hh := (hc.hasFDerivAt.comp_hasDerivAt 0 hd).unique
    (Sphere.project_deriv hd (he.symm ▸ Sphere.embed_mem z) (he.symm ▸ Sphere.embed_ne z))
  rw [he,show Sphere.project p = z from Sphere.project_embed z] at hh
  exact hh

theorem gain_pos (z : Plane) : 0 < gain z :=
  sq_pos_of_ne_zero (Sphere.nonpole (Sphere.embed_mem z) (Sphere.embed_ne z))

theorem chart_node (z : Plane) : planeField node z = gain z • (z.1^2,-z.2) := by
  rw [ordinary_velocity]
  change Sphere.velocity z (node (Sphere.embed z)) = (1-(Sphere.embed z).2)^2 • (z.1^2,-z.2)
  apply Prod.ext <;> dsimp [Sphere.velocity,node,Sphere.embed] <;>
    field_simp [(Sphere.size_pos z).ne'] <;> ring

theorem regular {z : Plane} (hz : 0 < z.1) : node (liftPoint z) ≠ 0 := by
  have he := chart_node z
  intro hn
  rw [planeField,hn,map_zero] at he
  have h : 0 = gain z * z.1^2 := congrArg Prod.fst he
  exact (mul_pos (gain_pos _) (sq_pos_of_pos hz)).ne h

end Speissegger.Example
