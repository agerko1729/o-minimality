module

public import Speissegger.Example.Field
public import Speissegger.Example.Flat

/-! # Explicit trajectories with a positive change of speed -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Example
open Question
set_option autoImplicit false


def path (t s : ℝ) : Plane := (s,Real.exp (1/s-1/t))
def curve (t s : ℝ) := liftPoint (path t s)
def speed (t s : ℝ) := 1 / (gain (path t s)*s^2)

theorem path_square {t s : ℝ} (ht : 0 < t) (hs : s ∈ Ioo t 1) : path t s ∈ square := by
  refine ⟨⟨ht.trans hs.1,hs.2⟩,Real.exp_pos _,?_⟩
  exact Real.exp_lt_one_iff.mpr (sub_neg.mpr (one_div_lt_one_div_of_lt ht hs.1))

theorem curve_start (t : ℝ) : curve t t = entry t := by simp [curve,path,entry]

theorem curve_end {t : ℝ} (ht : 0 < t) : curve t 1 = exit (transit t) := by
  simp [curve,path,exit,transit_formula ht]

theorem path_deriv (t : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (path t) (1,-(path t s).2/s^2) s := by
  have hv := ((hasDerivAt_const s (1:ℝ)).div (hasDerivAt_id' s) hs.ne').sub_const (1/t)
  have hy : HasDerivAt (fun x : ℝ => Real.exp (1/x-1/t)) (-(path t s).2/s^2) s := by
    apply hv.exp.congr_deriv
    dsimp [path]
    ring
  exact (hasDerivAt_id' s).prodMk hy

theorem speed_pos (t : ℝ) {s : ℝ} (hs : 0 < s) : 0 < speed t s :=
  one_div_pos.mpr (mul_pos (gain_pos _) (sq_pos_of_pos hs))

theorem speed_continuous (t : ℝ) {s : ℝ} (hs : 0 < s) : ContinuousAt (speed t) s := by
  have h : ContinuousAt gain (path t s) :=
    (continuousAt_const.sub (Sphere.analytic_embed analyticAt_id).continuousAt.snd).pow 2
  exact continuousAt_const.div ((h.comp (path_deriv t hs).continuousAt).mul (continuousAt_id.pow 2))
    (mul_pos (gain_pos _) (sq_pos_of_pos hs)).ne'

lemma velocity_smul (z : Plane) (a : ℝ) (w : Space) :
    Sphere.velocity z (a • w) = a • Sphere.velocity z w := by
  apply Prod.ext <;> dsimp [Sphere.velocity] <;> ring

theorem curve_deriv (t : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (curve t) (speed t s • node (curve t s)) s := by
  let z := path t s
  have hp : HasDerivAt (path t) (Sphere.velocity z (speed t s • node (liftPoint z))) s := by
    rw [velocity_smul,← ordinary_velocity,chart_node,smul_smul]
    have hsg : speed t s * gain z = 1/s^2 := by
      change 1 / (gain z * s^2) * gain z = 1 / s^2
      field_simp [(gain_pos z).ne',hs.ne']
    rw [hsg]
    apply (path_deriv t hs).congr_deriv
    apply Prod.ext <;> dsimp [z,path] <;> field_simp [hs.ne']
  have ht : dot (liftPoint z) (speed t s • node (liftPoint z)) = 0 := by
    calc
      _ = speed t s * dot (liftPoint z) (node (liftPoint z)) := by dsimp [dot]; ring
      _ = 0 := by rw [tangent (liftPoint z) (Sphere.embed_mem z),mul_zero]
  exact Sphere.embed_deriv hp ht

theorem oriented_curve {t : ℝ} (ht : 0 < t) :
    oriented node (liftPoint '' square) (Ioo t 1) (curve t) := by
  refine ⟨speed t,fun _ hs => (speed_continuous t (ht.trans hs.1)).continuousWithinAt,?_⟩
  intro s hs
  have hp := ht.trans hs.1
  exact ⟨speed_pos t hp,curve_deriv t hp,regular (z := path t s) hp,
    mem_image_of_mem _ (path_square ht hs)⟩

end Speissegger.Example
