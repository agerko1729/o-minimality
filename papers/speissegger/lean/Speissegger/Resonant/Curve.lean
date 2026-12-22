module

public import Speissegger.Resonant.Field
public import Speissegger.Resonant.Log
public import Speissegger.Example.Curve

/-! # Explicit trajectories of the lifted saddle -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Resonant
open Question
set_option autoImplicit false


def factor (t s : ℝ) := 1+t*(Real.log s-Real.log t)
def path (t s : ℝ) : Plane := (s,t/(s*factor t s))
def curve (t s : ℝ) := liftPoint (path t s)
def speed (t s : ℝ) := 1/(gain (path t s)*s)

theorem factor_one {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) : 1 ≤ factor t s :=
  le_add_of_nonneg_right (mul_nonneg ht.le (sub_nonneg.mpr (Real.log_le_log ht hs)))

theorem path_square {t s : ℝ} (ht : 0 < t) (hs : s ∈ Ioo t 1) : path t s ∈ square := by
  have hp := ht.trans hs.1
  have hg : s ≤ s*factor t s := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (factor_one ht hs.1.le) hp.le
  exact ⟨⟨hp,hs.2⟩,div_pos ht (hp.trans_le hg),(div_lt_one (hp.trans_le hg)).mpr (hs.1.trans_le hg)⟩

theorem curve_start {t : ℝ} (ht : 0 < t) : curve t t = entry t := by
  simp [curve,path,entry,factor,ht.ne']

theorem curve_end (t : ℝ) : curve t 1 = exit (transit t) := by
  simp [curve,path,exit,transit,factor,sub_eq_add_neg]

theorem path_deriv {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    HasDerivAt (path t) (1,-(path t s).2*(1+s*(path t s).2)/s) s := by
  have hn : s ≠ 0 := (ht.trans_le hs).ne'
  have hf : factor t s ≠ 0 := (zero_lt_one.trans_le (factor_one ht hs)).ne'
  have hd : HasDerivAt (factor t) (t/s) s := by
    apply ((((Real.hasDerivAt_log hn).sub_const (Real.log t)).const_mul t).const_add 1).congr_deriv
    exact (div_eq_mul_inv _ _).symm
  have hy : HasDerivAt (fun x : ℝ => t/(x*factor t x)) (-(path t s).2*(1+s*(path t s).2)/s) s := by
    apply ((hasDerivAt_const s t).div ((hasDerivAt_id' s).mul hd) (mul_ne_zero hn hf)).congr_deriv
    dsimp [path]
    field_simp
    ring
  exact (hasDerivAt_id' s).prodMk hy

theorem speed_pos {t s : ℝ} (hs : 0 < s) : 0 < speed t s :=
  one_div_pos.mpr (mul_pos (gain_pos _) hs)

theorem speed_continuous {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) : ContinuousAt (speed t) s := by
  have h : ContinuousAt gain (path t s) :=
    (continuousAt_const.sub (Sphere.analytic_embed analyticAt_id).continuousAt.snd).pow 3
  exact continuousAt_const.div ((h.comp (path_deriv ht hs).continuousAt).mul continuousAt_id)
    (mul_pos (gain_pos _) (ht.trans_le hs)).ne'

theorem curve_deriv {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) :
    HasDerivAt (curve t) (speed t s • field (curve t s)) s := by
  let z := path t s
  have hn := (ht.trans_le hs).ne'
  have hp : HasDerivAt (path t) (Sphere.velocity z (speed t s • field (liftPoint z))) s := by
    rw [Example.velocity_smul,← Example.ordinary_velocity,chart_field,smul_smul]
    have hsg : speed t s * gain z = 1/s := by
      change 1 / (gain z * s) * gain z = 1 / s
      field_simp [(gain_pos z).ne']
    rw [hsg]
    apply (path_deriv ht hs).congr_deriv
    apply Prod.ext
    · exact (one_div_mul_cancel hn).symm
    change -(path t s).2 * (1+s*(path t s).2) / s = 1/s * (-(path t s).2 * (1+s*(path t s).2))
    ring
  have hg : dot (liftPoint z) (speed t s • field (liftPoint z)) = 0 := by
    calc
      _ = speed t s * dot (liftPoint z) (field (liftPoint z)) := by dsimp [dot]; ring
      _ = 0 := by rw [tangent (liftPoint z) (Sphere.embed_mem z),mul_zero]
  exact Sphere.embed_deriv hp hg

theorem oriented_curve {t : ℝ} (ht : 0 < t) :
    oriented field (liftPoint '' square) (Ioo t 1) (curve t) := by
  refine ⟨speed t,fun _ hs => (speed_continuous ht hs.1.le).continuousWithinAt,?_⟩
  intro s hs
  have hp := ht.trans hs.1
  exact ⟨speed_pos hp,curve_deriv ht hs.1.le,regular (z := path t s) hp,
    mem_image_of_mem _ (path_square ht hs)⟩

end Speissegger.Resonant
