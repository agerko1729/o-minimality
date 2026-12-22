module

public import Speissegger.Recovery.SphereStereo
public import Speissegger.Recovery.SphereRational

@[expose] public section

/-!
# A rational compactification compatible with a monotone coordinate

For the stereographic point (x,y) corresponding to (u,v) in the
square, the factor 1+x²+y² is a square of a rational function.
The stereographic embedding therefore extends analytically across
every corner, as does the pulled-back field after positive rescaling.
-/

noncomputable section
open Set Dulac Hilbert16

namespace Speissegger.Sphere

set_option autoImplicit false

def low (z : Plane) := a z.1 * a z.2
def high (z : Plane) := b z.1 * b z.2
def num (z : Plane) : Plane := (2*z.1*a z.2,2*z.2*b z.1)
def cap (z : Plane) : Space :=
  ((2*(num z).1*low z/(high z)^2,2*(num z).2*low z/(high z)^2),1-2*(low z)^2/(high z)^2)
def rate (z : Plane) := 2*(low z)^3/(high z)^2
def scaledVel (z : Plane) (w : Space) : Plane :=
  (low z*w.1.1+(num z).1*w.2, low z*w.1.2+(num z).2*w.2)

variable {z : Plane}

theorem low_pos (h : z ∈ box) : 0 < low z := by
  obtain ⟨hu,hv⟩ := (Recovery.mem_plane_ball _ _).mp h
  exact mul_pos (apos hu) (apos hv)

theorem high_pos (z : Plane) : 0 < high z := mul_pos (bpos _) (bpos _)

theorem rate_pos (z : Plane) (h : z ∈ box) : 0 < rate z :=
  div_pos (mul_pos (by norm_num) (pow_pos (low_pos h) _)) (pow_pos (high_pos z) _)

theorem triangle_identity (z : Plane) :
    (low z)^2+(num z).1^2+(num z).2^2=(high z)^2 := by
  dsimp [low,high,num,a,b]
  ring

theorem cap_mem (z : Plane) : cap z ∈ globe := by
  change dot (cap z) (cap z) = 1
  dsimp [dot,cap]
  field_simp [(high_pos z).ne']
  linear_combination 4*(low z)^2*triangle_identity z

theorem view_ratio (h : z ∈ box) :
    view z = ((num z).1/low z,(num z).2/low z) := by
  obtain ⟨hu,hv⟩ := (Recovery.mem_plane_ball _ _).mp h
  apply Prod.ext <;> dsimp [view,wide,scale,num,low] <;> field_simp [(apos hu).ne',(apos hv).ne']

theorem size_view (h : z ∈ box) : size (view z) = (high z)^2/(low z)^2 := by
  rw [view_ratio h]
  dsimp [size]
  field_simp [(low_pos h).ne']
  linear_combination triangle_identity z

theorem embed_view (h : z ∈ box) : embed (view z) = cap z := by
  rw [embed,size_view h,view_ratio h]
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> dsimp [cap] <;>
    field_simp [(high_pos z).ne',(low_pos h).ne']

theorem scaled_velocity (h : z ∈ box) (w : Space) :
    scaledVel z w = rate z • velocity (view z) w := by
  rw [velocity,size_view h,view_ratio h]
  apply Prod.ext <;> dsimp [scaledVel,rate] <;>
    field_simp [(high_pos z).ne',(low_pos h).ne']

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : E → Plane} {r : E → Space} {m : E}

theorem analytic_low (hf : AnalyticAt ℝ f m) : AnalyticAt ℝ (fun x => low (f x)) m :=
  ((a_analytic _).comp (analyticAt_fst.comp hf)).mul ((a_analytic _).comp (analyticAt_snd.comp hf))

theorem analytic_high (hf : AnalyticAt ℝ f m) : AnalyticAt ℝ (fun x => high (f x)) m :=
  ((b_analytic _).comp (analyticAt_fst.comp hf)).mul ((b_analytic _).comp (analyticAt_snd.comp hf))

theorem analytic_num (hf : AnalyticAt ℝ f m) : AnalyticAt ℝ (fun x => num (f x)) m := by
  have h := analyticAt_fst.comp hf
  have k := analyticAt_snd.comp hf
  exact ((analyticAt_const.mul h).mul ((a_analytic _).comp k)).prod
    ((analyticAt_const.mul k).mul ((b_analytic _).comp h))

theorem analytic_cap (hf : AnalyticAt ℝ f m) : AnalyticAt ℝ (fun x => cap (f x)) m := by
  have hd := (analytic_high hf).pow 2
  have hn := pow_ne_zero 2 (high_pos (f m)).ne'
  have hl := analytic_low hf
  have hp := analytic_num hf
  have hx := analyticAt_fst.comp hp
  have hy := analyticAt_snd.comp hp
  exact ((((analyticAt_const.mul hx).mul hl).div hd hn).prod
    (((analyticAt_const.mul hy).mul hl).div hd hn)).prod
    (analyticAt_const.sub ((analyticAt_const.mul (hl.pow 2)).div hd hn))

theorem rate_continuous : Continuous rate := by
  have h (x : Plane) : AnalyticAt ℝ rate x :=
    (analyticAt_const.mul ((analytic_low analyticAt_id).pow 3)).div
      ((analytic_high analyticAt_id).pow 2) (pow_ne_zero _ (high_pos x).ne')
  exact continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt)

theorem analytic_scaledVel (hf : AnalyticAt ℝ f m) (hr : AnalyticAt ℝ r m) :
    AnalyticAt ℝ (fun x => scaledVel (f x) (r x)) m := by
  have h := analytic_low hf
  have ht := analytic_num hf
  have hp := analyticAt_fst.comp hr
  have hv := analyticAt_snd.comp hr
  exact ((h.mul (analyticAt_fst.comp hp)).add ((analyticAt_fst.comp ht).mul hv)).prod
    ((h.mul (analyticAt_snd.comp hp)).add ((analyticAt_snd.comp ht).mul hv))

theorem analytic_pull (hf : AnalyticAt ℝ f m) (hg : AnalyticAt ℝ g m) :
    AnalyticAt ℝ (fun x => pull (f x) (g x)) m := by
  have hu := analyticAt_fst.comp hf
  have hv := analyticAt_snd.comp hf
  have au := (a_analytic _).comp hu
  have av := (a_analytic _).comp hv
  have bu := (b_analytic _).comp hu
  have bv := (b_analytic _).comp hv
  have hx := analyticAt_fst.comp hg
  have hy := analyticAt_snd.comp hg
  have hp := bpos (f m).1
  have hq := bpos (f m).2
  have hd : 2*b (f m).1 ≠ 0 := by positivity
  have he : 2*b (f m).1*b (f m).2 ≠ 0 := by positivity
  exact (((au.pow 2).div (analyticAt_const.mul bu) hd).mul hx).prod
    (((au.mul av).div ((analyticAt_const.mul bu).mul bv) he).mul
      ((av.mul hy).sub ((((analyticAt_const.mul hu).mul hv).mul hx).div bu hp.ne')))

end Speissegger.Sphere
