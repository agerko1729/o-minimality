module

public import Speissegger.Recovery.Change

@[expose] public section

/-!
# A triangular map from the open square onto the plane

The first coordinate of the map depends only on the first coordinate
of the square. The inverse derivative is rational and regular across
the entire closed square. The map to the sphere extends there as well.
-/

noncomputable section
open Set Dulac Hilbert16

namespace Speissegger.Sphere

set_option autoImplicit false

abbrev box : Set Plane := Metric.ball 0 1
def a (u : ℝ) := 1-u^2
def b (u : ℝ) := 1+u^2
def wide (u : ℝ) := 2*u/a u
def narrow (x : ℝ) := x/(1+Real.sqrt (b x))
def scale (u : ℝ) := b u / a u
def view (z : Plane) := (wide z.1, scale z.1 * wide z.2)
def coord (p : Plane) := (narrow p.1, narrow (p.2 / scale (narrow p.1)))

theorem apos {u : ℝ} (h : |u| < 1) : 0 < a u := by
  rw [abs_lt] at h
  unfold a
  nlinarith [mul_pos (show 0 < 1+u by linarith [h.1]) (sub_pos.mpr h.2)]

theorem bpos (u : ℝ) : 0 < b u := by unfold b; positivity

theorem scale_pos {u : ℝ} (h : |u| < 1) : 0 < scale u := div_pos (bpos _) (apos h)

theorem narrow_lt (x : ℝ) : |narrow x| < 1 := by
  have h : |x| < Real.sqrt (b x) := by
    have he := Real.sq_sqrt (bpos x).le
    change Real.sqrt (b x)^2 = 1+x^2 at he
    nlinarith [Real.sqrt_pos.mpr (bpos x),sq_abs x,abs_nonneg x]
  have hp : 0 < 1+Real.sqrt (b x) := by positivity
  rw [narrow,abs_div,abs_of_pos hp,div_lt_one hp]
  linarith

theorem wide_narrow (x : ℝ) : wide (narrow x) = x := by
  rw [wide,div_eq_iff (apos (narrow_lt x)).ne']
  have hp : 1+Real.sqrt (b x) ≠ 0 := by positivity
  have he := Real.sq_sqrt (bpos x).le
  change Real.sqrt (b x)^2 = 1+x^2 at he
  unfold a narrow
  field_simp
  linear_combination -x*he

theorem coord_mem (p : Plane) : coord p ∈ box :=
  (Recovery.mem_plane_ball _ _).mpr ⟨narrow_lt _,narrow_lt _⟩

theorem view_coord (p : Plane) : view (coord p) = p := by
  dsimp only [coord,view]
  rw [wide_narrow,wide_narrow,mul_div_cancel₀ _ (scale_pos (narrow_lt _)).ne']

theorem a_analytic (u : ℝ) : AnalyticAt ℝ a u := analyticAt_const.sub (analyticAt_id.pow 2)
theorem b_analytic (u : ℝ) : AnalyticAt ℝ b u := analyticAt_const.add (analyticAt_id.pow 2)
theorem narrow_analytic (x : ℝ) : AnalyticAt ℝ narrow x := by
  have h : AnalyticAt ℝ (fun y => Real.sqrt (b y)) x :=
    (Real.contDiffAt_sqrt (bpos x).ne').analyticAt.comp_of_eq (b_analytic x) rfl
  exact analyticAt_id.div (analyticAt_const.add h) (by dsimp; positivity)

theorem coord_differentiable (p : Plane) : DifferentiableAt ℝ coord p := by
  have hx : AnalyticAt ℝ (fun p : Plane => narrow p.1) p := (narrow_analytic _).comp analyticAt_fst
  have hs : AnalyticAt ℝ scale (narrow p.1) :=
    (b_analytic _).div (a_analytic _) (apos (narrow_lt p.1)).ne'
  have hr : AnalyticAt ℝ (fun p : Plane => p.2/scale (narrow p.1)) p :=
    analyticAt_snd.div (hs.comp_of_eq hx rfl) (scale_pos (narrow_lt p.1)).ne'
  exact (hx.prod ((narrow_analytic _).comp hr)).differentiableAt

theorem wide_deriv {u : ℝ} (hu : |u| < 1) : HasDerivAt wide (2*b u/(a u)^2) u := by
  have h := ((hasDerivAt_id' u).const_mul 2).div
    (((hasDerivAt_id' u).pow 2).const_sub 1) (apos hu).ne'
  apply h.congr_deriv
  dsimp [a,b]
  ring

theorem scale_deriv {u : ℝ} (hu : |u| < 1) : HasDerivAt scale (4*u/(a u)^2) u := by
  have h := (((hasDerivAt_id' u).pow 2).const_add 1).div
    (((hasDerivAt_id' u).pow 2).const_sub 1) (apos hu).ne'
  apply h.congr_deriv
  dsimp [a,b]
  ring

def push (z v : Plane) : Plane :=
  (2*b z.1/(a z.1)^2*v.1, 4*z.1/(a z.1)^2*v.1*wide z.2+scale z.1*(2*b z.2/(a z.2)^2*v.2))

def pull (z w : Plane) : Plane :=
  ((a z.1)^2/(2*b z.1)*w.1, a z.1*a z.2/(2*b z.1*b z.2)*(a z.2*w.2-4*z.1*z.2*w.1/b z.1))

theorem pull_push {z : Plane} (hz : z ∈ box) (v : Plane) : pull z (push z v) = v := by
  obtain ⟨hx,hy⟩ := (Recovery.mem_plane_ball _ _).mp hz
  apply Prod.ext <;> dsimp [push,pull,wide,scale] <;>
    field_simp [(apos hx).ne',(apos hy).ne',(bpos z.1).ne',(bpos z.2).ne']
  ring

theorem push_pull {z : Plane} (hz : z ∈ box) (w : Plane) : push z (pull z w) = w := by
  obtain ⟨hx,hy⟩ := (Recovery.mem_plane_ball _ _).mp hz
  apply Prod.ext <;> dsimp [push,pull,wide,scale] <;>
    field_simp [(apos hx).ne',(apos hy).ne',(bpos z.1).ne',(bpos z.2).ne']
  ring

theorem pull_smul (z w : Plane) (c : ℝ) : pull z (c • w) = c • pull z w := by
  apply Prod.ext <;> dsimp [pull] <;> ring

theorem pull_fst {z : Plane} (hz : z ∈ box) (w : Plane) : (pull z w).1 ≠ 0 ↔ w.1 ≠ 0 := by
  have hp := apos ((Recovery.mem_plane_ball _ _).mp hz).1
  have hd := bpos z.1
  have h : (a z.1)^2/(2*b z.1) ≠ 0 := by positivity
  simp only [pull,ne_eq,mul_eq_zero,h,false_or]

variable {γ : ℝ → Plane} {v : Plane} {s : ℝ}

theorem view_deriv (h : HasDerivAt γ v s) (hs : γ s ∈ box) :
    HasDerivAt (fun t => view (γ t)) (push (γ s) v) s := by
  have hx : HasDerivAt (fun t => (γ t).1) v.1 s := by simpa using h.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun t => (γ t).2) v.2 s := by simpa using h.hasFDerivAt.snd.hasDerivAt
  obtain ⟨hl,hr⟩ := (Recovery.mem_plane_ball _ _).mp hs
  exact ((wide_deriv hl).comp s hx).prodMk
    (((scale_deriv hl).comp s hx).mul ((wide_deriv hr).comp s hy))

theorem coord_deriv (h : HasDerivAt γ v s) :
    HasDerivAt (fun t => coord (γ t)) (pull (coord (γ s)) v) s := by
  have hd := ((coord_differentiable (γ s)).comp s h.differentiableAt).hasDerivAt
  have hf := view_deriv hd (coord_mem (γ s))
  simp only [Function.comp_apply,view_coord] at hf
  apply hd.congr_deriv
  rw [← hf.unique h,pull_push (coord_mem _)]

end Speissegger.Sphere
