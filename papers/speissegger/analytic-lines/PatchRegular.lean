module
public import PatchData
public import Speissegger.Intrinsic.Chart
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Regularity of the finite signed fields

Squaring the positive part makes the weight continuously differentiable
across the boundary of a ball. On that boundary the original field is
still analytic. No smoothness is needed outside the closed ball.
-/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace Speissegger.AnalyticLines
open Question FamilyQuestion Cyclicity
set_option autoImplicit false

variable {k m : ℕ}

theorem gap_analytic (c : Point k) (r : ℝ) (w : Point k) : AnalyticAt ℝ (gap c r) w := by
  have ha : AnalyticAt ℝ (fun z : Point k => ∑ i, (z.1 i - c.1 i)^2) w :=
    Finset.univ.analyticAt_fun_sum fun i _ =>
      ((analyticAt_pi_iff.mp analyticAt_fst i).sub analyticAt_const).pow 2
  have hb : AnalyticAt ℝ (fun z : Point k => z.2 - c.2) w :=
    analyticAt_snd.sub analyticAt_const
  exact (analyticAt_const.sub ha).sub (Sphere.analytic_dot hb hb)

private def cutoff (x : ℝ) := (max 0 x)^2

private theorem cutoff_deriv (x : ℝ) : HasDerivAt cutoff (2 * max 0 x) x := by
  have hh (u : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*u) u := by
    simpa using hasDerivAt_pow 2 u
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le, mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    simp [cutoff, max_eq_left (show y ≤ 0 from le_of_lt hy)]
  · rw [max_self, mul_zero]
    have hl : HasDerivWithinAt cutoff 0 (Iic 0) 0 := by
      apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_mem _
        (show (0 : ℝ) ∈ Iic 0 from le_rfl)
      intro y hy
      simp [cutoff, max_eq_left (show y ≤ 0 from hy)]
    have hr : HasDerivWithinAt cutoff 0 (Ici 0) 0 := by
      have h := hh 0
      rw [mul_zero] at h
      apply h.hasDerivWithinAt.congr_of_mem _ (show (0 : ℝ) ∈ Ici 0 from le_rfl)
      intro y hy
      simp [cutoff, max_eq_right (show 0 ≤ y from hy)]
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [max_eq_right hx.le]
    apply (hh x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    simp [cutoff, max_eq_right (show 0 ≤ y from le_of_lt hy)]

private theorem cutoff_smooth : ContDiff ℝ 1 cutoff := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (cutoff_deriv x).differentiableAt, ?_⟩
  rw [show deriv cutoff = fun x => 2 * max 0 x from funext fun x => (cutoff_deriv x).deriv]
  fun_prop

theorem generator_regular (P : Fin m → Patch k) (i : Fin m) :
    ContDiff ℝ 1 (generators P i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro w
  let p := P i
  have ha := gap_analytic p.center p.radius w
  by_cases h : 0 ≤ gap p.center p.radius w
  · exact (cutoff_smooth.contDiffAt.comp w ha.contDiffAt).smul
      (p.analytic w (p.inside w h)).contDiffAt
  · apply (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq
    filter_upwards [ha.continuousAt.eventually_lt_const (lt_of_not_ge h)] with z hz
    change (max 0 (gap p.center p.radius z))^2 • p.V z = 0
    simp [max_eq_left hz.le]

theorem patches_regular (P : Fin m → Patch k) (s : Fin m → Bool) :
    Spherical (univ ×ˢ sphere) (signed (generators P) s) := by
  have h : ContDiff ℝ 1 (signed (generators P) s) :=
    ContDiff.sum fun i _ => ContDiff.const_smul (sign s i) (generator_regular P i)
  refine ⟨?_, ?_, ?_⟩
  · intro a n hn
    rw [show fromChart n ⁻¹' fibre (univ ×ˢ sphere) a = univ from
      eq_univ_of_forall fun z => ⟨mem_univ a, (Sphere.paint_visible hn z).1⟩]
    exact isOpen_univ
  · intro a n _ z _
    exact (h.contDiffAt.comp z
      (contDiffAt_const.prodMk (Sphere.analytic_paint n z).contDiffAt)).contDiffWithinAt
  · intro a z hz _
    let D : Space →ₗ[ℝ] ℝ :=
      { toFun := dot z
        map_add' := by intro x y; dsimp [dot]; ring
        map_smul' := fun c x => Sphere.dot_smul z x c }
    change D (∑ i, sign s i • generators P i (a,z)) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [generators, map_smul, map_smul, show D ((P i).V (a,z)) = 0 from (P i).tangent (a,z) hz]
    simp

end Speissegger.AnalyticLines
