module
public import PatchRegular
public import OrientationProof

/-!
# Orienting the weighted spherical patches

A parameter slice of a small ball is a cap. The radial image of a
convex region inside the unit ball is exactly this cap, including
the possibility of an empty slice.
-/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.AnalyticLines
open Question Cyclicity
set_option autoImplicit false

private def slice (c : Space) (d : ℝ) :=
  {w : Space | dot w w ≤ 1 ∧ d < dot c w}

private theorem slice_convex (c : Space) (d : ℝ) : Convex ℝ (slice c d) := by
  intro x hx y hy a b ha hb he
  constructor
  · have h : dot (a • x + b • y) (a • x + b • y) =
        (a+b) * (a * dot x x + b * dot y y) - a*b * dot (x-y) (x-y) := by
      dsimp [dot]
      ring
    have hn : 0 ≤ dot (x-y) (x-y) := by
      simp only [dot, ← pow_two]
      positivity
    rw [h,he,one_mul]
    linarith [mul_le_mul_of_nonneg_left hx.1 ha, mul_le_mul_of_nonneg_left hy.1 hb,
      mul_nonneg (mul_nonneg ha hb) hn]
  have h : dot c (a • x + b • y) = a * dot c x + b * dot c y := by dsimp [dot]; ring
  have h' : a * d + b * d = d := by rw [← add_mul,he,one_mul]
  rw [h,← h']
  rcases eq_or_lt_of_le ha with he' | ha'
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2.le ha)
      (mul_lt_mul_of_pos_left hy.2 (by linarith))
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 ha')
    (mul_le_mul_of_nonneg_left hy.2.le hb)

private theorem slice_pos {c : Space} {d : ℝ} (hd : 0 < d) (w : slice c d) :
    0 < dot w.val w.val := by
  have hp : 0 < dot c w.val := lt_trans hd w.property.2
  by_cases h₁ : w.val.1.1 = 0
  · by_cases h₂ : w.val.1.2 = 0
    · have h₃ : w.val.2 ≠ 0 := by
        intro h
        simp [dot,h₁,h₂,h] at hp
      simp only [dot, ← pow_two]
      positivity
    simp only [dot, ← pow_two]
    positivity
  simp only [dot, ← pow_two]
  positivity

private theorem cap_preconnected (c : Space) (d : ℝ) (hd : 0 < d) :
    IsPreconnected {x : Surface | d < dot c x.val} := by
  let R : slice c d → Surface :=
    fun w => ⟨Sphere.radial w.val, Sphere.radial_mem (slice_pos hd w)⟩
  have hc : Continuous R := by
    have hg : Continuous (fun w : slice c d => dot w.val w.val) := by
      unfold dot
      fun_prop
    have ht : Continuous (fun w : slice c d => Sphere.radial w.val) :=
      (hg.sqrt.inv₀ (fun w => (Real.sqrt_pos.mpr (slice_pos hd w)).ne')).smul
        continuous_subtype_val
    exact ht.subtype_mk _
  have he : range R = {x : Surface | d < dot c x.val} := by
    ext x
    constructor
    · rintro ⟨w,rfl⟩
      have hn : 0 < Real.sqrt (dot w.val w.val) := Real.sqrt_pos.mpr (slice_pos hd w)
      have hl : Real.sqrt (dot w.val w.val) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt w.property.1
      change d < Sphere.dot c (Sphere.radial w.val)
      rw [Sphere.radial,Sphere.dot_smul,← div_eq_inv_mul]
      exact (lt_div_iff₀ hn).mpr ((mul_le_of_le_one_right hd.le hl).trans_lt w.property.2)
    intro hx
    let w : slice c d := ⟨x.val,(show dot x.val x.val = 1 from x.property).le,hx⟩
    exact ⟨w,Subtype.ext (Sphere.radial_eq x.property)⟩
  have := isPreconnected_iff_preconnectedSpace.mp (slice_convex c d).isPreconnected
  rw [← he]
  exact isPreconnected_range hc

variable {k m : ℕ}

private theorem active_preconnected (P : Patch k) (a : Param k) :
    IsPreconnected {x : Surface | (a,x.val) ∈ P.active} := by
  let t := P.radius ^ 2 - ∑ i, (a i - P.center.1 i)^2
  have ht : t < 1 := by
    have hh : 0 ≤ ∑ i, (a i - P.center.1 i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp [t]
    nlinarith [P.pos,P.small]
  have he : {x : Surface | (a,x.val) ∈ P.active} =
      {x : Surface | 1-t/2 < dot P.center.2 x.val} := by
    ext x
    have hp : dot (x.val - P.center.2) (x.val - P.center.2) =
        dot x.val x.val + dot P.center.2 P.center.2 - 2 * dot P.center.2 x.val := by
      dsimp [dot]
      ring
    change 0 < t - dot (x.val - P.center.2) (x.val - P.center.2) ↔
      1-t/2 < dot P.center.2 x.val
    rw [hp,show dot x.val x.val = 1 from x.property,
      show dot P.center.2 P.center.2 = 1 from P.onSphere]
    constructor <;> intro h <;> linarith
  rw [he]
  exact cap_preconnected _ _ (by linarith)

/-- On each active patch the weight is positive and analytic. Its
ratio across an overlap adjusts the given multiplier; cancellations
at singularities are never used to choose the multiplier. -/
theorem patches_signs (P : Fin m → Patch k) (a : Param k)
    (cover : ∀ x : Surface, ∃ i, (a,x.val) ∈ (P i).active)
    (agree : ∀ i j, ∃ f : Surface → ℝ,
      ContinuousOn f {x : Surface | (a,x.val) ∈ (P i).active ∩ (P j).active} ∧
      ∀ x : Surface, (a,x.val) ∈ (P i).active ∩ (P j).active →
        f x ≠ 0 ∧ (P j).V (a,x.val) = f x • (P i).V (a,x.val)) :
    ∃ s, Coherent (generators P) a s := by
  let U := fun i => {x : Surface | (a,x.val) ∈ (P i).active}
  let W := fun i (x : Surface) => (P i).weight (a,x.val)
  have hg (i) : Continuous (fun x : Surface => gap (P i).center (P i).radius (a,x.val)) :=
    (continuous_iff_continuousAt.mpr fun w =>
      (gap_analytic (P i).center (P i).radius w).continuousAt).comp
        (continuous_const.prodMk continuous_subtype_val)
  have ho (i) : IsOpen (U i) := isOpen_lt continuous_const (hg i)
  have hc (i) : Continuous (W i) := (continuous_const.max (hg i)).pow 2
  have hp (i) (x) (hx : x ∈ U i) : 0 < W i x := by
    change 0 < gap (P i).center (P i).radius (a,x.val) at hx
    unfold W Patch.weight
    rw [max_eq_right hx.le]
    exact sq_pos_of_pos hx
  refine analytic_sign_choice (Param k) a m (generators P) U
    (fun i => ⟨ho i,active_preconnected (P i) a⟩) cover ?_ ?_ ?_
  · intro i x hx
    change ¬ 0 < gap (P i).center (P i).radius (a,x.val) at hx
    simp [generators,Patch.weight,max_eq_left (le_of_not_gt hx)]
  · intro i j
    obtain ⟨f,hf,he⟩ := agree i j
    refine ⟨fun x => W j x * f x / W i x,
      ((hc j).continuousOn.mul hf).div (hc i).continuousOn (fun x hx => (hp i x hx.1).ne'),
      fun x hx => ?_⟩
    obtain ⟨hn,he⟩ := he x hx
    have hi := (hp i x hx.1).ne'
    refine ⟨div_ne_zero (mul_ne_zero (hp j x hx.2).ne' hn) hi,?_⟩
    change W j x • (P j).V (a,x.val) = (W j x * f x / W i x) • W i x • (P i).V (a,x.val)
    rw [he,smul_smul,smul_smul,div_mul_cancel₀ _ hi]
  intro i x hx
  let p := P i
  have hh : 0 < gap p.center p.radius (a,x.val) := hx
  have hj : AnalyticAt ℝ (fun y : Space => (a,y)) x.val := analyticAt_const.prod analyticAt_id
  have ha := gap_analytic p.center p.radius (a,x.val)
  have hb := p.analytic (a,x.val) (p.inside _ hh.le)
  refine ⟨fun y => (gap p.center p.radius (a,y))^2 • p.V (a,y),
    ((ha.pow 2).smul hb).comp hj,?_⟩
  filter_upwards [(ho i).mem_nhds hx] with y hy
  have h : 0 ≤ gap p.center p.radius (a,y.val) := (show 0 < gap _ _ _ from hy).le
  change (gap p.center p.radius (a,y.val))^2 • p.V (a,y.val) =
    p.weight (a,y.val) • p.V (a,y.val)
  rw [Patch.weight,max_eq_right h]

end Speissegger.AnalyticLines
