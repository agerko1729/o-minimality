module

public import PeriodRelativeBettiMotion.Pulse
public import PeriodRelativeBettiMotion.Family
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# A homeomorphism of the plane for each elementary configuration update
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Motion

open Set Filter
open scoped Topology Classical

variable (S T : Config) (r : ℝ) (z w : ℂ)

def vector : ℂ := ⟨axis S T r Complex.re z,axis S T r Complex.im z⟩

theorem vector_lip : dist (vector S T r z) (vector S T r w) ≤ dist z w / 2 := by
  rw [Complex.dist_eq]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |axis S T r Complex.re z - axis S T r Complex.re w| +
    |axis S T r Complex.im z - axis S T r Complex.im w| ≤ _
  linarith [axis_lip S T r Complex.re z w,axis_lip S T r Complex.im z w]

def shift := z + vector S T r z

theorem shift_support (h : ∀ a ∈ S, 16*r ≤ dist z a) : shift S T r z = z := by
  have hh : vector S T r z = 0 := Complex.ext (axis_support _ _ _ _ _ h) (axis_support _ _ _ _ _ h)
  rw [shift,hh,add_zero]

theorem shift_bound (hr : 0 ≤ r) : dist (shift S T r z) z ≤ 4*r := by
  rw [shift,dist_eq_norm,add_sub_cancel_left]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  change |axis S T r Complex.re z| + |axis S T r Complex.im z| ≤ _
  linarith [axis_bound S T r Complex.re z hr,axis_bound S T r Complex.im z hr]

@[simp] theorem shift_self : shift S S r z = z := by
  have e : vector S S r z = 0 := Complex.ext (sub_self _) (sub_self _)
  rw [shift,e,add_zero]

theorem reverse_bound : dist z w ≤ 2*dist (shift S T r z) (shift S T r w) := by
  have hh := dist_add_add_le (shift S T r z) (-vector S T r z) (shift S T r w) (-vector S T r w)
  rw [dist_neg_neg,show shift S T r z + -vector S T r z = z from add_neg_cancel_right _ _,
    show shift S T r w + -vector S T r w = w from add_neg_cancel_right _ _] at hh
  linarith [vector_lip S T r z w]

/-- The displacement is a contraction, so every target has a
unique inverse image. -/
theorem shift_bijective : Function.Bijective (shift S T r) := by
  constructor
  · intro x y he
    apply dist_eq_zero.mp
    have hh := reverse_bound S T r x y
    rw [he,dist_self,mul_zero] at hh
    exact hh.antisymm dist_nonneg
  · intro y
    let f := fun x => y - vector S T r x
    have hf : ContractingWith (1/2) f := by
      refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun a b => ?_⟩
      unfold f
      rw [dist_sub_left]
      simpa [div_eq_mul_inv,mul_comm] using vector_lip S T r a b
    exact ⟨_,eq_sub_iff_add_eq.mp hf.fixedPoint_isFixedPt.symm⟩

def update := Equiv.ofBijective (shift S T r) (shift_bijective S T r)

variable {B : Type} [TopologicalSpace B] {P Q : B → Config} {R : B → ℝ} {v : B → ℂ}

theorem continuous_shift (hs : Tracks P) (ht : Tracks Q) (hr : Continuous R) (hv : Continuous v) :
    Continuous (fun b => shift (P b) (Q b) (R b) (v b)) := by
  unfold shift vector
  simp only [Complex.mk_eq_add_mul_I]
  exact hv.add ((Complex.continuous_ofReal.comp (continuous_axis _ hs ht hr Complex.continuous_re hv)).add
    ((Complex.continuous_ofReal.comp (continuous_axis _ hs ht hr Complex.continuous_im hv)).mul continuous_const))

def updates (hs : Tracks P) (ht : Tracks Q) (hr : Continuous R) : Action B ℂ where
  e b := update (P b) (Q b) (R b)
  forward := continuous_shift (hs.comp continuous_fst) (ht.comp continuous_fst) (hr.comp continuous_fst) continuous_snd
  reverse := by
    rw [continuous_iff_continuousAt]
    intro b
    let g (p : B × ℂ) := update (P p.1) (Q p.1) (R p.1)
    let x := (g b).symm b.2
    have h : Continuous (fun p : B × ℂ => dist p.2 (g p x)) :=
      continuous_snd.dist (continuous_shift (hs.comp continuous_fst) (ht.comp continuous_fst)
        (hr.comp continuous_fst) continuous_const)
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hh : dist b.2 (g b x) < ε / 2 := by simpa [x] using half_pos hε
    filter_upwards [h.continuousAt.eventually (gt_mem_nhds hh)] with c hc
    have hg : dist ((g c).symm c.2) x ≤ 2 * dist (g c ((g c).symm c.2)) (g c x) := reverse_bound _ _ _ _ _
    rw [(g c).apply_symm_apply] at hg
    exact hg.trans_lt (by linarith)

end SharpPeriods.RelativeBetti.Motion
