module

public import Speissegger.Prepare.Factor

@[expose] public section

/-! # Absolute rational powers of base expressions -/

noncomputable section
open Filter Set Hilbert16.Interior.Scene
open scoped Topology
namespace Speissegger.Prepare

theorem analytic_abs {a : ℝ} (ha : a ≠ 0) : AnalyticAt ℝ (fun x : ℝ => |x|) a := by
  rcases lt_or_gt_of_ne ha with hn | hp
  · exact analyticAt_id.neg.congr ((gt_mem_nhds hn).mono fun _ hx => (abs_of_neg hx).symm)
  · exact analyticAt_id.congr ((lt_mem_nhds hp).mono fun _ hx => (abs_of_pos hx).symm)

theorem analytic_absPower {a : ℝ} (ha : a ≠ 0) (q : ℝ) :
    AnalyticAt ℝ (fun x : ℝ => |x|^q) a := by
  have h : AnalyticAt ℝ (fun x : ℝ => Real.exp (Real.log |x| * q)) a :=
    (((analyticAt_log (abs_pos.mpr ha)).comp_of_eq (analytic_abs ha) rfl).mul
      analyticAt_const).rexp'
  refine h.congr ?_
  filter_upwards [eventually_ne_nhds ha] with x hx
  exact (Real.rpow_def_of_pos (abs_pos.mpr hx) q).symm

namespace Factor

variable {α : Type} {U : Generic α} {f : RealAt α}

theorem pow (h : Factor U f) (n : ℕ) : Factor U (fun z => f z ^ n) := by
  induction n with
  | zero => simpa using const U 1
  | succ n ih => exact (ih.mul h).congr (.of_forall fun _ => (pow_succ ..).symm)

theorem absPower (h : Factor U f) (s : ℚ) : Factor U (fun z => |f z|^(s:ℝ)) := by
  obtain ⟨q,v,a,hq,hv,ha,he⟩ := h
  refine ⟨_,_,_,hq.absPower s,hv.comp (analytic_absPower ha s),
    (Real.rpow_pos_of_pos (abs_pos.mpr ha) _).ne',?_⟩
  filter_upwards [he] with z hz
  rw [hz, Pi.mul_apply, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  rfl

theorem abs (h : Factor U f) : Factor U (fun z => |f z|) := by
  simpa using h.absPower 1

end Factor
end Speissegger.Prepare
