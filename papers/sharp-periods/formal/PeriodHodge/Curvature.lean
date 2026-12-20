module

public import PeriodHodge.Covariant

@[expose] public section

/-!
# Curvature estimate for the energy of a horizontal variation
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

namespace Grading

variable {U : Set ℂ} {r : ℕ} (F : Grading U r) {z : ℂ} (hz : z ∈ U)

def energy (w : ℂ) := (F.T w * F.S w).trace.re

def size (w : ℂ) := (F.G w * F.G w).trace.re

private theorem trace_last (A B : Mat r) : (bracket A B * B).trace = 0 := by
  rw [trace_bracket, bracket, sub_self, mul_zero, trace_zero]

private theorem trace_first (A B : Mat r) : (A * bracket A B).trace = 0 := by
  rw [← trace_bracket, bracket, sub_self, zero_mul, trace_zero]

include hz

theorem energy_smooth : Smooth F.energy z :=
  (Smooth.trace ((F.smoothT hz).mul (F.smoothS hz))).real

theorem size_nonneg : 0 ≤ F.size z := (F.herm z hz).nonneg (F.pos z hz)

theorem energy_nonneg : 0 ≤ F.energy z := (F.adj z hz).nonneg (F.pos z hz)

private theorem dz_trace :
    dz (fun w => (F.T w * F.S w).trace) z = (dz F.T z * F.S z).trace := by
  have t := F.smoothT hz
  have s := F.smoothS hz
  rw [dz, w_trace _ (t.mul s), w_mul _ t.diff s.diff, trace_add]
  change (F.T z * dz F.S z).trace + _ = _
  rw [F.dz_S hz, C, trace_first, zero_add]

private theorem mixed :
    db (dz F.T) z = -(bracket (F.T z) (F.C z) + bracket (dz F.T z) (F.S z)) := by
  have e : db F.T =ᶠ[𝓝 z] fun w => -F.C w :=
    Filter.mem_of_superset (F.isOpen.mem_nhds hz) (fun _ h => F.db_T h)
  have h := w_congr (-I) e
  rw [w_neg] at h
  unfold C at h
  rw [w_bracket _ (F.smoothT hz) (F.smoothS hz)] at h
  have he : db (dz F.T) z = dz (db F.T) z := w_comm I (-I) (F.smoothT hz)
  rw [he]
  change dz (db F.T) z = -(bracket (F.T z) (dz F.S z) + bracket (dz F.T z) (F.S z)) at h
  rwa [F.dz_S hz] at h

/-- In the chosen normalization both summands are squared norms. -/
theorem lap_energy : lap F.energy z =
    (F.C z * F.C z).trace.re + (dz F.T z * db F.S z).trace.re := by
  let t := F.smoothT hz
  let s := F.smoothS hz
  have e : dz (fun w => (F.T w * F.S w).trace) =ᶠ[𝓝 z] fun w => (dz F.T w * F.S w).trace :=
    Filter.mem_of_superset (F.isOpen.mem_nhds hz) (fun _ h => F.dz_trace h)
  have h := w_congr I e
  have d : Smooth (dz F.T) z := t.w _
  rw [w_trace _ (d.mul s), w_mul _ d.diff s.diff, trace_add] at h
  have he : (bracket (F.T z) (F.C z) * F.S z).trace = -(F.C z * F.C z).trace := by
    rw [trace_mul_comm, ← trace_bracket]
    have k : bracket (F.S z) (F.T z) = -F.C z := (neg_sub _ _).symm
    rw [k, neg_mul, trace_neg]
  change db (dz (fun w => (F.T w * F.S w).trace)) z =
    (dz F.T z * db F.S z).trace + (db (dz F.T) z * F.S z).trace at h
  have ht := Smooth.trace (t.mul s)
  rw [db_dz ht, F.mixed hz, neg_mul, add_mul, trace_neg, trace_add, he, trace_last,
    add_zero, neg_neg, add_comm] at h
  unfold energy
  rw [lap_re ht, h, add_re]

/-- The commutator pairs with the grading to give the energy.
This supplies a uniform lower curvature bound. -/
theorem curvature : F.energy z ^ 2 ≤ F.size z * lap F.energy z := by
  have h := (F.herm z hz).schwarz (F.adjC hz) (F.pos z hz)
  have he : (F.G z * F.C z).trace.re = -F.energy z := by
    rw [C, ← trace_bracket, show bracket (F.G z) (F.T z) = -F.T z from F.lower z hz,
      neg_mul, trace_neg, neg_re]
    rfl
  rw [he, neg_sq] at h
  rw [F.lap_energy hz]
  exact h.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right ((F.adj_dz hz).nonneg (F.pos z hz))) (F.size_nonneg hz))

end Grading

end SharpPeriods.Hodge
