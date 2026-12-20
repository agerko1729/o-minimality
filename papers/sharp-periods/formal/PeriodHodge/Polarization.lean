module

public import PeriodHodge.Arrows
public import PeriodHodge.Grading
import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The differential identities follow from the filtration and polarization
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

namespace Flag

variable {U : Set ℂ} {r n : ℕ} (F : Flag U r n) {z : ℂ} (hz : z ∈ U)

include hz

theorem adj_dG : Adjoint F.Q (dz F.G z) (db F.G z) :=
  Adjoint.differentiate (F.smooth_operator hz index)
    (Filter.mem_of_superset (F.isOpen.mem_nhds hz) (fun _ hw => F.adj_operator hw index))

theorem raise : bracket (F.G z) (-db F.G z) = -db F.G z := by
  have h := F.adj_dG hz
  have k := F.adj_operator hz index
  have h' : Adjoint F.Q (bracket (dz F.G z) (F.G z)) (bracket (F.G z) (db F.G z)) :=
    (h.mul k).sub (k.mul h)
  have e : dz F.G z = bracket (dz F.G z) (F.G z) := F.dz_eq_bracket hz index
  rw [← e] at h'
  have h'' := h'.unique h F.unit
  rw [bracket, mul_neg, neg_mul, neg_sub_neg, ← neg_sub]
  exact congrArg Neg.neg h''

theorem grad_self : Adjoint (F.H z) (F.G z) (F.G z) := by
  have h : (F.G z)ᴴ * F.Q = F.Q * F.G z := F.adj_operator hz index
  have e : F.G z * F.J z = F.J z * F.G z := F.commute_operator hz index parity
  rw [Adjoint, H, ← mul_assoc, h, mul_assoc, e, mul_assoc]

theorem grad_adj : Adjoint (F.H z) (dz F.G z) (-db F.G z) := by
  have h := F.adj_dG hz
  have k : Adjoint F.Q (F.J z) (F.J z) := F.adj_operator hz parity
  have e : Adjoint F.Q (-(dz F.G z * F.J z)) (-(F.J z * db F.G z)) := by
    simpa only [neg_one_smul] using (h.mul k).smul (-1)
  rw [F.flips hz, neg_neg] at e
  have he := (k.mul h).unique e F.unit
  unfold Adjoint at h ⊢
  rw [H, ← mul_assoc, h, mul_assoc, he, mul_assoc, mul_neg, mul_neg, mul_neg]

theorem metric_deriv : dz F.H z = -(F.H z * dz F.G z + F.H z * dz F.G z) := by
  have h : Smooth (fun _ : ℂ => F.Q) z := contDiffAt_const
  have k : Smooth F.J z := F.smooth_operator hz parity
  have e : dz F.J z = bracket (dz F.G z) (F.J z) := F.dz_eq_bracket hz parity
  unfold H
  rw [dz, w_mul _ h.diff k.diff, w_const, zero_mul, add_zero]
  change F.Q * dz F.J z = _
  rw [e, bracket, F.flips hz, mul_sub, mul_neg, mul_assoc]
  abel

omit hz

/-- No curvature or spectral condition is included in the flag data. -/
def grading : Grading U r where
  isOpen := F.isOpen
  G := F.G
  H := F.H
  smoothG _ h := F.smooth_operator h index
  smoothH _ h := contDiffAt_const.mul (F.smooth_operator h parity)
  pos := F.pos
  herm _ h := F.grad_self h
  lower w h := by
    have e : dz F.G w = bracket (dz F.G w) (F.G w) := F.dz_eq_bracket h index
    exact (neg_sub _ _).symm.trans (congrArg Neg.neg e.symm)
  upper _ h := F.raise h
  adj _ h := F.grad_adj h
  metric _ h := F.metric_deriv h

theorem transfer {M : Mat r} (hq : Mᴴ * F.Q * M = F.Q)
    (hm : ∀ i ≤ n, M * F.P i (z+1) = F.P i z * M) :
    F.grading.H (z+1) = Mᴴ * F.grading.H z * M := by
  have h : M * F.J (z+1) = F.J z * M := layers_intertwine _ _ _ hm
  change F.Q * F.J (z+1) = Mᴴ * (F.Q * F.J z) * M
  rw [← mul_assoc, mul_assoc _ _ M, ← h, ← mul_assoc, hq]

end Flag

end SharpPeriods.Hodge
