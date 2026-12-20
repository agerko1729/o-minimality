module

public import PeriodHodge.Translation
public import PeriodHodge.Size
public import PeriodHodge.Length
public import PeriodGeometry.Quasi
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Unit-circle monodromy from polarized horizontal gradings
-/

noncomputable section

open Set Filter Matrix Complex SharpPeriods.Exponential
open scoped Matrix.Norms.Operator ComplexOrder Topology

namespace SharpPeriods.Hodge

/-- The period map contracts horizontal lengths near the puncture.
At a deck eigenvector the logarithmic change of its Hodge length is
constant across heights, so it must vanish. -/
theorem Grading.circle {r : ℕ} (F : Grading Hodge.upper r) {M : Mat r}
    (ht : ∀ z ∈ Hodge.upper, F.H (z+1) = Mᴴ * F.H z * M) : CircleSpectrum M := by
  intro a ha
  obtain ⟨v, hv, hn⟩ := ha.exists_hasEigenvector
  have e : M *ᵥ v = a • v := Module.End.mem_eigenspace_iff.mp hv
  have hi : I ∈ Hodge.upper := by simp [Hodge.upper]
  have hc (z) (hz : z ∈ Hodge.upper) : F.energy z ^ 2 ≤ F.size I * lap F.energy z := by
    rw [← F.size_eq hz connected_upper hi]
    exact F.curvature hz
  have hm : ‖a‖^2 = 1 :=
    multiplier (F.size_nonneg hi) (fun _ h => F.energy_smooth h) hc
      (fun _ h => (F.length_smooth h v).diff) (fun _ h => F.length_pos h hn)
      (fun _ h => F.length_bound h v) (fun z h => F.length_multiplier (ht z h) e)
  nlinarith [norm_nonneg a]

end SharpPeriods.Hodge
