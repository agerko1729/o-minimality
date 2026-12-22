module

public import Speissegger.Resonant.Series

/-! # Uniform error estimates through every degree on one quadratic domain -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace Speissegger.Resonant
open Question
set_option autoImplicit false


theorem Safe.expansion {C : ℝ} (h : Safe C) : Expansion transit C continuation series := by
  refine ⟨zero_lt_one.trans_le h.1,h.holomorphic,.of_forall agrees,fun j ε he => ?_⟩
  obtain ⟨R,hR⟩ := small (j+1) (half_pos he)
  refine ⟨R,fun z hz hr => ?_⟩
  have hp : 0 < ‖divisor z‖ := norm_pos_iff.mpr (h.nonzero hz)
  have hs := hR C h.1 z hz hr
  rw [norm_remainder (h.nonzero hz) j]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
  refine (div_le_iff₀ hp).mpr (hs.trans ?_)
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left (h.2 z hz) he.le

theorem expansion_exists : ∃ C, Expansion transit C continuation series := by
  obtain ⟨C,hC⟩ := safe_domain
  exact ⟨C,hC.expansion⟩

end Speissegger.Resonant
