module

public import PeriodCech.Small
public import PeriodCycles.Criterion
public import PeriodCycles.Correction

@[expose] public section

/-!
# Relative boundaries of small singular chains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Cech

open Set Cycles Cycles.Chains
open scoped Classical

namespace Cover

variable {X : Type} [TopologicalSpace X] {m n : ℕ} (U : Cover X m) {A : Set X}

/-- The chain homotopy for iterated subdivision keeps the correction
of a small cycle in the same cover. -/
theorem small_bridge {c : Chain X n} {v : H A n} (hc : c ∈ supports (U.small n))
    (hv : Represents A n c v) (k : ℕ) :
    ∃ b ∈ supports (U.small (n+1)), c - repeated X n k c - boundary X n b ∈ supports (within A n) := by
  cases n with
  | zero => exact ⟨0,Submodule.zero_mem _,by simp [repeated_point]⟩
  | succ n =>
    induction k with
    | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
    | succ k ih =>
      obtain ⟨b,hb,he⟩ := ih
      let z := repeated X (n+1) k c
      have hz : boundary X n z ∈ supports (within A n) := (repeated_represents hv k).isCycle
      have hh : bridge X n (boundary X n z) ∈ supports (within A (n+1)) := action_within _ hz
      refine ⟨b + bridge X (n+1) z,Submodule.add_mem _ hb (U.action_small _ (U.repeated_small hc k)),?_⟩
      rw [map_add,bridge_boundary,repeated_succ]
      have hd : c - refineChain X (n+1) z - (boundary X (n+1) b +
          (z - refineChain X (n+1) z - bridge X n (boundary X n z))) =
          c - z - boundary X (n+1) b + bridge X n (boundary X n z) := by abel
      rw [hd]
      exact Submodule.add_mem _ he hh

/-- Injectivity of the small-chain comparison, including degree zero
and the case where the entire simplex belongs to the relative part. -/
theorem small_filling {c : Chain X n} (hc : c ∈ supports (U.small n)) (hv : residue A n c = 0) :
    ∃ b ∈ supports (U.small (n+1)), c - boundary X n b ∈ supports (within A n) := by
  obtain ⟨b,hb⟩ := (residue_eq_zero_iff c).mp hv
  obtain ⟨k,hk⟩ := (U.small_chain b).exists
  have he : Represents A n c 0 := hv.trans (map_zero _).symm
  obtain ⟨z,hz,h⟩ := U.small_bridge hc he k
  have hr := repeated_within k hb
  rw [map_sub,← boundary_repeated] at hr
  refine ⟨z + repeated X (n+1) k b,Submodule.add_mem _ hz hk,?_⟩
  have hh : c - boundary X n (z + repeated X (n+1) k b) =
      (c - repeated X n k c - boundary X n z) + (repeated X n k c - boundary X n (repeated X (n+1) k b)) := by
    rw [map_add]; abel
  rw [hh]
  exact Submodule.add_mem _ h hr

end Cover
end SharpPeriods.Cech
