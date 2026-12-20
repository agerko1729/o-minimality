module

public import PeriodRationalFunctions

@[expose] public section

/-!
# An iterated residual filter for affine lines
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.HodgeCoordinates

open RationalFunctions
variable {n : ℕ}

/-- Iterate the residual filter one coordinate at a time. -/
def generic : (n : ℕ) → Filter (V n)
  | 0 => pure 0
  | k+1 => (generic k).bind (fun y => (residual ℂ).map (fun s => Fin.cons s y))

theorem succ {P : V (n+1) → Prop} :
    (∀ᶠ x in generic (n+1),P x) ↔ ∀ᶠ y in generic n,∀ᶠ s in residual ℂ,P (Fin.cons s y) := by
  rw [generic,eventually_bind]
  simp only [eventually_map]

theorem common {ι : Type} [Countable ι] (n : ℕ) (P : ι → V n → Prop)
    (h : ∀ i,∀ᶠ x in generic n,P i x) : ∀ᶠ x in generic n,∀ i,P i x := by
  induction n with
  | zero => exact h
  | succ n ih =>
    refine succ.mpr ((ih _ (fun i => succ.mp (h i))).mono fun y hy => ?_)
    exact eventually_countable_forall.mpr hy

theorem thick (n : ℕ) (P : V n → Prop) (h : ∀ᶠ x in generic n,P x) : Dense {x | P x} := by
  induction n with
  | zero =>
    have he : P 0 := h
    exact fun x => subset_closure (by rwa [Subsingleton.elim x 0])
  | succ n ih =>
    refine dense_iff_inter_open.mpr fun U ho ⟨z,hz⟩ => ?_
    obtain ⟨y,hy,hu⟩ := (ih _ (succ.mp h)).exists_mem_open
      (ho.preimage (continuous_cons (z 0))) ⟨Fin.tail z,by simpa using hz⟩
    have hc : Continuous (fun s : ℂ => (Fin.cons s y : V (n+1))) := by
      rw [← funext (first y)]
      exact continuous_const.add (continuous_id.smul continuous_const)
    obtain ⟨s,hs,ht⟩ := (dense_of_mem_residual (show {s | P (Fin.cons s y)} ∈ residual ℂ from hy)).exists_mem_open
      (ho.preimage hc) ⟨z 0,hu⟩
    exact ⟨_,ht,hs⟩

instance nonempty : (generic n).NeBot := by
  refine ⟨fun h => ?_⟩
  have hn : ∀ᶠ _ in generic n,False := by simp [h]
  exact (thick n _ hn).nonempty.choose_spec

end SharpPeriods.HodgeCoordinates
