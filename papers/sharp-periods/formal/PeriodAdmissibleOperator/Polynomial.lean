module

public import PeriodAdmissibleOperator.Symbol

@[expose] public section

/-!
# Powers, invariant subspaces and an arbitrary polynomial with zero constant term
-/

noncomputable section

namespace SharpPeriods.AdmissibleOperator

open Set Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

variable (A : Module.End K V) (b : ℕ → K) (n : ℕ)

/-- The first coefficient multiplies the operator to the first power. -/
def value : Module.End K V := ∑ i ∈ Finset.range (n+1), b i • A^(i+1)

theorem inside (W : Submodule K V) (h : MapsTo A W W) : MapsTo (value A b n) W W := by
  have p (j : ℕ) : MapsTo (A^j : Module.End K V) W W := by
    induction j with
    | zero => exact fun _ hv => hv
    | succ j ih => rw [pow_succ'];exact fun _ hv => h (ih hv)
  intro v hv
  change value A b n v ∈ W
  rw [value,LinearMap.sum_apply]
  exact W.sum_mem fun i _ => W.smul_mem _ (p (i+1) hv)

variable {A} {H : ℤ → Submodule K V}

theorem leading (h : Monotone H) (ha : Lowers H A 2) : Symbol H A (value A b n) (b 0) := by
  intro k v hv
  rw [value,Finset.sum_range_succ',LinearMap.add_apply,LinearMap.smul_apply,zero_add,pow_one,
    add_sub_cancel_right,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro j _
  exact (H _).smul_mem _ (h (by omega : k-2*↑(j+1+1) ≤ k-3) (ha.power (j+1+1) k hv))

end SharpPeriods.AdmissibleOperator
