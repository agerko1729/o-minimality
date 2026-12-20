module

public import PeriodAdmissibleOperator.Lefschetz
public import PeriodAdmissibleWeights

@[expose] public section

/-!
# Invariant weights for the monodromy difference and logarithm
-/

noncomputable section

namespace SharpPeriods.AdmissibleOperator

open Set Function

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

open RelativeMonodromy (Relative Stable upper lower)

variable {l : ℕ} {W : Fin (l+1) → Submodule K V} {c : Fin l → ℤ}
  {H : ℤ → Submodule K V} {A B : Module.End K V} {q : K}
open AdmissibleWeights (Chain)

theorem difference (e : ℕ) (h : Stable A W) : Stable (A^e-1) W :=
  fun i _ hv => (W i).sub_mem (h.power e i hv) hv

theorem stable_log (n : ℕ) (h : Stable A W) : Stable (log n A) W := by
  intro i x hx
  change log n A x ∈ W i
  rw [log,LinearMap.sum_apply]
  exact (W i).sum_mem fun j _ => (W i).smul_mem _ (h.power _ i hx)

theorem stable (n e : ℕ) (h : Stable A W) : Stable (monodromy n e A) W :=
  fun i _ hv => (W i).smul_mem _ (stable_log n (difference e h) i hv)

theorem chain_diff (h : Chain A W c) (e : ℕ) : Chain (A^e-1) W c :=
  ⟨h.first,h.last,h.weights,h.centers,difference e h.stable⟩

theorem chain (h : Chain A W c) (n e : ℕ) : Chain (monodromy n e A) W c :=
  ⟨h.first,h.last,h.weights,h.centers,stable n e h.stable⟩

variable [CharZero K] {n e : ℕ}

/-- The filtration itself is invariant under the original
quasi-unipotent transport. -/
theorem invariant (h : Chain A W c) (g : Relative (monodromy n e A) W c H) (k : ℤ) :
    MapsTo A (H k) (H k) := by
  let _ : Algebra ℚ (Module.End K V) := rat
  have hc : Commute A (monodromy n e A) := by rw [normalized]; exact AdmissibleLog.norm_comm _ _ _
  refine RelativeMonodromy.functorial g g A.toAddMonoidHom (fun v => ?_)
    h.stable h.first h.last h.first h.centers k
  exact DFunLike.congr_fun hc.symm.eq _

end SharpPeriods.AdmissibleOperator
