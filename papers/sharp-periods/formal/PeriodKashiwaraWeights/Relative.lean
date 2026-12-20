module

public import PeriodKashiwaraWeights.Steps

@[expose] public section

/-!
# The gluing and finite-flag formulations of relative monodromy agree
-/

noncomputable section

namespace SharpPeriods.KashiwaraWeights

open Set Function Module
open scoped Classical
set_option autoImplicit false

variable {R V E : Type} [CommRing R] [AddCommGroup V] [Module R V] [AddCommGroup E] [Module R E]
open KashiwaraGlue (Flag Bounded Relative glue)
variable {l : ℕ} (W : Fin (l+1) → Submodule R V) (c : Fin l → ℤ)



variable {W c} {N : End R V} {M : Flag R V}
namespace Chain
variable (w : Chain W c)
include w

theorem forward (h : RelativeMonodromy.Relative N W c M) : Relative N (steps W c) M := by
  refine ⟨w.bounded,⟨h.monotone,h.first,h.last⟩,?_,h.move,?_,?_⟩
  · intro k
    obtain ⟨i,j⟩ := w.at_step k
    rw [j]
    exact h.stable i
  · intro k j v
    by_cases u : ∃ i,c i=k
    · obtain ⟨i,rfl⟩ := u
      rw [w.exact_step,w.previous]
      exact h.injective i j v
    rw [empty W c k (by simpa using u)]
    exact fun t _ => Submodule.mem_sup_left t.1
  intro k j v
  by_cases u : ∃ i,c i=k
  · obtain ⟨i,rfl⟩ := u
    rw [w.exact_step,w.previous]
    exact h.surjective i j v
  rw [empty W c k (by simpa using u)]
  intro t
  exact ⟨0,Submodule.zero_mem _,by rw [map_zero,zero_sub];exact Submodule.mem_sup_left (Submodule.neg_mem _ t.1)⟩

theorem reverse (h : Relative N (steps W c) M) : RelativeMonodromy.Relative N W c M := by
  refine ⟨h.relative.mono,h.relative.first,h.relative.last,?_,h.move,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => rw [w.first];exact fun x u => (congrArg N (show x=0 from u)).trans N.map_zero
    | succ i => rw [← w.exact_step];exact h.stable _
  · intro i j v
    have u := h.injective (c i) j v
    rw [w.exact_step,w.previous] at u
    exact u
  intro i j v
  have u := h.surjective (c i) j v
  rw [w.exact_step,w.previous] at u
  exact u
end Chain


end SharpPeriods.KashiwaraWeights
