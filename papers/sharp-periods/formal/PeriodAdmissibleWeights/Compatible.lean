module

public import PeriodAdmissibleWeights.Tower

@[expose] public section

/-!
# The restrictions of the last step recover every intermediate step
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

variable {l : ℕ} {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ}
  (h : Chain N W c) {n : ℕ} (hn : N^n=0) (ht : Passes N W c n)

namespace Chain

include h hn ht

theorem bound (i : Fin (l+1)) (k : ℤ) : tower N W c i k ≤ W i := by
  cases i using Fin.cases with
  | zero => rw [zero];exact bot_le
  | succ i => rw [succ];exact (h.layer hn ht i).into _

theorem adjacent (i : Fin l) (k : ℤ) : W i.castSucc ⊓ tower N W c i.succ k = tower N W c i.castSucc k := by
  rw [succ]
  exact (h.layer hn ht i).intersection (h.tests hn ht i) hn k

theorem restrict (i j : Fin (l+1)) (e : i ≤ j) (k : ℤ) :
    W i ⊓ tower N W c j k = tower N W c i k := by
  induction j using Fin.induction with
  | zero =>
    have : i = 0 := le_antisymm e (Fin.zero_le _)
    subst i
    exact inf_eq_right.mpr (h.bound hn ht _ k)
  | succ j ih =>
    rcases eq_or_lt_of_le e with rfl|eh
    · exact inf_eq_right.mpr (h.bound hn ht _ k)
    have hj : i ≤ j.castSucc := by exact Nat.le_of_lt_succ eh
    rw [← ih hj, ← h.adjacent hn ht j k, ← inf_assoc, inf_eq_left.mpr (h.weights hj)]

theorem restriction (i : Fin (l+1)) (k : ℤ) :
    W i ⊓ candidate N W c k = tower N W c i k :=
  h.restrict hn ht i _ (Fin.le_last i) k

theorem quotient (i : Fin l) (k : ℤ) {v : V} (hv : v ∈ W i.succ) :
    v ∈ W i.castSucc ⊔ candidate N W c k ↔ v ∈ W i.castSucc ⊔ tower N W c i.succ k := by
  rw [← h.restriction hn ht i.succ k]
  refine ⟨fun he => ?_, fun hx => (show W i.castSucc ⊔ (W i.succ ⊓ candidate N W c k) ≤ _
    from sup_le_sup_left inf_le_right _) hx⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp he
  have he : y ∈ W i.succ := by
    simpa only [add_sub_cancel_left] using (W _).sub_mem hv (h.weights (Fin.castSucc_le_succ i) hx)
  exact Submodule.mem_sup.mpr ⟨x,hx,y,⟨he,hy⟩,rfl⟩

end Chain

end SharpPeriods.AdmissibleWeights
