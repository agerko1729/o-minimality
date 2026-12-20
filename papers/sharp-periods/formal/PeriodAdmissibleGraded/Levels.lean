module

public import PeriodAdmissibleWeights.Tower

@[expose] public section

/-!
# Recovering the integer indexing of the finite weight filtration
-/

noncomputable section

namespace SharpPeriods.AdmissibleGraded

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

variable {l : ℕ} (N : Module.End R V) (W : Fin (l+1) → Submodule R V) (c : Fin l → ℤ)

open AdmissibleWeights

/-- Several steps may have the same center. -/
def level (k : ℤ) := ⨆ i : Fin l, ⨆ (_ : c i ≤ k), W i.succ

def Trivial : Prop := ∀ i : Fin l, MapsTo N (W i.succ) (W i.castSucc)
def Drops : Prop := ∀ i : Fin l, MapsTo N (W i.succ) (level W c (c i-2))

theorem inside (i : Fin l) (k : ℤ) (hi : c i ≤ k) : W i.succ ≤ level W c k :=
  le_iSup₂ (f:=fun j (_ : c j ≤ k) => W j.succ) i hi

theorem rising : Monotone (level W c) :=
  fun _ _ hk => iSup_le fun i => iSup_le fun hi => inside W c i _ (hi.trans hk)

theorem movement (hd : Drops N W c) (k : ℤ) : MapsTo N (level W c k) (level W c (k-2)) := by
  change level W c k ≤ (level W c (k-2)).comap N
  exact iSup_le fun i => iSup_le fun hi _ hv => rising W c (by omega) (hd i hv)

variable {N W c} (h : Chain N W c)
include h

theorem under (i : Fin l) (k : ℤ) (hi : k < c i) : level W c k ≤ W i.castSucc := by
  refine iSup_le fun j => iSup_le fun hj => h.weights ?_
  have ht : j < i := lt_of_not_ge fun e => not_le_of_gt hi ((h.centers e).trans hj)
  exact Nat.succ_le_of_lt ht

theorem kills (hd : Drops N W c) : Trivial N W :=
  fun i _ hv => under h i _ (by omega) (hd i hv)

theorem ceiling : ∃ b, level W c b = ⊤ := by
  obtain ⟨b,hb⟩ := (Set.finite_range c).bddAbove
  have t (j : Fin (l+1)) : W j ≤ level W c b := by
    cases j using Fin.cases with
    | zero => rw [h.first];exact bot_le
    | succ i => exact inside W c i b (hb (Set.mem_range_self i))
  exact ⟨b,top_unique (h.last ▸ t (Fin.last l))⟩

omit h in
theorem floor (W : Fin (l+1) → Submodule R V) (c : Fin l → ℤ) : ∃ a,level W c a=⊥ := by
  obtain ⟨a,ha⟩ := (Set.finite_range c).bddBelow
  refine ⟨a-1,bot_unique (iSup_le fun i => iSup_le fun hi => ?_)⟩
  have ht := ha (Set.mem_range_self i)
  omega

end SharpPeriods.AdmissibleGraded
