module

public import PeriodAdmissibleWeights.Primitive
public import PeriodAdmissibleWeights.Relative

@[expose] public section

/-!
# The finite formula recovers any relative monodromy filtration
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

open RelativeMonodromy (Relative upper lower)

variable {l : ℕ} {N : Module.End R V} {W : Fin (l+1) → Submodule R V} {c : Fin l → ℤ}
  {H : ℤ → Submodule R V} (e : Relative N W c H)

include e

theorem recovered (h : Chain N W c) {n : ℕ} (hn : N^n=0) (i : Fin l) (k : ℤ) :
    step N (W i.succ) (c i) (fun a => W i.castSucc ⊓ H a) k = upper W H i k := by
  let P (a : ℤ) := W i.castSucc ⊓ H a
  have a : Layer N (W i.castSucc) (W i.succ) (c i) P := induced e h i
  apply le_antisymm
  · refine iSup_le fun j => ?_
    rintro _ ⟨v,hv,rfl⟩
    simpa using e.top i (k+2*j) j (seed_inside e h i (k+2*j) hv)
  change upper W H i k ≤ step N (W i.succ) (c i) P k
  generalize hd : (c i + n - 1 - k).toNat = d
  induction d using Nat.strong_induction_on generalizing k with
  | h d ih =>
    by_cases hd' : c i+n-1 ≤ k
    · rw [a.top hn k hd'];exact inf_le_left
    intro v hv
    obtain ⟨w,hw,hx⟩ := subtract e h i k hv
    rw [recurrence]
    have b : w ∈ step N (W i.succ) (c i) P (k+2) :=
      ih (c i+n-1-(k+2)).toNat (by omega) (k+2) rfl hw
    exact Submodule.mem_sup.mpr ⟨v-N w,hx,N w,⟨w,b,rfl⟩,sub_add_cancel _ _⟩

theorem reconstructed (h : Chain N W c) {n : ℕ} (hn : N^n=0) (j : Fin (l+1)) :
    tower N W c j = fun k => W j ⊓ H k := by
  induction j using Fin.induction with
  | zero => rw [zero,h.first];simp
  | succ i ih =>
    rw [succ,ih]
    exact funext (recovered e h hn i)

theorem passes (h : Chain N W c) {n : ℕ} (hn : N^n=0) : Passes N W c n := by
  intro i j _ _
  rw [Obstruction,reconstructed e h hn]
  exact necessary e h i j


end SharpPeriods.AdmissibleWeights
