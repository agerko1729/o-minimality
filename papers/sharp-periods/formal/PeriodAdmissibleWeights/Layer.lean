module

public import Mathlib.LinearAlgebra.Quotient.Basic

@[expose] public section

/-!
# One new weight step of the monodromy filtration
-/

noncomputable section

namespace SharpPeriods.AdmissibleWeights

open Set Function

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

/-- The old weight space is `X`, the new one `Y`, and `c` the center
on their quotient. The filtration `P` on `X` is written in the
ambient module. -/
structure Layer (N : Module.End R V) (X Y : Submodule R V) (c : ℤ)
    (P : ℤ → Submodule R V) : Prop where
  inclusion : X ≤ Y
  before : MapsTo N X X
  after : MapsTo N Y Y
  bound : ∀ k, P k ≤ X
  mono : Monotone P
  move : ∀ k, MapsTo N (P k) (P (k-2))
  low : ∃ a, P a = ⊥
  high : ∃ b, P b = X
  reflect : ∀ (k : ℤ) (j : ℕ), c+j ≤ k+1 → X ⊓ (P (k-2*j)).comap (N^j) ≤ P k

variable (N : Module.End R V) (X Y : Submodule R V) (c : ℤ) (P : ℤ → Submodule R V)

/-- The obstruction is an inclusion between explicit submodules. -/
def Test (j : ℕ) : Prop :=
  X ⊓ Y.map (N^j) ≤ P (c-j-1) ⊔ X.map (N^j)

def length (k : ℤ) : ℕ := (k-c+1).toNat

/-- Possible lifts of the primitive generators, with the error under
a power of the operator in the old weight step. -/
def seed (k : ℤ) := Y ⊓ (P (k-2*length c k)).comap (N^length c k)

def term (k : ℤ) (j : ℕ) := (seed N Y c P (k+2*j)).map (N^j)

def step (k : ℤ) := ⨆ j, term N Y c P k j

theorem start (k : ℤ) : seed N Y c P k ≤ step N Y c P k := by
  intro v hv
  apply le_iSup (term N Y c P k) 0
  exact ⟨v,by simpa using hv,rfl⟩

theorem shift (k : ℤ) (j r : ℕ) :
    (term N Y c P k j).map (N^r) = term N Y c P (k-2*r) (r+j) := by
  simp only [term, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_add]
  rw [show k-2*(r:ℤ)+2*↑(r+j)=k+2*j by omega]

theorem power (k : ℤ) (r : ℕ) :
    MapsTo (N^r : Module.End R V) (step N Y c P k) (step N Y c P (k-2*r)) := by
  change step N Y c P k ≤ (step N Y c P (k-2*r)).comap (N^r)
  apply Submodule.map_le_iff_le_comap.mp
  rw [step, Submodule.map_iSup]
  exact iSup_le fun j => (shift N Y c P k j r).le.trans (le_iSup _ _)

theorem recurrence (k : ℤ) :
    step N Y c P k = seed N Y c P k ⊔ (step N Y c P (k+2)).map N := by
  apply le_antisymm
  · refine iSup_le fun j => ?_
    cases j with
    | zero =>
      rintro _ ⟨v,hv,rfl⟩
      apply (show seed N Y c P k ≤ _ from le_sup_left)
      simpa using hv
    | succ j =>
      have e := shift N Y c P (k+2) j 1
      simp only [pow_one, Nat.cast_one, mul_one, add_sub_cancel_right, Nat.one_add] at e
      rw [← e]
      exact (Submodule.map_mono (le_iSup (term N Y c P (k+2)) j)).trans le_sup_right
  · refine sup_le (start N Y c P k) (Submodule.map_le_iff_le_comap.mpr ?_)
    have h := power N Y c P (k+2) 1
    simp only [pow_one, Nat.cast_one, mul_one, add_sub_cancel_right] at h
    exact h

end SharpPeriods.AdmissibleWeights
