module

public import PeriodRelativeBettiLadder.Action

@[expose] public section

/-!
# The horizontal sum in the two columns
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory

variable {N : ℕ} {C : Type*} [Category.{0} C] {V : Type} [AddCommGroup V] [Module ℂ V]

namespace Ladder

variable (T : Ladder N C)

abbrev Test (i : Column) (V : Type) := ∀ j : Column, j.index < N → (T.atCol j ⟶ T.atCol i) → V

def sweep (i : Column) (F : T.Test i V) :=
  ∑ j, T.action i (slot N j) (slot_le N j) (F (slot N j) (slot_le N j))

theorem sweep_a (i : ℕ) (hi : i < N) (F : T.Test (.a i) V) :
    T.sweep (.a i) F =
      (if h : i+1 < N then ∑ t, sign t.val • F (.a (i+1)) h (T.ambient.face i h t) else 0) +
        F (.b i) hi (T.link i hi) := by
  let s : ∀ j : Column, j.index < N → V := fun j h => T.action (.a i) j h (F j h)
  let a := fun j (h : j < N) => s (.a j) h
  let b := fun j (h : j < N) => s (.b j) h
  have ha : ∀ j h, j ≠ i+1 → a j h = 0 := fun j h e =>
    T.noEdge (i := .a i) (j := .a j) h _ e
  have hb : ∀ j h, j ≠ i → b j h = 0 := fun j h e =>
    T.noEdge (i := .a i) (j := .b j) h _ (fun k => e (Nat.succ.inj k))
  change ∑ j, s (slot N j) (slot_le N j) = _
  rw [sum_slot]
  change (∑ j : Fin N, a j.val j.isLt) + (∑ j : Fin N, b j.val j.isLt) = _
  rw [sum_place _ _ ha,sum_place _ _ hb,dite_eq_left hi,show b i hi = _ from T.ab i hi _]
  congr 1
  split
  · exact T.aa _ _ _
  rfl

theorem sweep_b (i : ℕ) (F : T.Test (.b i) V) :
    T.sweep (.b i) F =
      if h : i+1 < N then -∑ t, sign t.val • F (.b (i+1)) h (T.marked.face i h t) else 0 := by
  let s : ∀ j : Column, j.index < N → V := fun j h => T.action (.b i) j h (F j h)
  let b := fun j (h : j < N) => s (.b j) h
  have hb : ∀ j h, j ≠ i+1 → b j h = 0 := fun j h e =>
    T.noEdge (i := .b i) (j := .b j) h _ (fun k => e (Nat.succ.inj k))
  change ∑ j, s (slot N j) (slot_le N j) = _
  rw [sum_slot,show ∑ j : Fin N, s (.a j.val) j.isLt = 0 from Finset.sum_eq_zero fun j _ => T.ba _ _ _ _,zero_add]
  change (∑ j : Fin N, b j.val j.isLt) = _
  rw [sum_place _ _ hb]
  split
  · exact T.bb _ _ _
  rfl

end Ladder

end SharpPeriods.Hyperdescent.Pair
