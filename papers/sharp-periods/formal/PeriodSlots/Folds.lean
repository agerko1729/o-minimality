module

public import PeriodSlots.Syntax

@[expose] public section

/-!
# Sizes of expanded sums and products
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Slots

open scoped BigOperators

open SharpLN SharpLN.LN SharpPeriods.Boxes Set MvPolynomial

namespace Tree.Represents

variable {ι : Type*} {n d c : ℕ} {f : ι → RealSpace n → ℝ}

theorem sum (s : Finset ι) (h : ∀ i, Represents (f i) d c) :
    Represents (fun x => ∑ i ∈ s, f i x) d (s.card*(c+1)+1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.const 0,.inl rfl,Nat.zero_le _,by simp [PolynomialTree.nodes],?_⟩
    intro x
    simp [PolynomialTree.poly]
  | @insert i s hi ih =>
    have hh := (h i).add ih
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    rwa [show (s.card+1)*(c+1)+1 = c+(s.card*(c+1)+1)+1 by ring]

theorem prod (s : Finset ι) (h : ∀ i, Represents (f i) d c) :
    Represents (fun x => ∏ i ∈ s, f i x) d (s.card*(c+1)+1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨.const 1,.inr rfl,Nat.zero_le _,by simp [PolynomialTree.nodes],?_⟩
    intro x
    simp [PolynomialTree.poly]
  | @insert i s hi ih =>
    have hh := (h i).mul ih
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi]
    rwa [show (s.card+1)*(c+1)+1 = c+(s.card*(c+1)+1)+1 by ring]

end Tree.Represents

end SharpPeriods.Slots
