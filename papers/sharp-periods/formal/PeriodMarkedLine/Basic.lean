module

public import PeriodCycles.Homology
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# The pair consisting of a punctured complex affine line and finite markings
-/

noncomputable section

namespace SharpPeriods.MarkedLine

open Set Function CategoryTheory
set_option autoImplicit false

variable {n m : ℕ} (a : Fin n → ℂ) (b : Fin (m+1) → ℂ)


/-- The complementary point at infinity is implicit. -/
def domain : Set ℂ := {z | ∀ i,z≠a i}
abbrev Line := ↥(domain a)

def marks : Set (Line a) := {z | ∃ j,z.val=b j}
abbrev pair := TopPair.ofSubset (X:=TopCat.of (Line a)) (marks a b)

structure Distinct : Prop where
  poles : Injective a
  marks : Injective b
  avoids : ∀ j i,b j≠a i

variable {a b} (h : Distinct a b)
def Distinct.mark (j : Fin (m+1)) : Line a := ⟨b j,h.avoids j⟩

theorem Distinct.member (j : Fin (m+1)) : h.mark j ∈ MarkedLine.marks a b := ⟨j,rfl⟩

theorem Distinct.range : Set.range h.mark = MarkedLine.marks a b := by
  ext z
  constructor
  · rintro ⟨j,rfl⟩;exact h.member j
  rintro ⟨j,hj⟩
  exact ⟨j,Subtype.ext hj.symm⟩


end SharpPeriods.MarkedLine
