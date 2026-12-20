module

public import PeriodMarkedLattice.Coordinates

@[expose] public section

/-!
# Weight and Hodge steps in the logarithmic basis
-/

noncomputable section

namespace SharpPeriods.MarkedLattice

open Set Function Filter BoundaryLattice BoundaryPull CurveTest CurveTest.DiscGerm
open SharpPeriods.Lattice (Row)
open scoped Topology Classical CurveTest CurveTest.DiscGerm
set_option autoImplicit false

variable {r l m n : ℕ}


abbrev slot (m n : ℕ) : Fin (m+n) ≃ MarkedLine.Index n m := finSumFinEquiv.symm
def left (m n : ℕ) := range ((slot m n).symm ∘ Sum.inl)
def right (m n : ℕ) := range ((slot m n).symm ∘ Sum.inr)

def weights (m n : ℕ) : Fin 3 → Set (Fin (m+n)) := ![∅,left m n,univ]
def hodge (m n : ℕ) (p : ℤ) : Set (Fin (m+n)) := if p≤0 then univ else if p=1 then right m n else ∅

abbrev W (R : Type) [CommRing R] (m n : ℕ) := band R ∘ weights m n
abbrev H (R : Type) [CommRing R] (m n : ℕ) := band R ∘ hodge m n

theorem flags (R : Type) [Field R] (m n : ℕ) : BoundaryFlag.Flags (H R m n) (W R m n) := by
  refine ⟨?_,?_,⟨0,all R⟩,⟨2,empty R⟩,empty R,all R⟩
  · intro a b e
    apply mono
    by_cases h : a≤0
    · simp [hodge,h]
    by_cases k : b=1
    · have t : a=b := by omega
      rw [t]
    simp [hodge,k,show ¬ b≤0 by omega]
  intro i j t
  apply mono
  fin_cases i <;> fin_cases j <;> simp [weights] at *

section basis
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] (b : Module.Basis (MarkedLine.Index n m) R V)

def frame := b.reindex (slot m n).symm
def read : Row R (m+n) ≃ₗ[R] V := (frame b).equivFun.symm

theorem step {I : Type} (g : I → MarkedLine.Index n m) :
    (band R (range ((slot m n).symm ∘ g))).map (read b).toLinearMap=Submodule.span R (range (b ∘ g)) := by
  rw [support,Submodule.map_span,← Set.range_comp,← Set.range_comp]
  apply congrArg (fun s => Submodule.span R (range s))
  funext i
  simp [read,frame,Pi.basisFun_apply]

end basis


end SharpPeriods.MarkedLattice
