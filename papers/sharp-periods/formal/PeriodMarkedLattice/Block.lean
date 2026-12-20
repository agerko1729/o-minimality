module

public import PeriodMarkedLattice.Flags

@[expose] public section

/-!
# The lowering block has square zero over any coefficient ring
-/

noncomputable section

namespace SharpPeriods.MarkedLattice

open Set Function Filter BoundaryLattice BoundaryPull CurveTest CurveTest.DiscGerm
open SharpPeriods.Lattice (Row)
open scoped Topology Classical CurveTest CurveTest.DiscGerm
set_option autoImplicit false

variable {r l m n : ℕ}


section block
variable {R T : Type} [CommRing R] [CommRing T]

abbrev Grid (R : Type) (m n : ℕ) := Fin n → Fin m → R
def entries (a : Grid R m n) : MarkedLine.Index n m → MarkedLine.Index n m → R
  | .inr i,.inl j => a i j
  | _,_ => 0

def block (a : Grid R m n) : Sq R (m+n) := fun i j => entries a (slot m n i) (slot m n j)

theorem block_mul (a b : Grid R m n) : block a * block b = 0 := by
  ext i j
  change (∑ t,block a i t * block b t j)=0
  apply Finset.sum_eq_zero
  intro t _
  unfold block
  cases slot m n t <;> cases slot m n i <;> cases slot m n j <;> simp [entries]

theorem block_map (a : Grid R m n) (f : R →+* T) :
    (block a).map f=block (fun i j => f (a i j)) := by
  ext i j
  change f (entries a (slot m n i) (slot m n j))=entries _ _ _
  cases slot m n i <;> cases slot m n j <;> simp [entries]

theorem block_nil (a : Grid R m n) : IsNilpotent (block a) :=
  ⟨2,by rw [pow_two,block_mul]⟩
end block


end SharpPeriods.MarkedLattice
