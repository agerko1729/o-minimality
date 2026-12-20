module

public import PeriodMarkedLattice.Block

@[expose] public section

/-!
# Returning to the actual Betti stalk and comparing the residue sign
-/

noncomputable section

namespace SharpPeriods.MarkedLattice

open Set Function Filter BoundaryLattice BoundaryPull CurveTest CurveTest.DiscGerm
open SharpPeriods.Lattice (Row)
open scoped Topology Classical CurveTest CurveTest.DiscGerm
set_option autoImplicit false

variable {r l m n : ℕ}


open MarkedMotion MarkedLine

theorem expansion {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (b : Module.Basis (Index n m) R V) (v : Row R (m+n)) :
    read b v=∑ i,v ((slot m n).symm i) • b i := by
  rw [read,Module.Basis.equivFun_symm_apply,← (slot m n).sum_comp]
  simp [frame]

variable {S : Type} [TopologicalSpace S] (F : Family S n m) (x : S)

abbrev betti := read (basis (F.distinct x))

theorem weight : (W ℂ m n 1).map (betti F x).toLinearMap=MarkedWeights.bottom F x := by
  refine (step (basis (F.distinct x)) Sum.inl).trans ?_
  simp [comp_def,forms]

theorem hodge_step : (H ℂ m n 1).map (betti F x).toLinearMap=MarkedWeights.top F x := by
  refine (step (basis (F.distinct x)) Sum.inr).trans ?_
  simp [comp_def,forms]

theorem scalar (i : Fin (m+n)) :
    betti F x (Pi.single i 1)=forms (F.distinct x) (slot m n i) := by
  simp [betti,read,frame]

theorem residue (A : ArrayLog n m) :
    (betti F x).toLinearMap.comp (block A).vecMulLinear=
      -(MarkedWeights.shear F x A).comp (betti F x).toLinearMap := by
  refine (Pi.basisFun ℂ (Fin (m+n))).ext fun i => ?_
  rw [Pi.basisFun_apply]
  change betti F x (Matrix.vecMul (Pi.single i 1) (block A))=
    -MarkedWeights.shear F x A (betti F x (Pi.single i 1))
  rw [Matrix.single_one_vecMul,scalar,betti,expansion,Fintype.sum_sum_type]
  cases h : slot m n i <;> simp [block,h,entries,forms,shift]


end SharpPeriods.MarkedLattice
