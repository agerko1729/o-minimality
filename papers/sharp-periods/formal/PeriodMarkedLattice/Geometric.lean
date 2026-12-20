module

public import PeriodMarkedLattice.Pullback
public import PeriodMarkedLattice.Comparison
public import PeriodAlgebraicBundleRelative.Standard

@[expose] public section

/-!
# The Euler matrix is the Gauss–Manin matrix of the whole marked pair
-/

noncomputable section

namespace SharpPeriods.MarkedLattice

open Set Function Filter BoundaryLattice BoundaryPull CurveTest CurveTest.DiscGerm
open SharpPeriods.Lattice (Row)
open scoped Topology Classical CurveTest CurveTest.DiscGerm
set_option autoImplicit false

variable {r l m n : ℕ}


variable {B : Type} [CommRing B] [Algebra ℂ B] {P : DeligneKummer.Poles B n}
  (M : DeligneKummer.Marks P m) (T : Coframe.Coordinates ℂ B (Fin r))

theorem sub : (DeligneLine.D M).Sub T := by
  intro i
  have := DeligneLine.verified.smooth M i
  exact AlgebraicBundleRelative.smooth_submersive B ((DeligneLine.D M).R i) T

attribute [local instance] DeligneLine.base

def geometric (i : Fin r) : Sq B (m+n) := fun a b =>
  (frame (DeligneLine.basis M)).equivFun (DeligneLine.op M T (sub M T) i (frame (DeligneLine.basis M) a)) b

theorem connection_eq : geometric M T=logarithmic T M.ratio := by
  funext i a b
  rw [geometric,frame,Module.Basis.reindex_apply,Module.Basis.equivFun_apply,Module.Basis.repr_reindex_apply]
  change (DeligneLine.basis M).equivFun _ _=_
  rw [DeligneLine.matrix,Equiv.symm_symm]
  unfold logarithmic block
  cases slot m n a <;> cases slot m n b <;> rfl

theorem geometric_pull (g : B →ₐ[ℂ] K) :
    BoundaryLattice.pull T.x (geometric M T) g=eulerMatrix (mapped g M.ratio) := by
  rw [connection_eq,pull]


end SharpPeriods.MarkedLattice
