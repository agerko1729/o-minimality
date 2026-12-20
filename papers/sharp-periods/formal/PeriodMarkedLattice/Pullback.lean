module

public import PeriodMarkedLattice.Euler
public import PeriodDeligneLine

@[expose] public section

/-!
# Pullback of the logarithmic connection of algebraic units
-/

noncomputable section

namespace SharpPeriods.MarkedLattice

open Set Function Filter BoundaryLattice BoundaryPull CurveTest CurveTest.DiscGerm
open SharpPeriods.Lattice (Row)
open scoped Topology Classical CurveTest CurveTest.DiscGerm
set_option autoImplicit false

variable {r l m n : ℕ}


variable {B : Type} [CommRing B] [Algebra ℂ B]
  (T : Coframe.Coordinates ℂ B (Fin r)) (g : B →ₐ[ℂ] K)

def d : Spread.Cross g.toRingHom where
  op := euler.op.comp g.toRingHom.toAddMonoidHom
  product a b := by
    change euler.op (g (a*b))=_
    rw [map_mul,euler.product]
    rfl

theorem derivation (v : B) :
    euler.op (g v)=∑ i,euler.op (g (T.x i)) * g ((T.frame i).op v) :=
  T.chain (d g) (fun c => by
    change euler.op (g (algebraMap ℂ B c))=0
    rw [AlgHom.commutes,DiscGerm.scalar,euler_const]) v

theorem logder (v : Bˣ) :
    ∑ i,euler.op (g (T.x i)) * g (DeligneLine.logder T i v)=euler.op (g (v:B))/g (v:B) := by
  rw [derivation T g (v:B),Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DeligneLine.logder,map_mul,map_units_inv,div_eq_mul_inv]
  ac_rfl

variable (u : Fin n → Fin m → Bˣ)
def mapped : Fin n → Fin m → Kˣ := fun i j => Units.map g.toMonoidHom (u i j)
def logarithmic (t : Fin r) := block (fun i j => DeligneLine.logder T t (u i j))

theorem pull : BoundaryLattice.pull T.x (logarithmic T u) g=eulerMatrix (mapped g u) := by
  ext a b
  unfold BoundaryLattice.pull logarithmic eulerMatrix block
  cases slot m n a <;> cases slot m n b <;> simp only [entries,map_zero,mul_zero,Finset.sum_const_zero]
  exact logder T g _


end SharpPeriods.MarkedLattice
