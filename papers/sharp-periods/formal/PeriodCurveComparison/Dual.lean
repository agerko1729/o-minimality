module

public import PeriodCurveComparison.Arithmetic
public import PeriodDiagramKatz.Hom

@[expose] public section

/-!
# Global nilpotence in a chosen frame and on the dual connection
-/

noncomputable section

open Set Filter Function
open scoped Classical Topology Matrix

namespace SharpPeriods.CurveComparison

open Horizontal.Principal Descent SharpPeriods.Lattice
variable {s : Finset ℂ} {r : ℕ}
open Matrix
variable (Y : Matrix (Fin r) (Fin r) L)

def one : Descent.Basis L L 1 := (LinearEquiv.funUnique (Fin 1) L L).symm

theorem lifts : Extends (ordinary (n := 1)) ordinary := fun _ _ => rfl

theorem commute : Spread.Commuting (ordinary (n := 1)) := fun i j _ => by rw [Subsingleton.elim i j]

def dot : Mixed.Pair (connection Y) (connection (-Yᵀ)) (Mixed.unit commute) where
  map := dotProductBilin L L
  rule i u v := by
    change ordinary.diff i (u ⬝ᵥ v) = (ordinary.vector i u + u ᵥ* Y) ⬝ᵥ v +
      u ⬝ᵥ (ordinary.vector i v + v ᵥ* (-Yᵀ))
    rw [ordinary.dot,add_dotProduct,dotProduct_add,vecMul_neg,vecMul_transpose,dotProduct_neg,dotProduct_mulVec]
    abel

theorem dual (h : Mixed.Global (connection Y)) : Mixed.Global (connection (-Yᵀ)) := by
  refine Mixed.Global.separated one lifts (dot Y) ?_ h (Mixed.unit_constant commute).global
  intro x y he
  funext j
  have ht := DFunLike.congr_fun he (Pi.single j 1)
  change Pi.single j 1 ⬝ᵥ x = Pi.single j 1 ⬝ᵥ y at ht
  simpa only [single_one_dotProduct] using ht

variable {V : Type} [AddCommGroup V] [Module L V] (B : Connection (ordinary (n := 1)) V)
  (E : Descent.Basis L V r)

theorem standard (h : Mixed.Global B) : Mixed.Global (connection (B.matrix E 0)) := by
  have e : (fun _ => B.matrix E 0) = B.matrix E := funext fun i => by rw [Subsingleton.elim i 0]
  refine DiagramKatz.image one lifts ⟨E.toLinearMap,fun i v => ?_⟩ E.surjective h
  change E (B.op i v) = ordinary.row (fun _ => B.matrix E 0) i (E v)
  rw [e,B.action]

theorem of_basis {A : ℂ → Mat r} (h : Mixed.Global B) (ha : Represented s A (B.matrix E 0)) :
    Nilpotent s A :=
  ⟨_,ha,standard B E h⟩

end SharpPeriods.CurveComparison
