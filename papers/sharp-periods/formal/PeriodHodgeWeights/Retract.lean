module

public import PeriodHodgeWeights.Kernel

@[expose] public section

/-!
# Split generators over a ring in the nonpivot coordinates
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.HodgeWeights

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {n r : ℕ}
  (E : Module.Basis (Fin n) R V) (f : Fin r → Fin n) (c : Fin n → Fin r → R)

def eliminate (j : Fin n) : V := E j - ∑ i,c j i • E (f i)

abbrev width := Fintype.card (Rest f)
def index : Fin (width f) ≃ Rest f := (Fintype.equivFin _).symm

def back : V →ₗ[R] (Fin (width f) → R) :=
  LinearMap.pi fun i => (LinearMap.proj (index f i).val).comp E.equivFun.toLinearMap

theorem back_apply (i : Fin (width f)) (j : Fin n) :
    back E f (E j) i = if j = (index f i).val then 1 else 0 := by
  change E.equivFun (E j) _ = _
  simp

theorem back_zero (j : Fin r) : back E f (E (f j)) = 0 := by
  funext i
  rw [back_apply,ite_eq_right (fun h => (index f i).property ⟨j,h⟩)]
  rfl

theorem retract (j : Fin (width f)) :
    back E f (eliminate E f c (index f j)) = Pi.single j 1 := by
  simp only [eliminate,map_sub,map_sum,map_smul,back_zero,smul_zero,Finset.sum_const_zero,sub_zero]
  funext i
  rw [back_apply,Pi.single_apply]
  simp [Subtype.val_inj,eq_comm]

end SharpPeriods.HodgeWeights
