module

public import PeriodTensorConnection.Split

@[expose] public section

/-!
# Base change of a split module using its dual generators
-/

noncomputable section

open Set Function TensorProduct
open scoped Classical TensorProduct

namespace SharpPeriods.TensorConnection

variable {A B M V : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  [AddCommGroup M] [Module A M] [AddCommGroup V] [Module B V]
  {n : ℕ} (D : Coframe.Coordinates ℂ A (Fin n)) (F : FormalConnection.Flat A M)
  (S : Split A M) (f : A →ₐ[ℂ] B)

structure System (V : Type) [AddCommGroup V] [Module B V] where
  map : M →+ V
  scale : ∀ (a : A) x, map (a • x) = f a • map x
  repr : V →ₗ[B] (Fin S.n → B)
  value : ∀ x i, repr (map x) i = f (S.ins x i)
  expand : ∀ w, ∑ i, repr w i • map (S.vec i) = w

theorem Split.expand_module (x : M) : ∑ i, S.ins x i • S.vec i = x := by
  have h := congrArg S.out ((FreeConnection.standard A S.n).sum_repr (S.ins x))
  simpa only [FreeConnection.standard,Pi.basisFun_repr, map_sum,map_smul,S.left,Split.vec] using h

namespace System

variable {S f} (e : System S f V) {W : Type} [AddCommGroup W] [Module B W]

def lift (l : M →+ W) : V →ₗ[B] W where
  toFun w := ∑ i, e.repr w i • l (S.vec i)
  map_add' _ _ := by simp only [map_add,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul,RingHom.id_apply]

theorem mapped (l : M →+ W) (hl : ∀ a x, l (a • x) = f a • l x) (x : M) :
    e.lift l (e.map x) = l x := by
  change (∑ i, e.repr (e.map x) i • l (S.vec i)) = _
  simp only [e.value,← hl,← map_sum,S.expand_module]

theorem determines {l r : V →ₗ[B] W} (h : ∀ x, l (e.map x) = r (e.map x)) : l = r := by
  apply LinearMap.ext
  intro w
  rw [← e.expand w]
  simp only [map_sum,map_smul,h]

end System

open AlgebraicBundle FreeConnection
open scoped AlgebraicGeometry Schemes

def Split.system (U : Op (space A)) : System S (fromRing U) (Op.sections U S.sh) where
  map := S.assign U
  scale := S.assign_smul U
  repr := (localFrame U S.n).equivFun.toLinearMap.comp (S.inject U)
  value x i := by
    change (localFrame U S.n).repr (S.inject U (S.assign U x)) i = _
    rw [S.inject_assign]
    exact copy_repr _ _ _ _
  expand := S.expand U

end SharpPeriods.TensorConnection
