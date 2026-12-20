module

public import PeriodRelativeBettiComplex.Quasi

@[expose] public section

/-!
# Totalization of a first-quadrant bicomplex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

def sign (i : ℕ) : ℂ := (-1)^i

@[simp] theorem sign_sq (i : ℕ) : sign i * sign i = 1 := by
  rw [sign,← mul_pow]
  simp

@[simp] theorem sign_next (i : ℕ) : sign (i+1) = -sign i := by simp [sign,pow_succ]

@[simp] theorem sign_zero : sign 0 = 1 := rfl

structure Rows where
  row : ℕ → Complex
  step : ∀ i, Map (row (i+1)) (row i)
  square : ∀ i x, step i (step (i+1) x) = 0

namespace Rows

variable (R : Rows)

abbrev V := ∀ i, (R.row i).V

def grade (k : ℤ) : Submodule ℂ R.V where
  carrier := {z | ∀ i, z i ∈ (R.row i).grade (k-i)}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' h h' i := Submodule.add_mem _ (h i) (h' i)
  smul_mem' a _ h i := Submodule.smul_mem _ a (h i)

def d : R.V →ₗ[ℂ] R.V where
  toFun z i := R.step i (z (i+1)) + sign i • (R.row i).d (z i)
  map_add' _ _ := by ext; simp [add_add_add_comm]
  map_smul' a x := by
    funext i
    change R.step i (a • _) + sign i • (R.row i).d (a • _) = a • (_ + _)
    rw [Map.smul,map_smul,smul_add,smul_comm (sign i)]

theorem d_eq (z : R.V) (i : ℕ) :
    R.d z i = R.step i (z (i+1)) + sign i • (R.row i).d (z i) := rfl

theorem negative (k : ℤ) (h : k < 0) : R.grade k = ⊥ := by
  apply bot_unique
  intro x hx
  exact funext fun i => (R.row i).neg_zero (hx i) (by omega)

theorem lowers {k : ℤ} {x : R.V} (h : x ∈ R.grade k) : R.d x ∈ R.grade (k-1) := by
  intro i
  rw [d_eq]
  refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ ?_)
  · rw [show k-1-i = k-↑(i+1) by omega]
    exact (R.step i).graded (h _)
  · rw [show k-1-i = k-i-1 by omega]
    exact (R.row i).lowers (h _)

theorem twice (x : R.V) : R.d (R.d x) = 0 := by
  funext i
  rw [d_eq,d_eq,d_eq,Map.add,Map.smul,R.square,zero_add,map_add,map_smul,
    (R.row i).square,smul_zero,add_zero,(R.step i).commutes,sign_next,neg_smul,neg_add_cancel]
  rfl

abbrev total : Complex := ⟨R.V,R.grade,R.negative,R.d,R.lowers,R.twice⟩

abbrev tail : Rows := ⟨fun i => R.row (i+1),fun i => R.step (i+1),fun i => R.square (i+1)⟩

def augment : Map R.tail.total (R.row 0) where
  toLinear := (R.step 0).toLinear.comp (LinearMap.proj 0)
  graded h := (R.step 0).graded (by simpa [LinearMap.proj_apply] using h 0)
  commutes x := by
    change (R.row 0).d (R.step 0 (x 0)) = R.step 0 (R.step 1 (x 1) + sign 0 • (R.row 1).d (x 0))
    rw [Map.add,R.square 0]
    simp only [zero_add,sign_zero,one_smul,Map.commutes]

end Rows

end SharpPeriods.Hyperdescent
