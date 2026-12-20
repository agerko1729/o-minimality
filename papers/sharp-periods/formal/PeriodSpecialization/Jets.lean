module

public import PeriodSpecialization.Interval

@[expose] public section

/-!
# Normal and tangential differentiation on the graph
-/

namespace SharpPeriods.Specialization

open SharpPeriods.Lattice Nearby Submodule Function


set_option autoImplicit false

noncomputable section

/-!
## The graph direct image in the coordinate of a smooth divisor
-/

section Jets

/- We use sequences to avoid a support proof in each operation.
The module of the graph direct image consists of the finite sequences. -/
abbrev Jets (N : Type*) := ℕ → N

namespace Jets

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

def degree (x : Jets N) (k : ℕ) := ∀ i, k < i → x i = 0

def base (R N : Type*) [CommRing R] [AddCommGroup N] [Module R N] : N →ₗ[R] Jets N where
  toFun x i := if i = 0 then x else 0
  map_add' x y := by ext i; by_cases h : i = 0 <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i = 0 <;> simp [h]

@[simp] theorem base_zero (x : N) : base R N x 0 = x := rfl

@[simp] theorem base_succ (x : N) (i : ℕ) : base R N x (i+1) = 0 := rfl

theorem degree_zero {x : Jets N} (h : degree x 0) : x = base R N (x 0) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => exact h _ (Nat.succ_pos i)

/-- Multiplication by ∂ in the polynomial module. -/
def up (R N : Type*) [CommRing R] [AddCommGroup N] [Module R N] : Jets N →ₗ[R] Jets N where
  toFun x i := match i with
    | 0 => 0
    | j+1 => x j
  map_add' x y := by ext i; cases i <;> simp
  map_smul' a x := by ext i; cases i <;> simp

@[simp] theorem up_zero (x : Jets N) : up R N x 0 = 0 := rfl
@[simp] theorem up_succ (x : Jets N) (i : ℕ) : up R N x (i+1) = x i := rfl

/-- Multiplication by g−t in the graph of t=g. -/
def down (R N : Type*) [CommRing R] [AddCommGroup N] [Module R N] : Jets N →ₗ[R] Jets N where
  toFun x i := (i+1) • x (i+1)
  map_add' x y := by ext i; exact smul_add _ _ _
  map_smul' a x := by ext i; exact smul_comm _ _ _

@[simp] theorem down_apply (x : Jets N) (i : ℕ) :
    down R N x i = (i+1) • x (i+1) := rfl

@[simp] theorem down_base (x : N) : down R N (base R N x) = 0 := by ext; simp

theorem weyl (x : Jets N) : down R N (up R N x) = up R N (down R N x) + x := by
  funext i
  cases i with
  | zero => simp
  | succ i => simp only [down_apply,up_succ,Pi.add_apply]; exact succ_nsmul _ _

/-- Ambient multiplication by t. -/
def target (g : R) : Jets N →ₗ[R] Jets N := g • LinearMap.id - down R N

theorem target_apply (g : R) (x : Jets N) : target g x = g • x - down R N x := rfl

@[simp] theorem target_base (g : R) (x : N) :
    target g (base R N x) = base R N (g • x) := by rw [target_apply,down_base,sub_zero,map_smul]

theorem down_target (g : R) (x : Jets N) :
    down R N (target g x) = target g (down R N x) := by
  simp only [target_apply,map_sub,map_smul]

end Jets

end Jets

/-!
## Normal and tangential differentiation on the graph
-/

section Along

variable {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]

/-- The action of a vector field differentiating the equation of the
divisor to one, on a left differential module. -/
structure Normal (E : EulerOp R N) where
  deriv : N →+ N
  bracket : ∀ x, deriv (E.t • x) = x + E.t • deriv x
  euler : ∀ x, E.op x = E.t • deriv x

namespace Jets

variable {E : EulerOp R N} (D : Normal E)

def point : Jets N →+ Jets N where
  toFun x i := D.deriv (x i)
  map_zero' := by ext; exact map_zero _
  map_add' _ _ := by ext; exact map_add _ _ _

@[simp] theorem point_apply (x : Jets N) (i : ℕ) : point D x i = D.deriv (x i) := rfl

@[simp] theorem point_base (x : N) : point D (base R N x) = base R N (D.deriv x) := by
  ext i
  cases i <;> simp

theorem point_bracket (x : Jets N) : point D (E.t • x) = x + E.t • point D x := by
  ext i
  exact D.bracket _

theorem point_down (x : Jets N) : point D (down R N x) = down R N (point D x) := by
  ext i
  exact map_nsmul D.deriv _ _

/-- Tangential differentiation in the ambient source factor. -/
def along : Jets N →+ Jets N := point D - (up R N).toAddMonoidHom

theorem along_apply (x : Jets N) : along D x = point D x - up R N x := rfl

theorem along_target (x : Jets N) : along D (target E.t x) = target E.t (along D x) := by
  simp only [along_apply,target_apply,map_sub,point_bracket,map_smul,point_down,weyl]
  abel

/-- The target Euler operator, with the scalar shift for the
left-module convention. -/
def grade (E : EulerOp R N) (a : ℚ) : Jets N →ₗ[R] Jets N :=
  (target E.t).comp (up R N) - E.constants (a-1) • LinearMap.id

theorem grade_apply (a : ℚ) (x : Jets N) :
    grade E a x = target E.t (up R N x) - E.constants (a-1) • x := rfl

theorem grade_base (a : ℚ) (x : N) :
    base R N (E.step (a-1) x) = grade E a (base R N x) + target E.t (along D (base R N x)) := by
  rw [EulerOp.apply_step,D.euler,map_sub,map_smul,map_smul,grade_apply,along_apply,map_sub (target E.t),
    point_base,target_base,map_smul]
  abel

end Jets

end Along

end
end SharpPeriods.Specialization
