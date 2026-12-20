module

public import PeriodAlgebraicBundle.Connection

@[expose] public section

/-! # Differential operators on a complex algebra -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Operators
variable {K : Type} [CommRing K] [Algebra ℂ K]

abbrev Op (K : Type) [CommRing K] [Algebra ℂ K] := Module.End ℂ K

def left (c : K) : Op K := LinearMap.mulLeft ℂ c
def bracket (D : Op K) (c : K) := D * left c - left c * D

theorem acts (D : Op K) (a x : K) : bracket D a x = D (a*x) - a*(D x) := rfl

theorem bracket_zero (a : K) : bracket 0 a = 0 := by simp [bracket]

theorem bracket_one (a : K) : bracket 1 a = 0 := by simp [bracket]

theorem bracket_left (a b : K) : bracket (left a) b = 0 := by
  ext x
  exact sub_eq_zero.mpr (mul_left_comm a b x)

theorem bracket_add (D E : Op K) (a : K) : bracket (D+E) a = bracket D a + bracket E a := by
  simp only [bracket,add_mul,mul_add]
  abel

theorem bracket_neg (D : Op K) (a : K) : bracket (-D) a = -(bracket D a) := by
  ext x
  change -D (a*x)-a*(-D x) = -(D (a*x)-a*D x)
  rw [mul_neg]
  abel

theorem bracket_mul (D E : Op K) (a : K) : bracket (D*E) a = D * bracket E a + bracket D a * E := by
  simp only [bracket,mul_sub,sub_mul,mul_assoc]
  abel

theorem bracket_derivation (D : Derivation ℂ K K) (a : K) :
    bracket D.toLinearMap a = left (D a) := by
  ext x
  change D (a*x)-a*D x = D a*x
  simp only [D.leibniz,smul_eq_mul,add_sub_cancel_left,mul_comm x]

/-- The bound is strict. Multiplication has order less than one. -/
def Order : ℕ → Op K → Prop
  | 0, D => D = 0
  | n+1, D => ∀ a, Order n (bracket D a)

namespace Order

variable {n m : ℕ} {D E : Op K}

theorem zero (n : ℕ) : Order n (0 : Op K) := by
  induction n with
  | zero => rfl
  | succ n ih => intro a; rw [bracket_zero]; exact ih

theorem one : Order 1 (1 : Op K) := bracket_one

theorem constant (a : K) : Order 1 (left a) := bracket_left a

theorem deriv (d : Derivation ℂ K K) : Order 2 d.toLinearMap := by
  intro a
  rw [bracket_derivation]
  exact constant _

theorem next (h : Order n D) : Order (n+1) D := by
  induction n generalizing D with
  | zero => exact (show D = 0 from h).symm ▸ zero 1
  | succ n ih => exact fun a => ih (h a)

theorem mono (h : Order n D) (he : n ≤ m) : Order m D := by
  induction m, he using Nat.le_induction with
  | base => exact h
  | succ _ _ ih => exact ih.next

theorem add (h : Order n D) (g : Order n E) : Order n (D+E) := by
  induction n generalizing D E with
  | zero => simp only [Order] at *; rw [h,g,add_zero]
  | succ n ih => intro a; rw [bracket_add]; exact ih (h a) (g a)

theorem neg (h : Order n D) : Order n (-D) := by
  induction n generalizing D with
  | zero => simp only [Order] at *; rw [h,neg_zero]
  | succ n ih => intro a; rw [bracket_neg]; exact ih (h a)

theorem mul (h : Order (n+1) D) (g : Order (m+1) E) : Order (n+m+1) (D*E) := by
  induction n generalizing m D E with
  | zero =>
    rw [zero_add]
    induction m generalizing E with
    | zero =>
      intro a
      rw [bracket_mul,show bracket D a=0 from h a,show bracket E a=0 from g a,mul_zero,zero_mul,add_zero]
      rfl
    | succ m ih => intro a; rw [bracket_mul,show bracket D a=0 from h a,zero_mul,add_zero]; exact ih (g a)
  | succ n ih =>
    induction m generalizing E with
    | zero =>
      intro a
      rw [bracket_mul,show bracket E a=0 from g a,mul_zero,zero_add]
      exact ih (h a) g
    | succ m im =>
      intro a
      rw [bracket_mul]
      refine (im (g a)).add ?_
      simpa only [Nat.add_succ,Nat.succ_add] using ih (h a) g

end Order

end SharpPeriods.AlgebraicBundle.Operators


end

/-! ## The action of a differential operator on a module -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle.Operators
variable {K : Type} [CommRing K] [Algebra ℂ K]

/-- Grothendieck differential operators, with composition as the product. -/
def ring (K : Type) [CommRing K] [Algebra ℂ K] : Subring (Op K) where
  carrier := {D | ∃ n, Order (n+1) D}
  zero_mem' := ⟨0,Order.zero 1⟩
  one_mem' := ⟨0,Order.one⟩
  neg_mem' := fun ⟨n,h⟩ => ⟨n,h.neg⟩
  mul_mem' := fun ⟨n,h⟩ ⟨m,g⟩ => ⟨n+m,h.mul g⟩
  add_mem' := fun ⟨n,h⟩ ⟨m,g⟩ => ⟨n+m,(h.mono (by omega)).add (g.mono (by omega))⟩

def mult (a : K) : ring K := ⟨left a,0,Order.constant a⟩
def field (δ : Derivation ℂ K K) : ring K := ⟨δ.toLinearMap,1,Order.deriv δ⟩

theorem field_add (u v : Derivation ℂ K K) : field (u+v) = field u + field v := by
  exact Subtype.ext (LinearMap.ext (fun _ => rfl))

theorem field_smul (a : K) (u : Derivation ℂ K K) : field (a • u) = mult a * field u := by
  exact Subtype.ext (LinearMap.ext (fun _ => rfl))

theorem field_bracket (u v w : Derivation ℂ K K) (h : ∀ c, w c = u (v c) - v (u c)) :
    field w = field u * field v - field v * field u := Subtype.ext (LinearMap.ext h)

theorem field_mult (u : Derivation ℂ K K) (a : K) : field u * mult a = mult (u a) + mult a * field u :=
  sub_eq_iff_eq_add.mp (Subtype.ext (bracket_derivation u a))

/-- A left action extending multiplication by regular functions. -/
structure Left (K Y : Type) [CommRing K] [Algebra ℂ K] [AddCommGroup Y] [Module K Y] where
  act : ring K →+* AddMonoid.End Y
  scalar : ∀ a w, act (mult a) w = a • w

variable {Y : Type} [AddCommGroup Y] [Module K Y] (F : Left K Y)

def apply : Derivation ℂ K K →ₗ[K] Y →+ Y where
  toFun δ := F.act (field δ)
  map_add' _ _ := by rw [field_add,map_add]; rfl
  map_smul' a δ := by
    rw [field_smul,map_mul]
    ext w
    exact F.scalar _ _

def flat : FormalConnection.Flat K Y where
  apply := apply F
  leibniz δ a w := by
    change F.act (field δ) (a • w) = _
    rw [← F.scalar]
    change (F.act (field δ) * F.act (mult a)) w = _
    rw [← map_mul,field_mult,map_add,map_mul]
    exact congrArg₂ (· + ·) (F.scalar (δ a) w) (F.scalar a _)
  bracket u v w h x := by
    change F.act (field w) x = _
    rw [field_bracket u v w h,map_sub,map_mul,map_mul]
    rfl

end SharpPeriods.AlgebraicBundle.Operators


end

/-! ## A left differential module gives a flat algebraic connection -/

noncomputable section
set_option autoImplicit false
open Set Function Filter
open scoped Classical Topology
namespace SharpPeriods.AlgebraicBundle
open CategoryTheory AlgebraicGeometry SharpLN.LN
open scoped AlgebraicGeometry Schemes
variable {X : Schemes.Space} (M : X.left.Modules)

/-- An action on the sheaf of all finite-order differential operators,
specified on the affine site. On nested affines the action commutes
with restriction whenever the operators commute with restriction. -/
structure DModule where
  affine : ∀ U : Op X, Operators.Left (Op.ring U) (Op.sections U M)
  res : ∀ {U V : Op X} (h : V ≤ U) (P : Operators.ring (Op.ring U)) (Q : Operators.ring (Op.ring V)),
    (∀ a, Q.val (Op.res U V h a) = Op.res U V h (P.val a)) →
    ∀ w, Stalk.cut M (show V.val ≤ U.val from h) ((affine U).act P w) =
      (affine V).act Q (Stalk.cut M (show V.val ≤ U.val from h) w)

variable {M}

def DModule.connection (L : DModule M) : Connection M where
  affine U := Operators.flat (L.affine U)
  res h _ _ he w := L.res h (Operators.field _) (Operators.field _) he w

end SharpPeriods.AlgebraicBundle
