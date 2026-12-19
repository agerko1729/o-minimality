module

public import PeriodGeometry.AlgebraicDerivative

@[expose] public section

/-!
# The product rule with a scalar coefficient
-/

namespace SharpPeriods.Cartan

open Set Filter
open scoped Topology

set_option autoImplicit false

noncomputable section

/-!
## Relative differential forms in a coordinate frame
-/

section Words

open SharpPeriods.Lattice

variable {I R : Type*} [CommRing R]

/-- An inhomogeneous form in a finite local frame. Alternation is
imposed as a linear condition on these coefficient functions. -/
abbrev Form (I R : Type*) := List I → R

def ins (i : I) : Form I R →ₗ[R] Form I R where
  toFun w v := w (i :: v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Skew (w : Form I R) := ∀ (u v : List I) (i j : I),
  w (u ++ i::j::v) = -w (u ++ j::i::v)

def forms (I R : Type*) [CommRing R] : Submodule R (Form I R) where
  carrier := {w | Skew w}
  zero_mem' _ _ _ _ := (neg_zero).symm
  add_mem' ha hb u v i j := by rw [Pi.add_apply,Pi.add_apply,ha u v i j,hb u v i j,neg_add]
  smul_mem' c _ h u v i j := by rw [Pi.smul_apply,Pi.smul_apply,h u v i j,smul_neg]

variable {w : Form I R}

theorem Skew.ins (h : Skew w) (i : I) : Skew (ins i w) :=
  fun u v j k => h (i :: u) v j k

theorem Skew.swap (h : Skew w) (i j : I) : Cartan.ins j (Cartan.ins i w) = -Cartan.ins i (Cartan.ins j w) :=
  funext fun v => h [] v i j

abbrev Frame (I R : Type*) [CommRing R] := I → RingDerivative R

def act (d : RingDerivative R) : Form I R →+ Form I R where
  toFun x v := d.op (x v)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

theorem act_ins (d : RingDerivative R) (i : I) (v : Form I R) : act d (ins i v) = ins i (act d v) := rfl

theorem Skew.act (h : Skew w) (d : RingDerivative R) : Skew (act d w) :=
  fun u v i j => (congrArg d.op (h u v i j)).trans (map_neg ..)

variable (D : Frame I R)

def commute := ∀ i j, Function.Commute (D i).op (D j).op

/-- The signed coordinate formula for the exterior derivative. -/
def differentiate (w : Form I R) : Form I R
  | [] => 0
  | i :: u => (D i).op (w u) - differentiate (ins i w) u

theorem differentiate_add (w t : Form I R) : differentiate D (w+t) = differentiate D w + differentiate D t := by
  funext u
  induction u generalizing w t with
  | nil => simp [differentiate]
  | cons i u ih => simp only [differentiate,Pi.add_apply,map_add,ih]; abel

def exterior : Form I R →+ Form I R := AddMonoidHom.mk' (differentiate D) (differentiate_add D)

@[simp] theorem exterior_nil (v : Form I R) : exterior D v [] = 0 := rfl

theorem exterior_cons (i : I) (v : Form I R) (u : List I) :
    exterior D v (i :: u) = (D i).op (v u) - exterior D (ins i v) u := rfl

theorem ins_exterior (i : I) (v : Form I R) : ins i (exterior D v) = act (D i) v - exterior D (ins i v) := rfl

end Words

/-!
## The exterior differential squares to zero
-/

section Diff

open SharpPeriods.Lattice

variable {I R : Type*} [CommRing R] {D : Frame I R} (P : RingDerivative R)

theorem acts_exterior (h : ∀ i, Function.Commute P.op (D i).op) (w : Form I R) :
    act P (exterior D w) = exterior D (act P w) := by
  funext u
  induction u generalizing w with
  | nil => exact map_zero P.op
  | cons i u ih =>
    change P.op ((D i).op (w u) - exterior D (ins i w) u) = (D i).op (P.op (w u)) - exterior D (ins i (act P w)) u
    rw [map_sub,h i]
    exact congrArg _ (ih (ins i w))

theorem square (h : commute D) (w : Form I R) : exterior D (exterior D w) = 0 := by
  funext u
  induction u generalizing w with
  | nil => rfl
  | cons i u ih =>
    rw [exterior_cons,ins_exterior,map_sub,← acts_exterior _ (h i),Pi.sub_apply,ih,Pi.zero_apply,sub_zero]
    exact sub_self _

theorem Skew.exterior {w : Form I R} (h : Skew w) : Skew (exterior D w) := by
  intro u v i j
  induction u generalizing w with
  | nil =>
    simp only [List.nil_append,exterior_cons,h.swap i j,map_neg,Pi.neg_apply]
    change _ - ((D j).op (w (i::v)) - _) = -(_ - ((D i).op (w (j::v)) - _))
    abel
  | cons t u ih =>
    rw [List.cons_append,List.cons_append,exterior_cons,exterior_cons,h u v i j,map_neg,ih (h.ins t)]
    abel

theorem at_degree {D : Frame I R} {w : Form I R} (u : List I)
    (h : ∀ t, t.length+1 = u.length → w t = 0) : exterior D w u = 0 := by
  induction u generalizing w with
  | nil => rfl
  | cons i v ih =>
    rw [exterior_cons,h v rfl,map_zero,ih (w := ins i w),sub_self]
    intro t ht
    exact h (i::t) (by simp only [List.length_cons,ht])

def switch (w : Form I R) : Form I R := fun v => (-1:R)^v.length * w v

theorem ins_switch (w : Form I R) (i : I) : ins i (switch w) = -switch (ins i w) := by
  ext u
  change (-1:R)^(u.length+1) * w (i::u) = -((-1:R)^u.length * w (i::u))
  rw [pow_succ]; ring

theorem act_switch (w : Form I R) : act P (switch w) = switch (act P w) := by
  ext v
  change P.op ((-1:R)^v.length * w v) = _
  have hz (k : ℕ) : P.op ((-1:R)^k) = 0 := by
    induction k with
    | zero => rw [pow_zero,P.one]
    | succ k ih => rw [pow_succ,mul_neg_one,map_neg,ih,neg_zero]
  rw [P.product,hz,zero_mul,zero_add]
  rfl

theorem exterior_switch (D : Frame I R) (w : Form I R) : exterior D (switch w) = -switch (exterior D w) := by
  funext u
  induction u generalizing w with
  | nil => simp [switch]
  | cons i v ih =>
    have hp := congrFun (act_switch (D i) w) v
    change (D i).op (switch w v) = (-1:R)^v.length * (D i).op (w v) at hp
    simp only [exterior_cons,hp,ins_switch,map_neg,Pi.neg_apply,ih]
    simp only [switch,List.length_cons,pow_succ,exterior_cons]
    ring

end Diff

/-!
## The product rule with a scalar coefficient
-/

section Wedge

open SharpPeriods.Lattice

variable {I R : Type*} [CommRing R] (D : Frame I R)

def wedge (u : I → R) (w : Form I R) : Form I R
  | [] => 0
  | i::v => u i * w v - wedge u (ins i w) v

theorem wedge_add (u : I → R) (w t : Form I R) : wedge u (w+t) = wedge u w + wedge u t := by
  funext v
  induction v generalizing w t with
  | nil => simp [wedge]
  | cons i v ih => simp only [wedge,Pi.add_apply,map_add,ih,mul_add]; abel

theorem wedge_smul (u : I → R) (a : R) (w : Form I R) : wedge u (a • w) = a • wedge u w := by
  funext v
  induction v generalizing w with
  | nil => simp [wedge]
  | cons i v ih => simp only [wedge,Pi.smul_apply,map_smul,ih,smul_eq_mul]; ring

def wedgeMap (u : I → R) : Form I R →ₗ[R] Form I R where
  toFun := wedge u
  map_add' := wedge_add u
  map_smul' := wedge_smul u

def grad (a : R) := fun i => (D i).op a

theorem exterior_smul (a : R) (w : Form I R) :
    exterior D (a • w) = wedgeMap (grad D a) w + a • exterior D w := by
  funext v
  induction v generalizing w with
  | nil => simp [wedgeMap,wedge]
  | cons i v ih =>
    rw [exterior_cons,Pi.smul_apply,smul_eq_mul,(D i).product,map_smul,ih]
    change _ - (wedge (grad D a) (ins i w) v + a * exterior D (ins i w) v) =
      ((D i).op a * w v - wedge (grad D a) (ins i w) v) + a * ((D i).op (w v) - exterior D (ins i w) v)
    ring

theorem wedge_zero (w : Form I R) : wedge 0 w = 0 := by
  funext v
  induction v generalizing w with
  | nil => rfl
  | cons i v ih => simp only [wedge,ih,Pi.zero_apply,zero_mul,sub_self]

theorem exterior_const {a : R} (ha : ∀ i, (D i).op a = 0) (w : Form I R) : exterior D (a • w) = a • exterior D w := by
  rw [exterior_smul,show grad D a = 0 from funext ha,show wedgeMap 0 w = 0 from wedge_zero _,zero_add]

def signMap (I R : Type*) [CommRing R] : Form I R →ₗ[R] Form I R where
  toFun := switch
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' _ _ := funext fun _ => mul_left_comm ..

theorem sign_sign (w : Form I R) : signMap I R (signMap I R w) = w := by
  funext v
  change (-1:R)^v.length * ((-1:R)^v.length * w v) = w v
  rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

theorem Skew.sign {w : Form I R} (h : Skew w) : Skew (signMap I R w) := by
  intro u v i j
  change switch w _ = -switch w _
  simp only [switch,List.length_append,List.length_cons,h u v i j,mul_neg]

end Wedge

end
end SharpPeriods.Cartan
