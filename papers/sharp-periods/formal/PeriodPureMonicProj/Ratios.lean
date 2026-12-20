module

public import PeriodPureMonicProj.Coordinates

@[expose] public section

/-! # Dehomogenization on the two distinguished affine opens -/

noncomputable section
open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureMonicProj
open Koszul Schemes PureCurve PureAdjunction PureMonic LaurentPolynomial
variable {m d : ℕ} (H : Data m d)
open SmoothProj

abbrev J (d : ℕ) := PureProj.join (W d) (E d)
abbrev l (d : ℕ) : basic (W d) ≤ J d := PureProj.left ..
abbrev r (d : ℕ) : basic (E d) ≤ J d := PureProj.right ..
abbrev frac := Proj.frac ℂ (p H)
abbrev UnitFace (S : Face (Index d)) := ∀j ∈ S.val,IsUnit (q H j)

theorem mW : W d ∈ (basic (W d)).val := by simp [basic]
theorem mE : E d ∈ (basic (E d)).val := by simp [basic]
theorem wJ : W d ∈ (J d).val := l d mW
theorem eJ : E d ∈ (J d).val := r d mE

theorem units : UnitFace H (J d) := by
  intro j hj
  change j ∈ ({W d} ∪ {E d} : Finset _) at hj
  rcases Finset.mem_union.mp hj with a | b
  · rw [Finset.mem_singleton.mp a,qw];exact isUnit_one
  rw [Finset.mem_singleton.mp b,qe];exact τ_unit ..

theorem wunit : UnitFace H (basic (W d)) := fun j a => units H j (l d a)
theorem eunit : UnitFace H (basic (E d)) := fun j a => units H j (r d a)

variable {S : Face (Index d)} (h : UnitFace H S)
abbrev test := PureCone.affine (q H) S h

theorem valueW (a : W d ∈ S.val) (j : Index d) : test H h (frac H S j (W d) a) = q H j := by
  have e := PureCone.ratio (q H) S h j _ a
  rw [qw,mul_one] at e
  exact e

theorem valueE (a : E d ∈ S.val) (j : Index d) :
    test H h (frac H S j (E d) a) = τ H (-(d:ℤ)) * q H j := by
  apply (h _ a).mul_right_cancel
  rw [PureCone.ratio,qe,mul_right_comm,←τ_add,neg_add_cancel,τ_zero,one_mul]

theorem getW (a : W d ∈ S.val) (n b) :
    test H h (frac H S (i d n b) (W d) a) = H.u (X H.f ^ n) := by
  rw [valueW,qi,map_pow,u_x,τ_pow,mul_one]

theorem getE (a : E d ∈ S.val) (n b) :
    test H h (frac H S (i d n b) (E d) a) = H.v (X H.g ^ (d-n)) := by
  rw [valueE,qi,map_pow,v_x,τ_pow,←τ_add]
  congr 1;omega

theorem branchW (a : W d ∈ S.val) : test H h (frac H S (M d) (W d) a) = H.u (y H.f) := by
  rw [valueW,qm,u_y]

theorem branchE (a : E d ∈ S.val) : test H h (frac H S (M d) (E d) a) = H.v (y H.g) := by
  rw [valueE,qm,v_y]

end SharpPeriods.PureMonicProj
