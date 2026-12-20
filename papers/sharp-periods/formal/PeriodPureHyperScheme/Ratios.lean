module

public import PeriodPureHyperScheme.Coordinates

@[expose] public section

/-! # Dehomogenizing on the first and last polynomial coordinates -/

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Classical
namespace SharpPeriods.PureHyperScheme
open SmoothProj Koszul Schemes PureCurve PureDouble PureHyperelliptic LaurentPolynomial
variable {g : ℕ} (H : Data g)

abbrev J (g : ℕ) := PureProj.join (W g) (E g)
abbrev l (g : ℕ) : basic (W g) ≤ J g := PureProj.left ..
abbrev r (g : ℕ) : basic (E g) ≤ J g := PureProj.right ..
abbrev frac := Proj.frac ℂ (p H)
abbrev UnitFace (S : Face (Index g)) := ∀j ∈ S.val,IsUnit (q H j)

theorem mW : W g ∈ (basic (W g)).val := by simp [basic]
theorem mE : E g ∈ (basic (E g)).val := by simp [basic]
theorem wJ : W g ∈ (J g).val := l g mW
theorem eJ : E g ∈ (J g).val := r g mE

theorem units : UnitFace H (J g) := by
  intro j hj
  change j ∈ ({W g} ∪ {E g} : Finset _) at hj
  rcases Finset.mem_union.mp hj with a | b
  · rw [Finset.mem_singleton.mp a,qw];exact isUnit_one
  rw [Finset.mem_singleton.mp b,qe];exact τ_unit ..

theorem wunit : UnitFace H (basic (W g)) := fun j a => units H j (l g a)
theorem eunit : UnitFace H (basic (E g)) := fun j a => units H j (r g a)

variable {S : Face (Index g)} (h : UnitFace H S)
abbrev test := PureCone.affine (q H) S h

theorem valueW (a : W g ∈ S.val) (j : Index g) : test H h (frac H S j (W g) a) = q H j := by
  have e := PureCone.ratio (q H) S h j _ a
  rw [qw,mul_one] at e
  exact e

theorem valueE (a : E g ∈ S.val) (j : Index g) :
    test H h (frac H S j (E g) a) = τ H (-((g:ℤ)+1)) * q H j := by
  apply (h _ a).mul_right_cancel
  rw [PureCone.ratio,qe,mul_right_comm,←τ_add,neg_add_cancel,τ_zero,one_mul]

theorem getW (a : W g ∈ S.val) (n b) :
    test H h (frac H S (i g n b) (W g) a) = H.u (X H ^ n) := by
  rw [valueW,qi,map_pow,u_x,τ_pow,mul_one]

theorem getE (a : E g ∈ S.val) (n b) :
    test H h (frac H S (i g n b) (E g) a) = H.v (X H ^ (g+1-n)) := by
  rw [valueE,qi,map_pow,v_x,τ_pow,←τ_add]
  congr 1;omega

theorem branchW (a : W g ∈ S.val) : test H h (frac H S (M g) (W g) a) = H.u (Y H) := by
  rw [valueW,qm,u_y]

theorem branchE (a : E g ∈ S.val) : test H h (frac H S (M g) (E g) a) = H.v (Y H) := by
  rw [valueE,qm,v_y]

end SharpPeriods.PureHyperScheme
