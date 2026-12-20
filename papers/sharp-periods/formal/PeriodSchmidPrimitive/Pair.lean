module

public import PeriodSchmidPrimitive.Exponential

@[expose] public section

/-!
# Degree orthogonality for the limiting pairing
-/

noncomputable section

namespace SharpPeriods.SchmidPrimitive

open Set Function Matrix
open Exponential (Mat)
open Hodge (Adjoint bracket Vec)
open scoped Classical ComplexOrder Matrix.Norms.Operator
set_option autoImplicit false

variable {r : ℕ}
open SchmidSplit (Grade Pieces)
open NormedSpace (exp)
open SchmidOrbit (Keeps Lowers Orbit space)
variable {n : ℕ} {P : Pieces r n} {D Q Z : Mat r}



def pair (Q : Mat r) (x y : Vec r) := star x ⬝ᵥ (Q *ᵥ y)
theorem slide {A B : Mat r} (e : Adjoint Q A B) (x y : Vec r) : pair Q (A *ᵥ x) y=pair Q x (B *ᵥ y) := by
  unfold pair
  rw [star_mulVec,← dotProduct_mulVec,mulVec_mulVec,e,mulVec_mulVec]

theorem scale_left (c : ℂ) (x y : Vec r) : pair Q (c • x) y=star c*pair Q x y := by
  simp [pair,star_smul,smul_dotProduct]
theorem scale_right (c : ℂ) (x y : Vec r) : pair Q x (c • y)=c*pair Q x y := by
  simp [pair,mulVec_smul,dotProduct_smul]

theorem annihilate {a b : ℤ} {x y : Vec r} {A B : Mat r} (t : Adjoint Q A B)
    (v : A *ᵥ x=(a:ℂ) • x) (u : B *ᵥ y=(b:ℂ) • y) (h : a≠b) : pair Q x y=0 := by
  have z := slide t x y
  rw [v,u,scale_left,scale_right,star_intCast] at z
  by_contra e
  exact h (Int.cast_injective (mul_right_cancel₀ e z))

theorem orthogonal (t : Adjoint Q D (-D)) {a b : ℤ} {x y : Vec r}
    (hx : x∈space D a) (hy : y∈space D b) (h : a+b≠0) : pair Q x y=0 := by
  refine annihilate (b:=-b) t ((SchmidOrbit.mem_space _ _).mp hx) ?_ (by omega)
  rw [neg_mulVec,(SchmidOrbit.mem_space _ _).mp hy,Int.cast_neg,neg_smul]

theorem power (t : Lowers D Z) (j : ℕ) {a : ℤ} {x : Vec r} (hx : x∈space D a) :
    Z^j *ᵥ x∈space D (a-2*j) := by
  rw [SchmidOrbit.mem_space] at hx ⊢
  have e : D*Z^j= -(j:ℚ) • (Z^j+Z^j)+Z^j*D := sub_eq_iff_eq_add.mp (t.power j)
  rw [mulVec_mulVec,e,add_mulVec,smul_mulVec,add_mulVec,← mulVec_mulVec,hx,mulVec_smul]
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Rat.smul_def]
  push_cast
  ring

theorem exponential (h : IsNilpotent Z) (t : Adjoint Q Z Z) : Adjoint Q (exp Z) (exp Z) := by
  obtain ⟨n,e⟩ := h
  rw [BoundaryDisc.finite_exp _ e,IsNilpotent.exp_eq_sum e]
  have u (j : ℕ) : (Z^j)ᴴ*Q=Q*Z^j := by
    rw [conjTranspose_pow]
    exact ((show SemiconjBy Q Z Zᴴ from t.symm).pow_right j).eq.symm
  unfold Adjoint
  simp only [conjTranspose_sum,conjTranspose_smul,star_trivial,Finset.sum_mul,Finset.mul_sum,
    smul_mul_assoc,mul_smul_comm,u]


end SharpPeriods.SchmidPrimitive
