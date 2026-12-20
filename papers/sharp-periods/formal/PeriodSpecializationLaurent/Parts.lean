module

public import PeriodSpecializationLaurent.Frame

@[expose] public section

/-!
# Differentiating coefficients of the graph
-/

namespace SharpPeriods.SpecializationLaurent

open Set Function AlgebraicBundleGrowth AlgebraicBundleNode AlgebraicBundleForms AlgebraicBundleRelative

set_option autoImplicit false

noncomputable section

/-!
## Principal parts with distributional normalization
-/

section lParts

open AddMonoidAlgebra LaurentPolynomial WeylExtension
variable {R : Type} [CommRing R] [Algebra ℂ R]

def weight : ℕ → ℂ
  | 0 => 1
  | k+1 => -weight k / (k+1)

theorem weight_ne (k : ℕ) : weight k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih => exact div_ne_zero (neg_ne_zero.mpr ih) (by exact_mod_cast Nat.succ_ne_zero k)

theorem weight_rec (k : ℕ) : weight (k+1) * (k+1) = -weight k :=
  div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero k)

def value : ℤ → R →ₗ[ℂ] Coeff R
  | .ofNat _ => 0
  | .negSucc k => weight k • Finsupp.lsingle k

def parts : L R →ₗ[ℂ] Coeff R := expand value

theorem pos (k : ℕ) (v : R) : parts (single (.ofNat k) v) = 0 := expands _ _ _
theorem neg (k : ℕ) (v : R) : parts (single (.negSucc k) v) = weight k • Finsupp.single k v := expands _ _ _

theorem surjective : Surjective (parts (R := R)) := by
  intro v
  change v ∈ (parts (R := R)).range
  induction v using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add _ _ h g => exact Submodule.add_mem _ h g
  | single i a =>
    refine ⟨(weight i)⁻¹ • single (.negSucc i) a,?_⟩
    rw [map_smul,neg,inv_smul_smul₀ (weight_ne i)]

def scalar (r : R) := lift (Polynomials.mult ℂ r : Module.End ℂ R)

theorem mult (r : R) (u : L R) : parts (C r * u) = scalar r (parts u) := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h g => rw [mul_add,map_add,h,g,map_add,map_add]
  | single k a =>
    change parts (single 0 r * single k a) = _
    rw [single_mul_single,zero_add]
    cases k with
    | ofNat i => rw [pos,pos,map_zero]
    | negSucc i => rw [neg,neg,map_smul,scalar,WeylExtension.lift_single]; rfl

end lParts

/-!
## Normal multiplication and differentiation of principal parts
-/

section lVariable

open AddMonoidAlgebra LaurentPolynomial WeylExtension
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem lower (u : L R) : parts (T 1 * u) = -down ℂ R (parts u) := by
  induction u using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h g => rw [mul_add,map_add,h,g,map_add,map_add,neg_add]
  | single k a =>
    change parts (single 1 1 * single k a) = _
    rw [single_mul_single,one_mul]
    cases k with
    | ofNat i => rw [show 1 + Int.ofNat i = .ofNat (i+1) by change 1+(i:ℤ)=↑(i+1); omega,pos,pos,map_zero,neg_zero]
    | negSucc i =>
      rw [neg,map_smul,down_single]
      cases i with
      | zero => rw [show 1 + Int.negSucc 0 = .ofNat 0 from rfl,pos]; simp
      | succ i =>
        rw [show 1 + Int.negSucc (i+1) = .negSucc i by omega,neg,Nat.succ_sub_one,smul_smul,Nat.cast_succ,
          weight_rec,neg_smul,neg_neg]

theorem raise (k : ℤ) (a : R) :
    parts (single (k-1) ((k:R)*a)) = up ℂ R (parts (single k a)) := by
  cases k with
  | ofNat i =>
    rw [pos,map_zero]
    cases i with
    | zero => simp
    | succ i => rw [show Int.ofNat (i+1) - 1 = .ofNat i by change ((i+1:ℕ):ℤ)-1=↑i; omega,pos]
  | negSucc i =>
    have he : (Int.negSucc i : R)*a = (-(i+1:ℂ)) • a := by
      rw [Algebra.smul_def,map_neg,map_add,map_natCast,map_one]
      push_cast
      rfl
    rw [he,show Int.negSucc i - 1 = .negSucc (i+1) by omega,neg,neg,map_smul,up_single,
      ← Finsupp.smul_single,smul_smul,mul_neg,weight_rec,neg_neg]

end lVariable

/-!
## Differentiating coefficients of the graph
-/

section lOp

open AddMonoidAlgebra LaurentPolynomial WeylExtension
variable {R : Type} [CommRing R] [Algebra ℂ R]

theorem lift_at (f : Module.End ℂ R) (k : ℤ) (r : R) :
    parts (single k (f r)) = WeylExtension.lift f (parts (single k r)) := by
  cases k with
  | ofNat i => rw [pos,pos,map_zero]
  | negSucc i => rw [neg,neg,map_smul,WeylExtension.lift_single]

theorem derive (d : Derivation ℂ R R) (y : R) (v : L R) :
    parts (operator d y v) = WeylExtension.lift d.toLinearMap (parts v) + up ℂ R (scalar y (parts v)) := by
  induction v using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h g => rw [map_add,map_add,h,g,map_add,map_add,map_add,map_add]; abel
  | single k a =>
    rw [monomial,map_add,mul_assoc,raise]
    change parts (single k (d.toLinearMap a)) + up ℂ R (parts (single k (Polynomials.mult ℂ y a))) = _
    rw [lift_at,lift_at]; rfl

end lOp

end
end SharpPeriods.SpecializationLaurent
