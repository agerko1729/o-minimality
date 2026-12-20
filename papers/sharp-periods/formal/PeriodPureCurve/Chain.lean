module

public import PeriodPureCurve.Differentials
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

/-! # Testing the Kähler chain rule on affine and invertible coordinates -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCurve
open DeRham
variable {K R A : Type} [CommRing K] [CommRing R] [CommRing A] [Algebra K R] [Algebra K A]

variable {M : Type} [AddCommGroup M] [Module K M] [Module A M]
  (d : Derivation K R R) (δ : Derivation K A M) (f : R →ₐ[K] A) (w : M)

/-- The chain rule can be checked on algebra generators. -/
def agree : Subalgebra K R where
  carrier := {x | δ (f x) = f (d x) • w}
  algebraMap_mem' x := by
    change δ (f _) = _
    rw [f.commutes,δ.map_algebraMap,d.map_algebraMap,map_zero,zero_smul]
  add_mem' {x y} hx hy := by
    change δ (f (x+y)) = f (d (x+y)) • w
    rw [map_add,map_add,hx,hy,map_add,map_add,add_smul]
  mul_mem' {x y} hx hy := by
    change δ (f (x*y)) = f (d (x*y)) • w
    rw [map_mul,δ.leibniz,hx,hy,d.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
      add_smul,mul_smul,mul_smul]

theorem inverse {x y : R} (h : x*y=1) (e : x ∈ agree d δ f w) : y ∈ agree d δ f w := by
  change δ (f x) = f (d x) • w at e
  have hy : f x • δ (f y) + f y • δ (f x) = 0 := by
    rw [←δ.leibniz,←map_mul,h,map_one,δ.map_one_eq_zero]
  have hx : f x • (f (d y) • w) + f y • (f (d x) • w) = 0 := by
    rw [←mul_smul,←mul_smul,←add_smul,←map_mul,←map_mul,←map_add,←smul_eq_mul,←smul_eq_mul,
      ←d.leibniz,h,d.map_one_eq_zero,map_zero,zero_smul]
  rw [e] at hy
  have he := congrArg (fun t => f y • t) (add_right_cancel (hy.trans hx.symm))
  rw [←mul_smul,←mul_smul,←map_mul,mul_comm y x,h,map_one,one_smul,one_smul] at he
  exact he

theorem chain_polynomial (d : Derivation K (Polynomial K) (Polynomial K))
    (f : Polynomial K →ₐ[K] A) (h : δ (f Polynomial.X) = f (d Polynomial.X) • w) :
    ∀ t, δ (f t) = f (d t) • w := by
  have e : Algebra.adjoin K ({Polynomial.X} : Set (Polynomial K)) ≤ agree d δ f w :=
    Algebra.adjoin_le (singleton_subset_iff.mpr h)
  rw [Polynomial.adjoin_X] at e
  exact fun t => e (show t ∈ ⊤ from trivial)

theorem chain_laurent (d : Derivation K (LaurentPolynomial K) (LaurentPolynomial K))
    (f : LaurentPolynomial K →ₐ[K] A)
    (h : δ (f (LaurentPolynomial.T 1)) = f (d (LaurentPolynomial.T 1)) • w) :
    ∀ t, δ (f t) = f (d t) • w := by
  open LaurentPolynomial in
  let B := agree d δ f w
  have u : T 1 ∈ B := h
  have v : T (-1) ∈ B := inverse d δ f w (by rw [←T_add,add_neg_cancel,T_zero]) u
  intro t
  change t ∈ B
  refine LaurentPolynomial.induction_on t (fun x => ?_) (fun h g => B.add_mem h g)
    (fun n a e => ?_) (fun n a e => ?_)
  · rw [C_eq_algebraMap]; exact B.algebraMap_mem _
  · rw [T_add,←mul_assoc]; exact B.mul_mem e u
  rw [sub_eq_add_neg,T_add,←mul_assoc]; exact B.mul_mem e v

end SharpPeriods.PureCurve
