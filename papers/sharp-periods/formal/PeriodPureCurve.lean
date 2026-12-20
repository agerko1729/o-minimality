module

public import PeriodPureCurve.Line

@[expose] public section

/-! # Kähler coefficients and explicit Čech cohomology of Laurent twists -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCurve
open DeRham

open Polynomial LaurentPolynomial

structure Claims : Prop where
  transitions : ∀{K R A : Type} [CommRing K] [CommRing R] [CommRing A] [Algebra K R] [Algebra K A]
    (B : Generator K R) (C : Generator K A) (f : R →ₐ[K] A) (a : A),
    (∀ x,C.D (f x) = a * f (B.D x)) →
      (∀ z,B.coeff (d K R 0 z) = B.D (functions K R z)) ∧
        (∀ z,C.coeff (pull f 1 z) = a * f (B.coeff z)) ∧ ∀ n,1<n → Subsingleton (Omega K R n)
  twist : ∀ s : ℤ, Nonempty (Sections s ≃ₗ[ℂ] (delta s).ker) ∧
    Nonempty ((L ⧸ (delta s).range) ≃ₗ[ℂ] Gap s) ∧
    Module.finrank ℂ (delta s).ker = (s+1).toNat ∧ Module.finrank ℂ (L ⧸ (delta s).range) = (-1-s).toNat
  line : (∀ w : Omega ℂ L 0,∃ x y,pull reverse 0 y - pull incl 0 x = w) ∧
    (∀ x y : Omega ℂ P 1,pull incl 1 x = pull reverse 1 y → x=0 ∧ y=0) ∧
      ∀ n,1<n → Subsingleton (Omega ℂ P n) ∧ Subsingleton (Omega ℂ L n)

theorem verified : Claims where
  transitions B C f a h := ⟨B.deriv,B.transition C f a h,fun _ h => B.vanishes h⟩
  twist s := ⟨⟨kernel s⟩,⟨cokernel s⟩,dimensions s⟩
  line := ⟨line_zero,line_one,fun _ h => ⟨affine.vanishes h,torus.vanishes h⟩⟩

end SharpPeriods.PureCurve
