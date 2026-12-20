module

public import PeriodPureDouble.Generator

@[expose] public section

/-! # Differentials across changes of quadratic coordinates -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDouble
open PureCurve

variable {R A : Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
  (f : R)

variable (B : Generator ℂ R) (d : R) (hd : d+d = B.D f)

structure Branch where
  half : R
  a : R
  b : R
  deriv : half+half = B.D f
  bezout : a*f + b*half = 1

namespace Branch

variable {f B} (F : Branch f B)

abbrev gen : Generator ℂ (Double f) :=
  generator f B F.half F.deriv F.a F.b F.bezout

theorem computes (t) : F.gen.D t = ⟨f*B.D t.im + F.half*t.im, B.D t.re⟩ := rfl
theorem times : y f • F.gen.form = dx f B := times_y _ _ _ F.deriv _ _ F.bezout

variable {g : A} {C : Generator ℂ A} (G : Branch g C)
  (p : R →ₐ[ℂ] A) (u : A) (h : u*u*g = p f) (hu : IsUnit u)
  (s : A) (hs : ∀x,C.D (p x) = s*u*p (B.D x))

include h hu hs

theorem chain : g*C.D u + G.half*u = s*p F.half := by
  have e := congrArg C.D h
  rw [hs,Derivation.leibniz,Derivation.leibniz,←G.deriv,←F.deriv,map_add,
    smul_eq_mul,smul_eq_mul,smul_eq_mul] at e
  have t : u*(g*C.D u + G.half*u) + u*(g*C.D u + G.half*u) =
      u*(s*p F.half) + u*(s*p F.half) := by linear_combination e
  rw [←two_smul ℂ,←two_smul ℂ] at t
  exact hu.mul_left_cancel (smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0) t)

theorem tangent_map (x) : G.gen.D (map f g p u h x) = c g s * map f g p u h (F.gen.D x) := by
  rw [map_eq,computes,computes,map_eq]
  apply QuadraticAlgebra.ext
  · simp only [QuadraticAlgebra.re_mul,c_re,c_im,mul_zero,zero_mul,add_zero,
      Derivation.leibniz,smul_eq_mul,hs,map_add,map_mul,←h]
    linear_combination (p x.im) * (chain F G p u h hu s hs)
  simp only [QuadraticAlgebra.im_mul,c_re,c_im,mul_zero,zero_mul,add_zero,hs,mul_assoc]

theorem transition (z) : G.gen.coeff (DeRham.pull (map f g p u h) 1 z) =
    c g s * map f g p u h (F.gen.coeff z) :=
  F.gen.transition G.gen (map f g p u h) (c g s) (tangent_map F G p u h hu s hs) z

end Branch
end SharpPeriods.PureDouble
