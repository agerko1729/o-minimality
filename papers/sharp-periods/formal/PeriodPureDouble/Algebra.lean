module

public import PeriodPureCurve
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section

/-! # Quadratic coordinate rings and their maps -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDouble
open PureCurve

variable {R A : Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
  (f : R)

abbrev Double := QuadraticAlgebra R f 0
abbrev c : R →ₐ[ℂ] Double f := IsScalarTower.toAlgHom ℂ R _
abbrev y : Double f := QuadraticAlgebra.omega

@[simp] theorem c_re (z : R) : (c f z).re = z := rfl
@[simp] theorem c_im (z : R) : (c f z).im = 0 := rfl
theorem square : y f * y f = c f f := by
  rw [QuadraticAlgebra.omega_mul_omega_eq_algebraMap,map_zero,zero_mul,add_zero];rfl

theorem expand (v : Double f) : v = c f v.re + c f v.im * y f := by
  ext <;> simp

def split : Double f ≃ₗ[ℂ] (R × R) where
  toFun v := (v.re,v.im)
  invFun t := ⟨t.1,t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluating the coordinates requires exactly the quadratic relation. -/
def evaluate (p : R →ₐ[ℂ] A) (u : A) (hu : u*u = p f) : Double f →ₐ[ℂ] A where
  toFun v := p v.re + p v.im * u
  map_zero' := by simp
  map_add' t v := by simp;ring
  map_one' := by change p 1 + p 0*u = 1;simp
  map_mul' t v := by simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    map_add,map_mul,map_zero,←hu];ring
  commutes' z := by
    rw [IsScalarTower.algebraMap_apply ℂ R (Double f),QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im,p.commutes,map_zero,zero_mul,add_zero]

@[simp] theorem evaluate_c (p : R →ₐ[ℂ] A) (u hu z) : evaluate f p u hu (c f z) = p z := by
  change p z + p 0 * u = _;rw [map_zero,zero_mul,add_zero]

@[simp] theorem evaluate_y (p : R →ₐ[ℂ] A) (u hu) : evaluate f p u hu (y f) = u := by
  change p 0 + p 1 * u = _;rw [map_zero,map_one,one_mul,zero_add]

theorem hom_ext {p q : Double f →ₐ[ℂ] A}
    (a : ∀z,p (c f z) = q (c f z)) (b : p (y f) = q (y f)) : p=q := by
  apply AlgHom.ext
  intro t
  rw [expand f t,map_add,map_add,map_mul,map_mul,a,a,b]

variable (g : A) (p : R →ₐ[ℂ] A) (u : A) (h : u*u*g = p f)

def map : Double f →ₐ[ℂ] Double g :=
  evaluate f ((c g).comp p) (c g u * y g) (by
    rw [mul_mul_mul_comm,square,←map_mul,←map_mul,h];rfl)

@[simp] theorem map_c (z) : map f g p u h (c f z) = c g (p z) := evaluate_c ..
@[simp] theorem map_y : map f g p u h (y f) = c g u * y g := evaluate_y ..

theorem map_eq (t) : map f g p u h t = ⟨p t.re,u*p t.im⟩ := by
  nth_rw 1 [expand f t]
  rw [map_add,map_mul,map_c,map_c,map_y]
  ext <;> simp [mul_comm]

end SharpPeriods.PureDouble
