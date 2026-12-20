module

public import PeriodPureDouble.Algebra

@[expose] public section

/-! # A derivation on the quadratic extension -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDouble
open PureCurve

variable {R A : Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
  (f : R)

variable (B : Generator ℂ R) (d : R) (hd : d+d = B.D f)

def tangent : Double f →ₗ[ℂ] Double f where
  toFun t := ⟨f * B.D t.im + d * t.im, B.D t.re⟩
  map_add' x y := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,map_add];ring
    simp only [QuadraticAlgebra.im_add,QuadraticAlgebra.re_add,map_add]
  map_smul' u x := by
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_smul,QuadraticAlgebra.im_smul,Derivation.map_smul,
        RingHom.id_apply,smul_add,mul_smul_comm]
    simp only [QuadraticAlgebra.im_smul,QuadraticAlgebra.re_smul,Derivation.map_smul,RingHom.id_apply]

theorem tan_eq (x) : tangent f B d x = ⟨f*B.D x.im+d*x.im,B.D x.re⟩ := rfl

def D : Derivation ℂ (Double f) (Double f) :=
  Derivation.mk' (tangent f B d) (by
    intro t v
    simp only [tan_eq,smul_eq_mul]
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul,zero_mul,add_zero,map_add,Derivation.leibniz,
        smul_eq_mul,←hd] <;> ring)

theorem D_eq (x) : D f B d hd x = ⟨f*B.D x.im+d*x.im,B.D x.re⟩ := rfl

theorem D_c (z) : D f B d hd (c f z) = c f (B.D z) * y f := by
  rw [D_eq]
  ext <;> simp

theorem D_y : D f B d hd (y f) = c f d := by
  rw [D_eq]
  ext <;> simp

abbrev δ := KaehlerDifferential.D ℂ (Double f)
def dx := KaehlerDifferential.map ℂ ℂ R (Double f) B.form

theorem diff (z) : δ f (c f z) = c f (B.D z) • dx f B := by
  change KaehlerDifferential.D _ _ (algebraMap R (Double f) z) = _
  rw [←KaehlerDifferential.map_D ℂ ℂ,B.expands,map_smul]
  exact (IsScalarTower.algebraMap_smul (Double f) (B.D z) _).symm

theorem D_eval (z) : (D f B d hd).liftKaehlerDifferential (δ f z) = D f B d hd z :=
  DFunLike.congr_fun (D f B d hd).liftKaehlerDifferential_comp z

theorem eval_dx : (D f B d hd).liftKaehlerDifferential (dx f B) = y f := by
  have eq (w : DeRham.One ℂ R) : (D f B d hd).liftKaehlerDifferential
      (KaehlerDifferential.map ℂ ℂ R (Double f) w) = c f (B.D.liftKaehlerDifferential w) * y f := by
    induction w using DeRham.one_induction
    · rename_i z
      rw [KaehlerDifferential.map_D,B.evaluation]
      exact (D_eval f B d hd (c f z)).trans (D_c f B d hd z)
    · simp
    · rename_i v w a b
      simp only [map_add,a,b,add_mul]
    rename_i r v h
    rw [map_smul,←IsScalarTower.algebraMap_smul (Double f) r,map_smul,h,map_smul,smul_eq_mul,
      smul_eq_mul,map_mul,mul_assoc];rfl
  rw [dx,eq,B.evaluates,map_one,one_mul]

end SharpPeriods.PureDouble
