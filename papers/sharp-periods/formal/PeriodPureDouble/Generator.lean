module

public import PeriodPureDouble.Derivation

@[expose] public section

/-! # A nowhere vanishing Kähler differential through the branch locus -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureDouble
open PureCurve

variable {R A : Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
  (f : R)

variable (B : Generator ℂ R) (d : R) (hd : d+d = B.D f)

include hd in
theorem syzygy : y f • δ f (y f) = c f d • dx f B := by
  have e := congrArg (δ f) (square f)
  rw [Derivation.leibniz,diff f B,←hd,map_add,add_smul] at e
  rw [←two_smul ℂ,←two_smul ℂ] at e
  exact smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0) e

variable (u v : R) (h : u*f + v*d = 1)

def omega : DeRham.One ℂ (Double f) :=
  (c f u * y f) • dx f B + c f v • δ f (y f)

include hd h

theorem normal : (D f B d hd).liftKaehlerDifferential (omega f B u v) = 1 := by
  rw [omega,map_add,map_smul,map_smul,eval_dx,D_eval,D_y,smul_eq_mul,smul_eq_mul,
    mul_assoc,square,←map_mul,←map_mul,←map_add,h,map_one]

theorem times_y : y f • omega f B u v = dx f B := by
  rw [omega,smul_add,←mul_smul,mul_left_comm,square,smul_comm (y f),syzygy f B d hd,
    ←mul_smul,←add_smul,←map_mul,←map_mul,←map_add,h,map_one,one_smul]

theorem times_d : c f d • omega f B u v = δ f (y f) := by
  rw [omega,smul_add,smul_comm (c f d) (c f u * y f),←syzygy f B d hd,←mul_smul,
    mul_assoc,square,←mul_smul,mul_comm (c f d),←add_smul,←map_mul,←map_mul,←map_add,
    h,map_one,one_smul]

theorem generates (t) : δ f t = D f B d hd t • omega f B u v := by
  have e (z) : δ f (c f z) = D f B d hd (c f z) • omega f B u v := by
    rw [D_c,mul_smul,times_y f B d hd u v h,diff f B]
  have a : δ f (y f) = D f B d hd (y f) • omega f B u v := by
    rw [D_y,times_d f B d hd u v h]
  rw [expand f t,map_add,map_add,Derivation.leibniz,Derivation.leibniz,e,e,a]
  rw [add_smul,add_smul,smul_eq_mul,smul_eq_mul,mul_smul,mul_smul]

/-- Bézout's identity for the branch polynomial and half its derivative
makes the formal expression dx/y regular even at ramification points. -/
def generator : Generator ℂ (Double f) :=
  ⟨D f B d hd,omega f B u v,normal f B d hd u v h,generates f B d hd u v h⟩

end SharpPeriods.PureDouble
