module

public import PeriodFormalConnection.Lie
public import Mathlib.Algebra.TrivSqZeroExt.Basic

@[expose] public section

/-! # Lifting vector fields by keeping polynomial coordinates fixed -/

noncomputable section
set_option autoImplicit false
open MvPolynomial
open scoped Classical
namespace SharpPeriods.FormalConnection

variable {K : Type} [CommRing K] [Algebra ℂ K] (τ : Derivation ℂ K K) (A : Type)
    [CommRing A] [Algebra K A]

def jet : K →+* TrivSqZeroExt A A where
  toFun c := (algebraMap K A c,algebraMap K A (τ c))
  map_one' := TrivSqZeroExt.ext (map_one _) (by change algebraMap K A (τ 1) = 0;rw [τ.map_one_eq_zero,map_zero])
  map_zero' := TrivSqZeroExt.ext (map_zero _) (by change algebraMap K A (τ 0) = 0;rw [map_zero,map_zero])
  map_add' a b := TrivSqZeroExt.ext (map_add _ _ _) (by
    change algebraMap K A (τ (a+b)) = algebraMap K A (τ a) + algebraMap K A (τ b)
    rw [map_add,map_add])
  map_mul' a b := TrivSqZeroExt.ext (map_mul _ _ _) (by
    change algebraMap K A (τ (a*b)) = algebraMap K A a * algebraMap K A (τ b) + algebraMap K A (τ a) * algebraMap K A b
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul]
    rw [mul_comm (algebraMap K A b)])

variable (ι : Type)

def plane : MvPolynomial ι K →+* TrivSqZeroExt (MvPolynomial ι K) (MvPolynomial ι K) :=
  eval₂Hom (jet τ _) (fun i => TrivSqZeroExt.inl (X i))

theorem plane_value (x : MvPolynomial ι K) : (plane τ ι x).fst = x := by
  induction x using MvPolynomial.induction_on with
  | C a => rw [plane,eval₂Hom_C];rfl
  | add a b ha hb => rw [map_add,TrivSqZeroExt.fst_add,ha,hb]
  | mul_X x i h => rw [map_mul,TrivSqZeroExt.fst_mul,h,plane,eval₂Hom_X'];rfl

def polynomial : Lift τ (MvPolynomial ι K) where
  rate := (TrivSqZeroExt.sndHom _ _).toAddMonoidHom.comp (plane τ ι).toAddMonoidHom
  base a := by
    change (plane τ ι (C a)).snd = _
    rw [plane,eval₂Hom_C]
    rfl
  product a b := by
    change (plane τ ι (a*b)).snd = a * (plane τ ι b).snd + b * (plane τ ι a).snd
    rw [map_mul,TrivSqZeroExt.snd_mul,plane_value,plane_value,mul_comm b]
    rfl

@[simp] theorem rate_C (c : K) : (polynomial τ ι).rate (C c) = C (τ c) := (polynomial τ ι).base c

@[simp] theorem rate_X (i : ι) : (polynomial τ ι).rate (X i) = 0 := by
  change (plane τ ι (X i)).snd = _
  rw [plane,eval₂Hom_X']
  rfl

theorem rate_mul_X (x : MvPolynomial ι K) (i : ι) :
    (polynomial τ ι).rate (x*X i) = (polynomial τ ι).rate x * X i := by
  rw [Lift.product,rate_X,mul_zero,zero_add,mul_comm]

variable {ι} {κ : Type} (σ ρ : Derivation ℂ K K)

theorem rate_rename (u : ι → κ) (x : MvPolynomial ι K) :
    (polynomial τ κ).rate (rename u x) = rename u ((polynomial τ ι).rate x) := by
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | mul_X x i h => simp only [map_mul,rename_X,rate_mul_X,h]

theorem adding (x : MvPolynomial ι K) :
    (polynomial (τ+σ) ι).rate x = (polynomial τ ι).rate x + (polynomial σ ι).rate x := by
  induction x using MvPolynomial.induction_on with
  | C a => simp
  | add x y hx hy => simp only [map_add,hx,hy];abel
  | mul_X x i h => rw [rate_mul_X,rate_mul_X,rate_mul_X,h,add_mul]

theorem scaling (c : K) (x : MvPolynomial ι K) :
    (polynomial (c • τ) ι).rate x = C c * (polynomial τ ι).rate x := by
  induction x using MvPolynomial.induction_on with
  | C a => simp [smul_eq_mul]
  | add x y hx hy => simp only [map_add,hx,hy,mul_add]
  | mul_X x i h => rw [rate_mul_X,rate_mul_X,h,mul_assoc]

theorem bracket (he : ∀ a, ρ a = τ (σ a) - σ (τ a)) (x : MvPolynomial ι K) :
    (polynomial ρ ι).rate x = (polynomial τ ι).rate ((polynomial σ ι).rate x) -
      (polynomial σ ι).rate ((polynomial τ ι).rate x) := by
  induction x using MvPolynomial.induction_on with
  | C a => simp only [rate_C,he,map_sub]
  | add x y hx hy => simp only [map_add,hx,hy];abel
  | mul_X x i h => simp only [rate_mul_X,h,sub_mul]

end SharpPeriods.FormalConnection
