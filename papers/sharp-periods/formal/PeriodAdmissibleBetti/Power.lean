module

public import PeriodAdmissibleBetti.Pullback

@[expose] public section

/-!
# Invariance under ramification of a punctured disc
-/

noncomputable section

namespace SharpPeriods.AdmissibleBetti

open Set Function AlgebraicGeometry GeometricPeriods RelativeBetti
open RelativeBetti.Monodromy (forms moveQ scalar rank exponent)
open MixedComparison (V)
open scoped Schemes
set_option autoImplicit false

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S) (s : Schemes.Point S)

variable {P s} {l : ℕ} {W : Filtration P l} {c : Fin l → ℤ}
open AdmissibleOperator (monodromy)
open AdmissibleWeights (Chain Passes candidate)
open RelativeMonodromy (Relative)
variable {γ : Path s s}
open Monodromy (punctured parameter translate left periodic Lifted)
variable {r q : ℝ} (f : C(punctured r,Schemes.Point S)) (g : C(punctured q,Schemes.Point S))
variable {m : ℕ}

theorem twisted (w : Weights W c) (h : DiscMonodromy.Meromorphic f)
    (b : C(punctured q,punctured r)) (v : C(punctured q,ℂ))
    (hm : m≠0) (hv : ∀ z,(b z).val = z.val^m * Complex.exp (v z)) :
    All (f.comp b) W c ↔ All f W c := by
  let y : C(left q,ℂ) :=
    ⟨fun x => (m:ℂ)*x.val+v (parameter q x),
      (continuous_const.mul continuous_subtype_val).add (v.continuous.comp (parameter q).continuous)⟩
  have e (x : left q) : Complex.exp (y x)=(b (parameter q x)).val := by
    change Complex.exp ((m:ℂ)*x.val+_) = _
    rw [Complex.exp_add,Complex.exp_nat_mul,hv]
    rfl
  have u (x : left q) : y x ∈ left r := by
    apply Real.exp_lt_exp.mp
    rw [← Complex.norm_exp,e]
    exact (b (parameter q x)).property.2
  let a : C(left q,left r) := ⟨fun x => ⟨y x,u x⟩,y.continuous.subtype_mk _⟩
  let z : left q := ⟨↑(q-1),show q-1<q by linarith⟩
  apply pullback f _ w h a (fun x => congrArg f (Subtype.ext (e x).symm)) z hm
  left
  apply Subtype.ext
  rw [Monodromy.step]
  change (m:ℂ)*(z.val+Exponential.turn)+v (parameter q (translate q z)) =
    ((m:ℂ)*z.val+v (parameter q z))+(m:ℂ)*Exponential.turn
  rw [periodic,mul_add,add_right_comm]

def power (r : ℝ) (hm : 0<m) : C(punctured (r/m),punctured r) where
  toFun z := ⟨z.val^m,pow_ne_zero _ z.property.1,by
    rw [norm_pow]
    calc
      _ < (Real.exp (r/m))^m := pow_lt_pow_left₀ z.property.2 (norm_nonneg _) hm.ne'
      _ = Real.exp r := by rw [← Real.exp_nat_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]⟩
  continuous_toFun := (continuous_subtype_val.pow m).subtype_mk _

theorem ramify (w : Weights W c) (h : DiscMonodromy.Meromorphic f) (hm : 0<m) :
    All (f.comp (power r hm)) W c ↔ All f W c :=
  twisted f w h (power r hm) 0 hm.ne' (fun _ => (by simp [power]))


end SharpPeriods.AdmissibleBetti
