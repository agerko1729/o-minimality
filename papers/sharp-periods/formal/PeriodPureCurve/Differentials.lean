module

public import PeriodDeRham.Exterior
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

@[expose] public section

/-! # A free Kähler generator and the corresponding differential in degrees zero and one -/

noncomputable section

open Set Function
open scoped Classical
namespace SharpPeriods.PureCurve
open DeRham
variable {K R A : Type} [CommRing K] [CommRing R] [CommRing A] [Algebra K R] [Algebra K A]

variable (K R)

def functions : Omega K R 0 ≃ₗ[R] R :=
  (exterior K R 0).trans (exteriorPower.zeroEquiv R (One K R))

def differentials : Omega K R 1 ≃ₗ[R] One K R :=
  (exterior K R 1).trans (exteriorPower.oneEquiv R (One K R))

theorem constant (w : Word R 0) : functions K R (symbol K w) = 1 := by
  rw [functions,LinearEquiv.trans_apply,exterior_symbol,onWords,exteriorPower.zeroEquiv_ιMulti]

theorem linear (w : Word R 1) : differentials K R (symbol K w) = KaehlerDifferential.D K R (w 0) := by
  rw [differentials,LinearEquiv.trans_apply,exterior_symbol,onWords,exteriorPower.oneEquiv_ιMulti]
  rfl

theorem represent (z : Omega K R 0) : z = functions K R z • symbol K (Fin.elim0 : Word R 0) := by
  apply (functions K R).injective
  rw [map_smul,constant,smul_eq_mul,mul_one]

theorem read (z : Omega K R 0) :
    differentials K R (d K R 0 z) = KaehlerDifferential.D K R (functions K R z) := by
  nth_rw 1 [represent K R z]
  rw [d_term,linear,Fin.cons_zero]

/-- A global generator of the Kähler module and its dual derivation. -/
structure Generator where
  D : Derivation K R R
  form : One K R
  evaluates : D.liftKaehlerDifferential form = 1
  expands : ∀ x,KaehlerDifferential.D K R x = D x • form

variable {K R}
theorem functor (f : R →ₐ[K] A) (z : Omega K R 0) :
    functions K A (pull f 0 z) = f (functions K R z) := by
  nth_rw 1 [represent K R z]
  rw [pull_smul,pull_symbol,map_smul,constant,smul_eq_mul,mul_one]

namespace Generator
variable (B : Generator K R)

theorem evaluation (x : R) : B.D.liftKaehlerDifferential (KaehlerDifferential.D K R x) = B.D x :=
  DFunLike.congr_fun B.D.liftKaehlerDifferential_comp x

theorem expansion (z : One K R) : B.D.liftKaehlerDifferential z • B.form = z := by
  refine one_induction (P:=fun w => B.D.liftKaehlerDifferential w • B.form = w)
    (fun x => ?_) (by rw [map_zero,zero_smul]) (fun x y hx hy => ?_) (fun c x hx => ?_) z
  · rw [B.evaluation,B.expands]
  · rw [map_add,add_smul,hx,hy]
  rw [map_smul,smul_eq_mul,mul_smul,hx]

def coeff : Omega K R 1 ≃ₗ[R] R := (differentials K R).trans
  { B.D.liftKaehlerDifferential with
    invFun := fun x => x • B.form
    left_inv := B.expansion
    right_inv x := by
      change B.D.liftKaehlerDifferential (x • B.form) = x
      rw [map_smul,B.evaluates,smul_eq_mul,mul_one] }

theorem deriv (z : Omega K R 0) : B.coeff (d K R 0 z) = B.D (functions K R z) := by
  change B.D.liftKaehlerDifferential (differentials K R _) = _
  rw [read,B.evaluation]

theorem coeff_symbol (w : Word R 1) : B.coeff (symbol K w) = B.D (w 0) := by
  change B.D.liftKaehlerDifferential (differentials K R _) = _
  rw [linear,B.evaluation]

theorem transition (B' : Generator K A) (f : R →ₐ[K] A) (a : A)
    (h : ∀ x,B'.D (f x) = a * f (B.D x)) (z : Omega K R 1) :
    B'.coeff (pull f 1 z) = a * f (B.coeff z) := by
  obtain ⟨w,rfl⟩ := symbol_surj K z
  rw [project_sum,map_sum,map_sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pull_smul,pull_symbol,map_smul,map_smul,coeff_symbol,coeff_symbol,Function.comp_apply,h,
      smul_eq_mul,smul_eq_mul,map_mul]
  ring

include B in
theorem vanishes {n : ℕ} (h : 1 < n) : Subsingleton (Omega K R n) := by
  let g : Unit → One K R := fun _ => B.form
  have e : Submodule.span R (range g) = ⊤ := by
    refine top_unique fun x _ => ?_
    rw [← B.expansion x]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(),rfl⟩)
  have t := exteriorPower.subsingleton_of_span_eq_top_of_card_lt g e n (by simpa using h)
  exact ⟨fun _ _ => (exterior K R n).injective (t.elim _ _)⟩

end Generator
end SharpPeriods.PureCurve
