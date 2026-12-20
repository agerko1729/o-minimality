module

public import PeriodRelativeBettiScalar.Chains
public import PeriodRelativeBetti.Universal

@[expose] public section

/-!
# The natural universal property of the integral classes in characteristic zero
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Scalar

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits Cycles.Transport

variable (K : Type) [Field K] [CharZero K]

abbrev singular (n : ℕ) := singularPairs ⋙ SSetPair.homologyFunctor (unit K) n

def change (n : ℕ) : integral n ⋙ extend K ≅ singular K n :=
  Functor.isoWhiskerLeft singularPairs
    (Functor.isoWhiskerLeft ((SSetPair.chainComplexFunctor _).obj Z) (commutes K n).symm ≪≫
      Functor.isoWhiskerRight (relativeIso K) (HomologicalComplex.homologyFunctor _ _ n))

def coefficient (n : ℕ) : integral n ⟶ singular K n ⋙ restrict K :=
  Functor.whiskerLeft (integral n) (adj K).unit ≫ Functor.whiskerRight (change K n).hom (restrict K)

abbrev H (P : TopPair.{0}) (n : ℕ) := (singular K n).obj P

def inc (P : TopPair.{0}) (n : ℕ) : HZ P n →+ H K P n := ((coefficient K n).app P).hom.toAddMonoidHom

theorem inc_natural {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ) (x : HZ P n) :
    inc K Q n ((integral n).map f x) = (singular K n).map f (inc K P n x) :=
  ConcreteCategory.congr_hom ((coefficient K n).naturality f) x

section Universal

variable (P : TopPair.{0}) (n : ℕ) (Y : ModuleCat.{0} K)

def correspond : (H K P n ⟶ Y) ≃ (HZ P n ⟶ (restrict K).obj Y) :=
  ((change K n).app P).homCongr (Iso.refl Y) |>.symm.trans ((adj K).homEquiv _ _)

theorem correspond_apply (u : H K P n ⟶ Y) (x : HZ P n) : correspond K P n Y u x = u (inc K P n x) := by
  change (adj K).homEquiv _ _ (((change K n).app P).hom ≫ u ≫ 𝟙 Y) x = _
  rw [Category.comp_id,(adj K).homEquiv_unit,Functor.map_comp]
  rfl

theorem ext {u v : H K P n →ₗ[K] Y} (h : ∀ x, u (inc K P n x) = v (inc K P n x)) : u = v := by
  have he : ModuleCat.ofHom u = ModuleCat.ofHom v := by
    apply (correspond K P n Y).injective
    ext x
    rw [correspond_apply,correspond_apply]
    exact h x
  exact congrArg ModuleCat.Hom.hom he

theorem exists_lift (v : HZ P n →+ Y) : ∃ u : H K P n →ₗ[K] Y, ∀ x, u (inc K P n x) = v x := by
  let f : HZ P n →+ (restrict K).obj Y := v
  let g : HZ P n ⟶ (restrict K).obj Y := linearize f
  let u := (correspond K P n Y).symm g
  refine ⟨u.hom,fun x => ?_⟩
  change u (inc K P n x) = g x
  rw [← correspond_apply,show correspond K P n Y u = g from Equiv.apply_symm_apply _ _]

end Universal


theorem complex_inc (P : TopPair.{0}) (n : ℕ) : inc ℂ P n = RelativeBetti.inc P n := rfl

theorem vanishes (P : TopPair.{0}) (n : ℕ) (h : Subsingleton (HZ P n)) : Subsingleton (H K P n) := by
  let _ := h
  have he : (LinearMap.id : H K P n →ₗ[K] H K P n) = 0 := ext K P n _ fun x => by
    rw [Subsingleton.elim x 0,map_zero,map_zero,map_zero]
  exact ⟨fun x y => (LinearMap.congr_fun he x).trans (LinearMap.congr_fun he y).symm⟩

end SharpPeriods.RelativeBetti.Scalar
