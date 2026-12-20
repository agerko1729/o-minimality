module

public import PeriodRelativeBetti.Cokernel

@[expose] public section

/-!
# Natural complexification of relative Betti homology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators


open CategoryTheory Cycles.Transport

abbrev restrict := ModuleCat.restrictScalars.{0} (algebraMap ℤ ℂ)
abbrev adj : extend ⊣ restrict := ModuleCat.extendRestrictScalarsAdj _

/-- The canonical coefficient change on Mathlib's relative singular
homology functors. No finiteness hypothesis is needed. -/
def change (n : ℕ) : integral n ⋙ extend ≅ singular n :=
  Functor.isoWhiskerLeft singularPairs
    (Functor.isoWhiskerLeft ((SSetPair.chainComplexFunctor _).obj Z) (commutes n).symm ≪≫
      Functor.isoWhiskerRight relativeIso (HomologicalComplex.homologyFunctor _ _ n))

def coefficient (n : ℕ) : integral n ⟶ singular n ⋙ restrict :=
  Functor.whiskerLeft (integral n) adj.unit ≫ Functor.whiskerRight (change n).hom restrict

abbrev H (P : TopPair.{0}) (n : ℕ) := (singular n).obj P
abbrev HZ (P : TopPair.{0}) (n : ℕ) := (integral n).obj P

def inc (P : TopPair.{0}) (n : ℕ) : HZ P n →+ H P n := ((coefficient n).app P).hom.toAddMonoidHom

theorem inc_natural {P Q : TopPair.{0}} (f : P ⟶ Q) (n : ℕ) (x : HZ P n) :
    inc Q n ((integral n).map f x) = (singular n).map f (inc P n x) :=
  ConcreteCategory.congr_hom ((coefficient n).naturality f) x

def asLinear {U W : Type} [AddCommGroup U] [AddCommGroup W] [Module ℤ U] [Module ℤ W]
    (f : U →+ W) : U →ₗ[ℤ] W where
  toFun := f
  map_add' := f.map_add
  map_smul' a x := by
    simpa only [Int.cast_id,RingHom.id_apply] using ((congrArg f (Int.cast_smul_eq_zsmul ℤ a x)).trans
      ((map_zsmul f a x).trans (Int.cast_smul_eq_zsmul ℤ a (f x)).symm))

def linearize {U W : ModuleCat.{0} ℤ} (f : U →+ W) : U ⟶ W :=
  ModuleCat.ofHom (@asLinear U W _ _ U.isModule W.isModule f)

section Universal

variable (P : TopPair.{0}) (n : ℕ) (Y : ModuleCat.{0} ℂ)

def correspond : (H P n ⟶ Y) ≃ (HZ P n ⟶ restrict.obj Y) :=
  ((change n).app P).homCongr (Iso.refl Y) |>.symm.trans (adj.homEquiv _ _)

theorem correspond_apply (u : H P n ⟶ Y) (x : HZ P n) : correspond P n Y u x = u (inc P n x) := by
  change adj.homEquiv _ _ (((change n).app P).hom ≫ u ≫ 𝟙 Y) x = _
  rw [Category.comp_id,adj.homEquiv_unit,Functor.map_comp]
  rfl

theorem ext {u v : H P n →ₗ[ℂ] Y} (h : ∀ x, u (inc P n x) = v (inc P n x)) : u = v := by
  have he : ModuleCat.ofHom u = ModuleCat.ofHom v := by
    apply (correspond P n Y).injective
    ext x
    rw [correspond_apply,correspond_apply]
    exact h x
  exact congrArg ModuleCat.Hom.hom he

theorem exists_lift (v : HZ P n →+ Y) : ∃ u : H P n →ₗ[ℂ] Y, ∀ x, u (inc P n x) = v x := by
  let f : HZ P n →+ restrict.obj Y := v
  let g : HZ P n ⟶ restrict.obj Y := linearize f
  let u := (correspond P n Y).symm g
  refine ⟨u.hom,fun x => ?_⟩
  change u (inc P n x) = g x
  rw [← correspond_apply,show correspond P n Y u = g from Equiv.apply_symm_apply _ _]

end Universal

end SharpPeriods.RelativeBetti
