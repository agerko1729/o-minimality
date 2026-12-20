module

public import PeriodRelativeBettiCoefficients.Natural

@[expose] public section

/-!
# Commutation of cohomology and scalar extension on nonnegative representatives
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open Rational (sh scalarExtension scalarExtensionIso complexify)
attribute [local instance] HasDerivedCategory.standard

section
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  (H : B ⥤ C) (E : A ⥤ C) {X Y Z : B} {J K L : A} {P R U : C}

theorem route (f : X ⟶ Y) (g : Y ⟶ Z)
    (u : H.obj Y ⟶ P) (v : H.obj Z ⟶ R)
    (z : P ⟶ R) (r : R ⟶ U) (s : U ⟶ E.obj L) (a : P ⟶ E.obj K)
    (i : J ≅ K) (y : K ⟶ L)
    (h : H.map g ≫ v = u ≫ z) (he : z ≫ r ≫ s = a ≫ E.map y) :
    (H.map f ≫ u ≫ a ≫ E.map i.inv) ≫ E.map (i.hom ≫ y) =
      H.map (f ≫ g) ≫ (v ≫ r) ≫ s := by
  simp only [Category.assoc,Functor.map_comp]
  rw [reassoc_of% h,he,← E.map_comp_assoc i.inv i.hom,Iso.inv_hom_id,E.map_id,Category.id_comp]

end

variable (T : TopCat.{0}) (n : ℕ) (K : CochainComplex (Rational.Sh T) ℕ)

local notation "Q" => Rational.Q T
local notation "J" => Rational.Sh T
local notation "H" => DerivedImage.cohomology T n
local notation "C" => DerivedImage.Sh T
local notation "E" => complexify T

theorem on_positive :
    (cohomologyIso T n).hom.app ((Q).obj (Rational.positive K)) ≫
      (E).map (Rational.positiveCohomology K n).hom =
    (H).map (Rational.scalarPositive T K).hom ≫
      (DerivedImage.positiveCohomology ((Rational.complexN T).obj K) n).hom ≫
        (Rational.complexHomology T K n).hom := by
  let M := (Rational.complexN T).obj K
  let j := (Rational.plusIso E K).hom
  let A := (E).mapCochainComplexPlus.obj (Rational.positive K)
  let B := DerivedImage.positive M
  let v := toChain C (n:ℤ)
  let w := (toChain J (n:ℤ)).app (Rational.positive K)
  have hq : (Rational.positiveCohomology K n).hom = w.hom ≫ (K.extendHomologyIso natInt (index n)).hom :=
    (Category.assoc _ _ _).symm
  have hc : (DerivedImage.positiveCohomology M n).hom =
      v.hom.app B ≫ (M.extendHomologyIso natInt (index n)).hom :=
    (Category.assoc _ _ _).symm
  rw [on_chain,hq,hc]
  exact route H E ((scalarExtensionIso T).hom.app (Rational.positive K))
    ((DerivedImage.Q T).map j) (v.hom.app A) (v.hom.app B)
    (homologyMap (expanded E K).hom (n:ℤ)) (M.extendHomologyIso natInt (index n)).hom
    (Rational.complexHomology T K n).hom (mapped E (K.extend natInt) n).hom
    w (K.extendHomologyIso natInt (index n)).hom (v.hom.naturality j) (adjusted E K n)

end SharpPeriods.RelativeBetti.Coefficients
