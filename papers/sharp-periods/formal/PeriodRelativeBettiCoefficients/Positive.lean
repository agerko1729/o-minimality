module

public import PeriodRelativeBettiCoefficients.Square
public import PeriodRelativeBettiImage.Scheme

@[expose] public section

/-!
# Naturality of passage between bounded-below and nonnegative cochains
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex
attribute [local instance] HasDerivedCategory.standard
open DerivedImage ComplexShape

variable {X : TopCat.{0}} {K L : CochainComplex (Sh X) ℕ} (a : K ⟶ L) [ha : QuasiIso a]
  (n : ℕ)

theorem positive_map :
    (DerivedImage.cohomology X n).map (positiveQuasi a).hom ≫ (positiveCohomology L n).hom =
      (positiveCohomology K n).hom ≫ homologyMap a n := by
  let I := DerivedCategory.Plus.ι (C := Sh X)
  let v := DerivedCategory.Plus.QCompιIso (Sh X)
  let A (P : CochainComplex (Sh X) ℕ) :
      I.obj ((DerivedImage.Q X).obj (positive P)) ≅ DerivedCategory.Q.obj (P.extend embeddingUpNat) :=
    v.app (positive P)
  let b := extendMap a embeddingUpNat
  have e : I.map (positiveQuasi a).hom =
      (A K).hom ≫ DerivedCategory.Q.map b ≫ (A L).inv := by
    exact I.map_preimage _
  let H := DerivedCategory.homologyFunctor (Sh X) (n:ℤ)
  let t := DerivedCategory.homologyFunctorFactors (Sh X) (n:ℤ)
  let t' (P : CochainComplex (Sh X) ℤ) :
      H.obj (DerivedCategory.Q.obj P) ⟶ P.homology (n:ℤ) := t.hom.app P
  have hn : embeddingUpNat.f n = (n : ℤ) := rfl
  have h (P : CochainComplex (Sh X) ℕ) : (positiveCohomology P n).hom =
      H.map ((A P).hom) ≫ t' (P.extend embeddingUpNat) ≫
        (P.extendHomologyIso embeddingUpNat hn).hom := rfl
  change H.map (I.map (positiveQuasi a).hom) ≫ _ = _
  rw [h,h,← Functor.map_comp_assoc,e]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,Functor.map_comp]
  have ht : H.map (DerivedCategory.Q.map b) ≫ t' _ = t' _ ≫ homologyMap b n :=
    t.hom.naturality b
  with_unfolding_all rw [reassoc_of% ht,show b = extendMap a embeddingUpNat from rfl,extendHomologyIso_hom_naturality]

open AlgebraicGeometry
open scoped Schemes

variable {T V S : Schemes.Space} (p : V ⟶ S) (i : T ⟶ V)
  [LocallyOfFiniteType S.hom] [LocallyOfFiniteType V.hom] [CompactSpace V.left] [IsClosedImmersion i.left]

theorem tube (k : ℕ) :
    (Image.schemeCohomology p i k).hom ≫ homologyMap (Image.tubeSheaves p i).hom k =
      (Rational.higherC p i k).hom := by
  let a := Image.tubeSheaves p i
  let _ := Image.iso_quasi a
  let J := DerivedImage.cohomology (Image.space S) k
  have e : (Image.scheme p i).hom ≫ (positiveQuasi a.hom).hom = (Rational.schemeC p i).hom := by
    change ((Rational.schemeC p i).hom ≫ (positiveQuasi a.hom).inv) ≫ _ = _
    rw [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  change (J.map _ ≫ (positiveCohomology _ _).hom) ≫ homologyMap a.hom k = J.map _ ≫ _
  with_unfolding_all rw [Category.assoc,← positive_map a.hom k,← Functor.map_comp_assoc,e]

end SharpPeriods.RelativeBetti.Coefficients
