module

public import PeriodRelativeBettiCoefficients.Change
public import PeriodRelativeBettiCoefficients.Positive

@[expose] public section

/-!
# The map on higher direct images is cohomology of the original derived comparison
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry
open Rational (complexify)
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

section
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  (Q : A ⥤ B) (H : B ⥤ D) (J : A ⥤ C) (E : C ⥤ D)

theorem derived_route (t : Q ⋙ H ≅ J ⋙ E) {X Y : A} {U V W : B} {Z : C} {L M : D}
    (f : X ⟶ Y) (g : Q.obj Y ⟶ U) (u : U ⟶ V) (v : W ≅ V) (k : J.obj Y ⟶ Z)
    (a : H.obj U ≅ L) (b : H.obj V ≅ M) (r : L ≅ E.obj Z) (d : L ⟶ M)
    (hg : t.hom.app Y ≫ E.map k = H.map g ≫ a.hom ≫ r.hom)
    (hu : H.map u ≫ b.hom = a.hom ≫ d) :
    H.map (Q.map f ≫ g ≫ u ≫ v.inv) =
      t.hom.app X ≫ E.map (J.map f ≫ k) ≫ r.inv ≫ d ≫ (b.inv ≫ H.map v.inv) := by
  have he : t.hom.app X ≫ E.map (J.map f) = H.map (Q.map f) ≫ t.hom.app Y :=
    (t.hom.naturality f).symm
  simp only [Functor.map_comp,Category.assoc]
  rw [reassoc_of% he,reassoc_of% hg,Iso.hom_inv_id_assoc,← reassoc_of% hu,Iso.hom_inv_id_assoc]

theorem derived_iso (t : Q ⋙ H ≅ J ⋙ E) {X Y : A} {U V W : B} {Z : C} {L M : D}
    (f : X ≅ Y) (g : Q.obj Y ≅ U) (u : U ≅ V) (v : W ≅ V) (k : J.obj Y ≅ Z)
    (a : H.obj U ≅ L) (b : H.obj V ≅ M) (r : L ≅ E.obj Z) (d : L ≅ M)
    (hg : t.hom.app Y ≫ E.map k.hom = H.map g.hom ≫ a.hom ≫ r.hom)
    (hu : H.map u.hom ≫ b.hom = a.hom ≫ d.hom) :
    H.mapIso (Q.mapIso f ≪≫ g ≪≫ u ≪≫ v.symm) =
      t.app X ≪≫ E.mapIso (J.mapIso f ≪≫ k) ≪≫ r.symm ≪≫ d ≪≫ (H.mapIso v ≪≫ b).symm := by
  apply Iso.ext
  exact derived_route Q H J E t f.hom g.hom u.hom v k.hom a b r d.hom hg hu

end

variable {S X Y : Schemes.Space} (p : X ⟶ S) (i : Y ⟶ X) [LocallyOfFiniteType S.hom]
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left] (k : ℕ)
local notation "T" => Image.space S

/-- This equality does not require local constancy or smoothness of the base. -/
theorem derived :
    (DerivedImage.cohomology T k).mapIso (Rational.comparison p i) =
      (cohomologyIso T k).app (Rational.image p i) ≪≫ Rational.compareHigher p i k := by
  let M := Rational.model p i
  let N := (Rational.complexN T).obj M
  let u := Rational.compare p i
  let _ : QuasiIso u := Rational.compare_quasi p i
  let d := Rational.quasiIsoHomology u (Rational.compare_quasi p i) k
  have hp : (DerivedImage.cohomology T k).map (DerivedImage.positiveQuasi u (ha := Rational.compare_quasi p i)).hom ≫
      (DerivedImage.positiveCohomology (Rational.modelC p i) k).hom =
      (DerivedImage.positiveCohomology N k).hom ≫ d.hom := positive_map u (ha := Rational.compare_quasi p i) k
  exact derived_iso (Rational.scalarExtension T) (DerivedImage.cohomology T k)
    (Rational.cohomology T k) (complexify T) (cohomologyIso T k) (Rational.scheme p i)
    (Rational.scalarPositive T M) (DerivedImage.positiveQuasi u (ha := Rational.compare_quasi p i)) (Rational.schemeC p i)
    (Rational.positiveCohomology M k) (DerivedImage.positiveCohomology N k)
    (DerivedImage.positiveCohomology (Rational.modelC p i) k) (Rational.complexHomology T M k)
    d (on_positive T k M) hp

end SharpPeriods.RelativeBetti.Coefficients
