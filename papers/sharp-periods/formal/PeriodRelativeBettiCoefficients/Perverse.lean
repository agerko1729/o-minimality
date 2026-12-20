module

public import PeriodRelativeBettiCoefficients.Scheme
public import PeriodRelativeBettiRealization.Realization

@[expose] public section

/-!
# The rational structure of perverse cohomology on a smooth stratum
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Opposite AlgebraicGeometry
open Rational (complexify)
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

section
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  (Q : A ⥤ B) (T : B ⥤ D) (E : A ⥤ C) (L : C ⥤ D)

theorem invertible {X Y : A} {Z W : C} (q : X ≅ Y) (b : E.obj X ≅ Z) (v : Z ≅ W)
    (u : E.obj Y ⟶ W) (h : b.hom ≫ v.hom = E.map q.hom ≫ u) : IsIso u :=
  IsIso.of_isIso_fac_left h.symm

theorem onLayer (t : Q ⋙ T ≅ E ⋙ L) {X Y : A} {Z W : C} {J : B} {K : D}
    (a : J ≅ Q.obj X) (b : K ≅ L.obj Z) (c : E.obj X ≅ Z)
    (x : X ≅ Y) (y : Z ≅ W) (z : E.obj Y ⟶ W) (h : c.hom ≫ y.hom = E.map x.hom ≫ z) :
    (T.map a.hom ≫ t.hom.app X ≫ L.map c.hom ≫ b.inv) ≫ b.hom ≫ L.map y.hom =
      T.map (a.hom ≫ Q.map x.hom) ≫ t.hom.app Y ≫ L.map z := by
  have he : T.map (Q.map x.hom) ≫ t.hom.app Y = t.hom.app X ≫ L.map (E.map x.hom) :=
    t.hom.naturality x.hom
  simp only [Category.assoc,Iso.inv_hom_id_assoc,Functor.map_comp]
  rw [reassoc_of% he,← L.map_comp c.hom y.hom,h,L.map_comp]

end

variable {S X Y : Schemes.Space} [LocallyOfFiniteType S.hom] (p : X ⟶ S) (i : Y ⟶ X)
  [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
  (k : ℕ) (h : Local.Stable (family p i)) {m : ℕ} (hm : Perverse.BoundedBy p i m) (d : ℤ)

local notation "T" => Image.space S
local notation "F" => family p i

include h in
theorem isIso : IsIso (extendFields F k) :=
  invertible (complexify T) (LocalSystem.rational p i k h) (Rational.compareHigher p i k)
    (Local.localSystem p i k h) _ (commutes p i k h)

def fields : (complexify T).obj (LocalSystem.localSystem F k) ≅ ((F).rule k).sheaf :=
  letI := isIso p i k h
  asIso (extendFields F k)

/-- The derived scalar extension of the shifted rational local system
uses the actual inclusion of fields on all integral cycles. -/
theorem shifted :
    Perverse.extension d p i h hm k ≪≫ Perverse.complex d p i h hm k =
      (Perverse.derivedExtension T).mapIso (Perverse.rational d p i h hm k) ≪≫
        (Perverse.placeExtension d T).app (LocalSystem.localSystem F k) ≪≫
        (Perverse.place ℂ T d).mapIso (fields p i k h) := by
  apply Iso.ext
  exact onLayer (Perverse.place ℚ T d) (Perverse.derivedExtension T)
    (complexify T) (Perverse.place ℂ T d) (Perverse.placeExtension d T)
    ((Perverse.rangeQ p i h hm).degree d k) ((Perverse.rangeC p i h hm).degree d k)
    (Rational.compareHigher p i k) (LocalSystem.rational p i k h)
    (Local.localSystem p i k h) (extendFields F k) (commutes p i k h)

end SharpPeriods.RelativeBetti.Coefficients
