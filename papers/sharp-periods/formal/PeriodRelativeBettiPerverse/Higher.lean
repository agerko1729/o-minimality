module

public import PeriodRelativeBettiPerverse.Bounded
public import PeriodRelativeBettiRational.Compare
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

@[expose] public section

/-!
# Perverse degrees of the actual relative direct images on a stable stratum
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Perverse

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated AlgebraicGeometry
open scoped Schemes
attribute [local instance] HasDerivedCategory.standard

variable {K : Type} [Field K] {T : TopCat.{0}} {Z : D K T} {n : ℕ} (h : Range Z n) (d : ℤ)

def Range.obj : Objects K T d := ⟨Z,h.inside d⟩
def Range.image (m : ℤ) := (Hperv K T d m ⋙ embed K T d).obj (h.obj d)

def Range.degree (k : ℤ) : h.image d (k+d) ≅ (place K T d).obj ((H _ k).obj Z) :=
  (localFormula K T d k).app (h.obj d)

theorem Range.vanish (k : ℤ) (hk : k < d ∨ (n:ℤ)+d ≤ k) : IsZero (h.image d k) := by
  have hr : IsZero ((H _ (k-d)).obj Z) := by
    rcases hk with hk | hk
    · exact (DerivedCategory.isGE_iff _ _).mp h.1 _ (by omega)
    exact (DerivedCategory.isLE_iff _ _).mp h.2.1 _ (by omega)
  have e := h.degree d (k-d)
  rw [sub_add_cancel] at e
  exact ((place K T d).map_isZero hr).of_iso e

variable {S X Y : Schemes.Space} (p : X ⟶ S) (i : Y ⟶ X)
  [LocallyOfFiniteType S.hom] [LocallyOfFiniteType X.hom] [CompactSpace X.left] [IsClosedImmersion i.left]
  (hb : Local.Stable (family p i)) {m : ℕ} (hm : BoundedBy p i m) (k : ℕ)

def rational : (rangeQ p i hb hm).image d (k+d) ≅
    (place ℚ (Image.space S) d).obj (LocalSystem.localSystem (family p i) k) :=
  (rangeQ p i hb hm).degree d k ≪≫ (place ℚ (Image.space S) d).mapIso (LocalSystem.rational p i k hb)

def complex : (rangeC p i hb hm).image d (k+d) ≅
    (place ℂ (Image.space S) d).obj ((family p i).rule k).sheaf :=
  (rangeC p i hb hm).degree d k ≪≫ (place ℂ (Image.space S) d).mapIso (Local.localSystem p i k hb)

def fromQ : (place ℂ (Image.space S) d).obj ((Rational.complexify _).obj (Rational.higher p i k)) ≅
    (rangeC p i hb hm).image d (k+d) :=
  (place ℂ (Image.space S) d).mapIso (Rational.compareHigher p i k) ≪≫ ((rangeC p i hb hm).degree d k).symm

def derivedExtension (T : TopCat.{0}) : D ℚ T ⥤ D ℂ T := (Rational.complexify T).mapDerivedCategory

def placeExtension (T : TopCat.{0}) :
    place ℚ T d ⋙ derivedExtension T ≅ Rational.complexify T ⋙ place ℂ T d :=
  Functor.isoWhiskerRight (shiftSingle _ d) _ ≪≫
    (Rational.complexify T).mapDerivedCategorySingleFunctor (-d) ≪≫
    Functor.isoWhiskerLeft _ (shiftSingle _ d).symm

def extension : (derivedExtension (Image.space S)).obj ((rangeQ p i hb hm).image d (k+d)) ≅
    (rangeC p i hb hm).image d (k+d) :=
  (derivedExtension _).mapIso ((rangeQ p i hb hm).degree d k) ≪≫
    (placeExtension d _).app (Rational.higher p i k) ≪≫ fromQ d p i hb hm k

end SharpPeriods.RelativeBetti.Perverse
