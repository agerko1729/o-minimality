module

public import PeriodRelativeBettiCoefficients.Functors

@[expose] public section

/-!
# Naturality and change of cohomology models for a composite of exact functors
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Coefficients

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open Rational (sh mapIso)

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  (Q : A ⥤ B) (T : B ⥤ D) (E : A ⥤ C) (L : C ⥤ D)
  [Q.Additive] [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
  [E.Additive] [PreservesFiniteLimits E] [PreservesFiniteColimits E]
  [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

theorem towers (t : Q ⋙ T ⟶ E ⋙ L) (K : CochainComplex A ℕ) (M : CochainComplex C ℕ)
    (v : (onNat T).obj ((onNat Q).obj K) ⟶ (onNat L).obj ((onNat E).obj K))
    (a : (onNat E).obj K ⟶ M) (k : ℕ) (hv : v.f k = t.app (K.X k))
    {X : A} {Y : C} (x : X ≅ K.homology k) (y : Y ≅ M.homology k) :
    ((mapIso T ((onNat Q).obj K) k).inv ≫ homologyMap (v ≫ (onNat L).map a) k) ≫
      (mapIso L M k).hom ≫ L.map y.inv =
    T.map ((mapIso Q K k).hom ≫ Q.map x.inv) ≫ t.app X ≫
      L.map (E.map x.hom ≫ (mapIso E K k).inv ≫ homologyMap a k ≫ y.inv) := by
  have h := swap Q T E L t K v k hv
  have ht : T.map (Q.map x.inv) ≫ t.app X = t.app (K.homology k) ≫ L.map (E.map x.inv) :=
    t.naturality x.inv
  simp only [homologyMap_comp,Functor.map_comp,Category.assoc]
  rw [reassoc_of% (commute L a k),reassoc_of% h,reassoc_of% ht]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id]
  rw [E.map_id,Category.id_comp]

end SharpPeriods.RelativeBetti.Coefficients
