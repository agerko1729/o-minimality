module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Injective.Resolution
public import PeriodTransverseBetti.Specialization

@[expose] public section

/-!
# The derived topological nearby image on a smooth divisor
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Termwise inverse image of nonnegative complexes
-/

section n0positive

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
variable (f : Y ⟶ X)
open ComplexShape (embeddingUpNat)
open TopCat.Sheaf (IsFlasque)
variable (K : CochainComplex (Sh X) ℕ)

def compIsoNat (i : ℕ) :
    (back f).obj ((K.extend embeddingUpNat).X ↑i) ≅
      (((run (back f)).obj K).extend embeddingUpNat).X ↑i :=
  (back f).mapIso (K.extendXIso embeddingUpNat (i := i) rfl) ≪≫
    (((run (back f)).obj K).extendXIso embeddingUpNat (i := i) rfl).symm

def compIso : ∀ i : ℤ, ((((back f).mapHomologicalComplex (.up ℤ)).obj (DerivedImage.positive K).obj).X i) ≅
    (DerivedImage.positive ((run (back f)).obj K)).obj.X i
  | .ofNat i => compIsoNat f K i
  | .negSucc i => ((back f).map_isZero
    (CochainComplex.isZero_of_isStrictlyGE (K.extend embeddingUpNat) 0 (Int.negSucc i) (by omega))).iso
      (CochainComplex.isZero_of_isStrictlyGE
        (((run (back f)).obj K).extend embeddingUpNat) 0 (Int.negSucc i) (by omega))

def pullPositive :
    (((back f).mapHomologicalComplex (.up ℤ)).obj (DerivedImage.positive K).obj) ≅ (DerivedImage.positive ((run (back f)).obj K)).obj := by
  refine HomologicalComplex.Hom.isoOfComponents (compIso f K) ?_
  rintro (i | i) j hij
  · cases j with
    | negSucc j => change (i : ℤ) + 1 = Int.negSucc j at hij; omega
    | ofNat j =>
      change (compIsoNat f K i).hom ≫ (((run (back f)).obj K).extend embeddingUpNat).d ↑i ↑j =
        (back f).map ((K.extend embeddingUpNat).d ↑i ↑j) ≫ (compIsoNat f K j).hom
      have hi : embeddingUpNat.f i = (i : ℤ) := rfl
      have hj : embeddingUpNat.f j = (j : ℤ) := rfl
      rw [K.extend_d_eq embeddingUpNat hi hj, ((run (back f)).obj K).extend_d_eq embeddingUpNat hi hj]
      let ei := (back f).mapIso (K.extendXIso embeddingUpNat hi)
      let ej := (back f).mapIso (K.extendXIso embeddingUpNat hj)
      let gi := ((run (back f)).obj K).extendXIso embeddingUpNat hi
      let gj := ((run (back f)).obj K).extendXIso embeddingUpNat hj
      rw [Functor.map_comp, Functor.map_comp]
      change (ei.hom ≫ gi.inv) ≫ gi.hom ≫ (back f).map (K.d i j) ≫ gj.inv =
        (ei.hom ≫ (back f).map (K.d i j) ≫ ej.inv) ≫ ej.hom ≫ gj.inv
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · exact ((back f).map_isZero (CochainComplex.isZero_of_isStrictlyGE
      (K.extend embeddingUpNat) 0 (Int.negSucc i) (by omega))).eq_of_src _ _

end n0positive

/-!
## The derived topological nearby image on a smooth divisor
-/

section n0image

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
variable {Z : TopCat.{0}} (g : Y → ℂ) (i : Z ⟶ Y) (A : Sh Y)
abbrev derived (Y : TopCat.{0}) := DerivedCategory (Sh Y)
abbrev placed (Y : TopCat.{0}) : Sh Y ⥤ derived Y := DerivedCategory.Plus.singleFunctor (Sh Y) 0 ⋙ DerivedCategory.Plus.ι
abbrev nearby : Sh Y ⥤ derived Z :=
  back (normal g) ⋙ DerivedCategory.Plus.singleFunctor (Sh (total g)) 0 ⋙ R (normal g) ⋙
    DerivedCategory.Plus.ι ⋙ (back i).mapDerivedCategory

variable (K : CochainComplex (Sh (total g)) ℕ)
 (u : (atNatZero (total g)).obj (moved (normal g) A) ⟶ K) (hu : QuasiIso u)
 (hs : ∀ n,TopCat.Sheaf.IsFlasque (K.X n))

def computesNearby : (nearby g i).obj A ≅
    DerivedCategory.Plus.ι.obj ((Q Z).obj (DerivedImage.positive ((run (back i)).obj ((onNat (normal g)).obj K)))) := by
  let L := (onNat (normal g)).obj K
  let e := DerivedCategory.Plus.ι.mapIso (pushDescription g A K u hu hs) ≪≫
    (DerivedCategory.Plus.QCompιIso _).app (DerivedImage.positive L)
  exact (back i).mapDerivedCategory.mapIso e ≪≫
    (back i).mapDerivedCategoryFactors.app (DerivedImage.positive L).obj ≪≫
    DerivedCategory.Q.mapIso (pullPositive i L) ≪≫
    ((DerivedCategory.Plus.QCompιIso _).app (DerivedImage.positive ((run (back i)).obj L))).symm

abbrev resolution := injectiveResolution (moved (normal g) A)
abbrev complex := (resolution g A).cocomplex
theorem flasque (n : ℕ) : TopCat.Sheaf.IsFlasque ((complex g A).X n) :=
  injective_flasque _

def realization := computesNearby g i A (complex g A) (resolution g A).ι
  (resolution g A).quasiIso (flasque g A)

def restriction (t : SmoothAlong g i) (h : Local i A) :
    (placed Z).obj ((back i).obj A) ≅ (nearby g i).obj A :=
  DerivedCategory.Plus.ι.mapIso (localDescription g i A t h (complex g A)
      (resolution g A).ι (resolution g A).quasiIso (flasque g A)) ≪≫ (realization g i A).symm

end n0image

end
end SharpPeriods.TransverseBetti
