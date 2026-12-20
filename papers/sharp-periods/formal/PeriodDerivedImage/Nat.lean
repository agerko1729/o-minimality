module

public import PeriodDerivedImage.Positive

@[expose] public section

/-!
# The relative direct image from a nonnegative resolution
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.DerivedImage

variable {X Y : TopCat.{0}}

attribute [local instance] HasDerivedCategory.standard
variable (f : X ⟶ Y)


open ComplexShape (embeddingUpNat)
open TopCat.Sheaf (IsFlasque)
variable (K : CochainComplex (Sh X) ℕ)

def compIsoNat (i : ℕ) :
    (push f).obj ((K.extend embeddingUpNat).X ↑i) ≅
      (((onNat f).obj K).extend embeddingUpNat).X ↑i :=
  (push f).mapIso (K.extendXIso embeddingUpNat (i := i) rfl) ≪≫
    (((onNat f).obj K).extendXIso embeddingUpNat (i := i) rfl).symm

def compIso : ∀ i : ℤ, (((raw f).obj (positive K)).obj.X i) ≅
    (positive ((onNat f).obj K)).obj.X i
  | .ofNat i => compIsoNat f K i
  | .negSucc i => ((push f).map_isZero
    (CochainComplex.isZero_of_isStrictlyGE (K.extend embeddingUpNat) 0 (Int.negSucc i) (by omega))).iso
      (CochainComplex.isZero_of_isStrictlyGE
        (((onNat f).obj K).extend embeddingUpNat) 0 (Int.negSucc i) (by omega))

def pushPositive :
    ((raw f).obj (positive K)).obj ≅ (positive ((onNat f).obj K)).obj := by
  refine HomologicalComplex.Hom.isoOfComponents (compIso f K) ?_
  rintro (i | i) j hij
  · cases j with
    | negSucc j => change (i : ℤ) + 1 = Int.negSucc j at hij; omega
    | ofNat j =>
      change (compIsoNat f K i).hom ≫ (((onNat f).obj K).extend embeddingUpNat).d ↑i ↑j =
        (push f).map ((K.extend embeddingUpNat).d ↑i ↑j) ≫ (compIsoNat f K j).hom
      have hi : embeddingUpNat.f i = (i : ℤ) := rfl
      have hj : embeddingUpNat.f j = (j : ℤ) := rfl
      rw [K.extend_d_eq embeddingUpNat hi hj, ((onNat f).obj K).extend_d_eq embeddingUpNat hi hj]
      let ei := (push f).mapIso (K.extendXIso embeddingUpNat hi)
      let ej := (push f).mapIso (K.extendXIso embeddingUpNat hj)
      let gi := ((onNat f).obj K).extendXIso embeddingUpNat hi
      let gj := ((onNat f).obj K).extendXIso embeddingUpNat hj
      rw [Functor.map_comp, Functor.map_comp]
      change (ei.hom ≫ gi.inv) ≫ gi.hom ≫ (push f).map (K.d i j) ≫ gj.inv =
        (ei.hom ≫ (push f).map (K.d i j) ≫ ej.inv) ≫ ej.hom ≫ gj.inv
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · exact ((push f).map_isZero (CochainComplex.isZero_of_isStrictlyGE
      (K.extend embeddingUpNat) 0 (Int.negSucc i) (by omega))).eq_of_src _ _

abbrev atNatZero (X : TopCat.{0}) := HomologicalComplex.single (Sh X) (.up ℕ) 0

def kernelNat {A B : Sh X} (g : A ⟶ B) [Epi g] (u : ∀ i, IsFlasque (K.X i))
    (r : (atNatZero X).obj (kernel g) ⟶ K) [QuasiIso r] :
    relativeImage f g ≅ (Q Y).obj (positive ((onNat f).obj K)) :=
  exactImage f (kernel_short g) (positive K) (positive_flasque K u)
    (toPlus (K := single (kernel g)) (L := positive ((atNatZero X).obj (kernel g)))
      (DerivedCategory.Q.mapIso (HomologicalComplex.extendSingleIso embeddingUpNat
        (kernel g) 0 0 rfl).symm) ≪≫ positiveQuasi r) ≪≫
    toPlus (K := (raw f).obj (positive K)) (L := positive ((onNat f).obj K))
      (DerivedCategory.Q.mapIso (pushPositive f K))

end SharpPeriods.DerivedImage
