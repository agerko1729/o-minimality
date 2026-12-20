module

public import PeriodRelativeBettiRational.Category

@[expose] public section

/-!
# Mapping bounded below complexes extended from nonnegative degrees
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Rational

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits ComplexShape

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  (F : A ⥤ B) [F.Additive] (K : CochainComplex A ℕ)

def positive : CochainComplex.Plus A := ⟨K.extend embeddingUpNat,0,inferInstance⟩

def compIsoNat (i : ℕ) :
    F.obj ((K.extend embeddingUpNat).X ↑i) ≅
      (((F.mapHomologicalComplex (.up ℕ)).obj K).extend embeddingUpNat).X ↑i :=
  F.mapIso (K.extendXIso embeddingUpNat (i := i) rfl) ≪≫
    (((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso embeddingUpNat (i := i) rfl).symm

def compIso : ∀ i : ℤ, ((F.mapCochainComplexPlus.obj (positive K)).obj.X i) ≅
    (positive ((F.mapHomologicalComplex (.up ℕ)).obj K)).obj.X i
  | .ofNat i => compIsoNat F K i
  | .negSucc i => (F.map_isZero
    (CochainComplex.isZero_of_isStrictlyGE (K.extend embeddingUpNat) 0 (Int.negSucc i) (by omega))).iso
      (CochainComplex.isZero_of_isStrictlyGE
        (((F.mapHomologicalComplex (.up ℕ)).obj K).extend embeddingUpNat) 0 (Int.negSucc i) (by omega))

def pushPositive :
    (F.mapCochainComplexPlus.obj (positive K)).obj ≅ (positive ((F.mapHomologicalComplex (.up ℕ)).obj K)).obj := by
  refine HomologicalComplex.Hom.isoOfComponents (compIso F K) ?_
  rintro (i | i) j hij
  · cases j with
    | negSucc j => change (i : ℤ) + 1 = Int.negSucc j at hij; omega
    | ofNat j =>
      change (compIsoNat F K i).hom ≫ (((F.mapHomologicalComplex (.up ℕ)).obj K).extend embeddingUpNat).d ↑i ↑j =
        F.map ((K.extend embeddingUpNat).d ↑i ↑j) ≫ (compIsoNat F K j).hom
      have hi : embeddingUpNat.f i = (i : ℤ) := rfl
      have hj : embeddingUpNat.f j = (j : ℤ) := rfl
      rw [K.extend_d_eq embeddingUpNat hi hj, ((F.mapHomologicalComplex (.up ℕ)).obj K).extend_d_eq embeddingUpNat hi hj]
      let ei := F.mapIso (K.extendXIso embeddingUpNat hi)
      let ej := F.mapIso (K.extendXIso embeddingUpNat hj)
      let gi := ((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso embeddingUpNat hi
      let gj := ((F.mapHomologicalComplex (.up ℕ)).obj K).extendXIso embeddingUpNat hj
      rw [Functor.map_comp, Functor.map_comp]
      change (ei.hom ≫ gi.inv) ≫ gi.hom ≫ F.map (K.d i j) ≫ gj.inv =
        (ei.hom ≫ F.map (K.d i j) ≫ ej.inv) ≫ ej.hom ≫ gj.inv
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · exact (F.map_isZero (CochainComplex.isZero_of_isStrictlyGE
      (K.extend embeddingUpNat) 0 (Int.negSucc i) (by omega))).eq_of_src _ _


def plusIso : F.mapCochainComplexPlus.obj (positive K) ≅ positive ((F.mapHomologicalComplex (.up ℕ)).obj K) :=
  ObjectProperty.isoMk _ (pushPositive F K)

def extendMap {L : CochainComplex A ℕ} (f : K ⟶ L) : positive K ⟶ positive L :=
  ObjectProperty.homMk (HomologicalComplex.extendMap f embeddingUpNat)

theorem extend_retract {L : CochainComplex A ℕ} (f : K ⟶ L) (g : L ⟶ K) (h : f ≫ g = 𝟙 K) :
    extendMap K f ≫ extendMap L g = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  change HomologicalComplex.extendMap f _ ≫ HomologicalComplex.extendMap g _ = 𝟙 _
  rw [← HomologicalComplex.extendMap_comp,h,HomologicalComplex.extendMap_id]

end SharpPeriods.RelativeBetti.Rational
