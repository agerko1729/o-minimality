module

public import PeriodDerivedImage.Relative
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

@[expose] public section

/-!
# Bounded below complexes and their cohomology sheaves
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

def positive : Complex X := ⟨K.extend embeddingUpNat, 0, inferInstance⟩

abbrev onNat := (push f).mapHomologicalComplex (.up ℕ)

theorem positive_flasque (u : ∀ i, IsFlasque (K.X i)) : Flasque (positive K).obj := by
  rintro (i | i)
  · have := u i
    let e := K.extendXIso embeddingUpNat (i := i) (i' := Int.ofNat i) rfl
    exact of_total e.hom (0 : _ ⟶ K.X i) e.inv 0 (by rw [zero_comp, add_zero]; exact e.hom_inv_id)
  · exact zero_flasque (CochainComplex.isZero_of_isStrictlyGE (K.extend embeddingUpNat) 0 (Int.negSucc i) (by omega))

abbrev cohomology (X : TopCat.{0}) (k : ℤ) : Derived X ⥤ Sh X :=
  DerivedCategory.Plus.ι ⋙ DerivedCategory.homologyFunctor _ k

def positiveCohomology (k : ℕ) :
    (cohomology X k).obj ((Q X).obj (positive K)) ≅ K.homology k :=
  (DerivedCategory.homologyFunctor _ (k : ℤ)).mapIso
    ((DerivedCategory.Plus.QCompιIso _).app (positive K)) ≪≫
  (DerivedCategory.homologyFunctorFactors _ (k : ℤ)).app (positive K).obj ≪≫
  K.extendHomologyIso embeddingUpNat (j := k) (j' := (k : ℤ)) rfl

def positiveQuasi {K L : CochainComplex (Sh X) ℕ} (a : K ⟶ L) [ha : QuasiIso a] :
    (Q X).obj (positive K) ≅ (Q X).obj (positive L) := by
  let b := HomologicalComplex.extendMap a embeddingUpNat
  have h : QuasiIso b := (HomologicalComplex.quasiIso_extendMap_iff a _).mpr ha
  exact toPlus (@asIso _ _ _ _ (DerivedCategory.Q.map b)
    ((DerivedCategory.isIso_Q_map_iff_quasiIso (Sh X) b).mpr h))

end SharpPeriods.DerivedImage
