module

public import PeriodTransverseBetti.Monodromy
public import PeriodTransverseBetti.Rebase

@[expose] public section

/-!
# Nearby cycles of the higher direct image and the actual analytic de Rham realization
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## The cone of the actual specialization map vanishes
-/

section n0cone

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Mod Psh)
open scoped Classical

open DerivedImage
attribute [local instance] HasDerivedCategory.standard
variable {X Y : TopCat.{0}}
variable {Z : TopCat.{0}} (g : Y → ℂ) (i : Z ⟶ Y) (A : Sh Y)
open Pretriangulated (Triangle)
open HomologicalComplex

def specialize : (placed Z).obj ((back i).obj A) ⟶ (nearby g i).obj A :=
  let W := (back i).obj A
  let e := DerivedCategory.Plus.ι.mapIso (singleDerived W) ≪≫
    (DerivedCategory.Plus.QCompιIso _).app (DerivedImage.positive ((atNatZero Z).obj W))
  e.hom ≫ DerivedCategory.Q.map (extendMap (TransverseBetti.map g i A (complex g A) (resolution g A).ι)
    ComplexShape.embeddingUpNat) ≫ (model g i A).inv

def Vanishes :=
  ∀ (L : derived Z) (b : (nearby g i).obj A ⟶ L) (c : L ⟶ (shiftFunctor _ 1).obj ((placed Z).obj ((back i).obj A))),
    Triangle.mk (specialize g i A) b c ∈ Pretriangulated.distinguishedTriangles → IsZero L

def SmoothNearby :=
  IsIso (specialize g i A) ∧ Vanishes g i A ∧ ∀c hc, translation g i A c hc = 𝟙 _

theorem smooth (t : SmoothAlong g i) (h : Local i A) : SmoothNearby g i A := by
  let v := TransverseBetti.map g i A (complex g A) (resolution g A).ι
  have hv := quasi g i A t h _ _ (resolution g A).quasiIso (flasque g A)
  have hu : IsIso (DerivedCategory.Q.map (extendMap v ComplexShape.embeddingUpNat)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).mpr ((quasiIso_extendMap_iff v _).mpr hv)
  have hi : IsIso (specialize g i A) := by
    let e := DerivedCategory.Plus.ι.mapIso (singleDerived ((back i).obj A)) ≪≫
      (DerivedCategory.Plus.QCompιIso _).app (DerivedImage.positive ((atNatZero Z).obj ((back i).obj A)))
    exact (e ≪≫ @asIso _ _ _ _ _ hu ≪≫ (model g i A).symm).isIso_hom
  exact ⟨hi,fun _ b c hc => (Triangle.mk (specialize g i A) b c).isZero₃_of_isIso₁ hc hi,
    fun c hc => deck_identity g i A c hc t h⟩

end n0cone

/-!
## Nearby cycles of the higher direct image and the actual analytic de Rham realization
-/

section n0real

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open scoped Topology Schemes AlgebraicGeometry
open AlgebraicGeometry GeometricPeriods HodgeSheaf
attribute [local instance] HasDerivedCategory.standard
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  {f : X ⟶ Y} {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f)
variable (g : Points Y → ℂ) (E : Image Q)

def realized : (TransverseBetti.placed (Points X)).obj Q.cohom ≅ DerivedCategory.Q.obj (AnalyticDR.complex E.F) :=
  (DerivedCategory.singleFunctorIsoCompQ _ 0).app Q.cohom ≪≫ AnalyticDR.unshift E.F E.comparison

def Agrees (e : (nearby g (onPoints f)).obj P.cohom ≅ DerivedCategory.Q.obj (AnalyticDR.complex E.F)) :=
  specialize g (onPoints f) P.cohom ≫ e.hom =
    (TransverseBetti.placed (Points X)).map (rebase C).hom ≫ (realized E).hom

def Realization :=
  SmoothNearby g (onPoints f) P.cohom ∧ (∃! k,Reads C k) ∧ ∃! e,Agrees C g E e

theorem realization_of_smooth (t : SmoothAlong g (onPoints f)) : Realization C g E := by
  have h := smooth g (onPoints f) P.cohom t (fun x => betti_frames P (Schemes.along f x))
  let a := @asIso _ _ _ _ _ h.1
  let b := (TransverseBetti.placed (Points X)).mapIso (rebase C) ≪≫ realized E
  have he : Agrees C g E (a.symm ≪≫ b) := a.hom_inv_id_assoc b.hom
  exact ⟨h,unique C,a.symm ≪≫ b,he,fun _ hk => Iso.ext ((cancel_epi a.hom).mp (hk.trans he.symm))⟩

end n0real

end
end SharpPeriods.TransverseBetti
