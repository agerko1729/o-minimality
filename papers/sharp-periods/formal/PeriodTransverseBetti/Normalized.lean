module

public import PeriodTransverseBetti.Comparison
public import PeriodTransverseBetti.Shifts

@[expose] public section

/-!
# Both realizations on the canonical algebraic base change
-/

namespace SharpPeriods.TransverseBetti

open Set Function Filter Metric Topology SharpLN.LN AlgebraicBundle

set_option autoImplicit false

noncomputable section

/-!
## Normalized specialization of the shifted analytic de Rham comparison
-/

section n0perv

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open scoped Topology Schemes AlgebraicGeometry
open AlgebraicGeometry GeometricPeriods HodgeSheaf
attribute [local instance] HasDerivedCategory.standard
variable {X Y : Schemes.Space} [Smooth X.hom] [Smooth Y.hom]
  {f : X ⟶ Y} {P : Pair Y} {Q : Pair X} (C : GeometricComparison.Compatible P Q f)
variable (g : Points Y → ℂ) (D : Image P) (E : Image Q) (d : ℤ)
abbrev DR := (shiftFunctor (derived (Points Y)) d).obj (DerivedCategory.Q.obj (AnalyticDR.complex D.F))

def lifted : DerivedCategory.Plus.ι.obj ((shifted (Points Y) d).obj P.cohom) ≅ DR D d :=
  ((DerivedCategory.Plus.ι.commShiftIso d).app ((singleD _).obj P.cohom)) ≪≫
    (shiftFunctor _ d).mapIso (realized D)

def plus : DerivedImage.Derived (Points Y) :=
  ⟨DR D d,DerivedCategory.TStructure.t.plus.prop_of_iso (lifted D d) ((shifted (Points Y) d).obj P.cohom).property⟩

def source : (shifted (Points Y) d).obj P.cohom ≅ plus D d := ObjectProperty.isoMk _ (lifted D d)

def complexified : (shifted (Points Y) d).obj (AnalyticComparison.betti P) ≅ plus D d :=
  (shifted (Points Y) d).mapIso (AnalyticComparison.compareQ P) ≪≫ source D d

abbrev Normalized := (normalize g (onPoints f)).obj (plus D d) ≅ DR E (d-1)
def Same (b : (nearby g (onPoints f)).obj P.cohom ≅ DerivedCategory.Q.obj (AnalyticDR.complex E.F))
    (e : Normalized (f := f) g D E d) :=
  (normalize g (onPoints f)).mapIso (complexified D d) ≪≫ e =
    (normalize g (onPoints f)).mapIso ((shifted (Points Y) d).mapIso (AnalyticComparison.compareQ P)) ≪≫
      index g (onPoints f) P.cohom d ≪≫ (shiftFunctor _ (d-1)).mapIso b

def Compares := ∃! b,Agrees C g E b ∧ ∀d,∃! e, Same g D E d b e

private theorem factor {A : Type*} [Category* A] {X Y Z : A} (p : X ≅ Y) (q : X ≅ Z) :
    ∃! e : Y ≅ Z,p ≪≫ e = q := by
  have h : p ≪≫ (p.symm ≪≫ q) = q := Iso.ext (p.hom_inv_id_assoc q.hom)
  exact ⟨_,h,fun _ h' => Iso.ext ((cancel_epi p.hom).mp (congrArg Iso.hom (h'.trans h.symm)))⟩

theorem normalized (h : Realization C g E) : Compares C g D E := by
  obtain ⟨b,hb,hu⟩ := h.2.2
  exact ⟨b,⟨hb,fun _ => factor _ _⟩,fun _ ha => hu _ ha.1⟩

end n0perv

/-!
## Both realizations on the canonical algebraic base change
-/

section n0global

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open RelativeBetti.Image (Sh Mod Psh)
open scoped Classical

open AlgebraicGeometry GeometricPeriods TransverseSpecialization FreeConnection
open scoped AlgebraicGeometry Schemes
attribute [local instance] HasDerivedCategory.standard
variable {Y : Schemes.Space} (V : Op Y) {S : Type} [CommRing S] [Algebra ℂ S]
  (p : Op.ring V →ₐ[ℂ] S) (g : Op.ring V) (T : Divisor p g)
open HodgeSheaf (Points)
open SpecializationRelative (KM)
variable [Smooth Y.hom] [Smooth (Schemes.affine S).hom]
  {P : Pair Y} {Q : Pair (Schemes.affine S)} (C : GeometricComparison.Compatible P Q (embedding V p))
 (D : Image P) (E : Image Q)
local instance : Algebra ℂ (Op.ring (full S)) := (Op.chart (full S)).algebra

def Complete := Matched V p g T C D E ∧ Compares C (Op.value V g) D E

theorem complete (hD : RegularSingular D.F) (hE : RegularSingular E.F) : Complete V p g T C D E :=
  let b := matched V p g T C D E hD hE
  ⟨b,normalized C _ D E b.2.1⟩

theorem global_image (a b : ℤ) : Complete V p g T C (GeometricGlobal.image P a) (GeometricGlobal.image Q b) :=
  complete _ _ _ _ _ _ _ (GeometricGlobal.regular P a) (GeometricGlobal.regular Q b)

variable [Algebra.Smooth ℂ S] (P : Pair Y) (h : MixedInverseImage.Stable P (embedding V p))
def Canonical (a b : ℤ) :=
  let i := embedding V p
  letI := GeometricDirect.finite P.p i
  letI := GeometricDirect.compact P.p i
  let Q := MixedInverseImage.change P i h
  let C := MixedInverseImage.matching P i h
  MixedInverseImage.Integral C ∧ Complete V p g T C (GeometricGlobal.image P a) (GeometricGlobal.image Q b)

theorem canonical (a b : ℤ) : Canonical V p g T P h a b := by
  let i := embedding V p
  have _ := GeometricDirect.finite P.p i
  have _ := GeometricDirect.compact P.p i
  exact ⟨(MixedInverseImage.canonical P i h a b).1,global_image V p g T (MixedInverseImage.matching P i h) a b⟩

end n0global

end
end SharpPeriods.TransverseBetti
