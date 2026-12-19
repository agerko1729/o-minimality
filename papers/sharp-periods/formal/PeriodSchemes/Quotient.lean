module

public import PeriodSchemes.Point
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

@[expose] public section

/-!
# Affine pullbacks of closed immersions
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open CategoryTheory.Limits

variable {R : Type} [CommRing R] [Algebra ℂ R]

def cut (I : Ideal R) : affine (R ⧸ I) ⟶ affine R := specMap (Ideal.Quotient.mkₐ ℂ I)

variable {X Y : Space} (f : X ⟶ Y) (u : affine R ⟶ Y)

/-- A closed immersion pulled back over an affine test scheme. -/
structure SectionCut where
  ideal : Ideal R
  into : affine (R ⧸ ideal) ⟶ X
  comm : into ≫ f = cut ideal ≫ u
  lift : ∀ (p : Point X) (q : Point (affine R)), along f p = along u q →
    ∃ z : Point (affine (R ⧸ ideal)), along into z = p ∧ along (cut ideal) z = q

theorem sectionCut [IsClosedImmersion f.left] : Nonempty (SectionCut f u) := by
  let q := pullback.snd f.left u.left
  let p := pullback.fst f.left u.left
  obtain ⟨I,e,he⟩ := IsClosedImmersion.Spec_iff.mp (show IsClosedImmersion q from inferInstance)
  change q = e.hom ≫ (cut I).left at he
  have hv : (e.inv ≫ p) ≫ f.left = (cut I).left ≫ u.left := by
    rw [Category.assoc,show p ≫ f.left = q ≫ u.left from pullback.condition,
      he,Category.assoc,Iso.inv_hom_id_assoc]
  let v : affine (R ⧸ I) ⟶ X := Over.homMk (e.inv ≫ p) (by
    rw [← f.w,← Category.assoc,hv,Category.assoc,u.w,(cut I).w])
  refine ⟨I,v,Over.OverMorphism.ext hv,fun x y h => ?_⟩
  let z := pullback.lift x.left y.left (congrArg (fun a : Point Y => a.left) h)
  have hq : (z ≫ e.hom) ≫ (cut I).left = y.left := by
    rw [Category.assoc,← he]
    exact pullback.lift_snd _ _ _
  let w : Point (affine (R ⧸ I)) := Over.homMk (z ≫ e.hom) (by
    rw [← (cut I).w,← Category.assoc,hq,y.w])
  refine ⟨w,Over.OverMorphism.ext ?_,Over.OverMorphism.ext hq⟩
  change (z ≫ e.hom) ≫ e.inv ≫ p = x.left
  rw [Category.assoc,Iso.hom_inv_id_assoc]
  exact pullback.lift_fst _ _ _
end SharpPeriods.Schemes
