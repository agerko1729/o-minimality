module

public import PeriodSchemes.Embedding
public import PeriodSchemes.Quotient

@[expose] public section

/-!
# Closed immersions induce closed embeddings of complex points
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings
open Topology

variable {R : Type} [CommRing R] [Algebra ℂ R] {X Y : Space}

theorem closed_iff (W : Set (Point X)) : IsClosed W ↔
    ∀ (A : Type) [CommRing A] [Algebra ℂ A] (u : affine A ⟶ X), IsClosed (applyAt u ⁻¹' W) := by
  simp only [← isOpen_compl_iff,open_iff,preimage_compl]

theorem quotient_isClosedMap (I : Ideal R) :
    IsClosedMap (fun x : Character (R ⧸ I) => x.comp (Ideal.Quotient.mkₐ ℂ I)) :=
  (AffineRings.closed I).isClosedMap_subtype_val.comp (AffineRings.quotientHomeo I).isClosedMap

variable (f : X ⟶ Y) (u : affine R ⟶ Y)

theorem SectionCut.image (A : SectionCut f u) (W : Set (Point X)) :
    applyAt u ⁻¹' (along f '' W) =
      (fun x : Character (R ⧸ A.ideal) => x.comp (Ideal.Quotient.mkₐ ℂ A.ideal)) '' (applyAt A.into ⁻¹' W) := by
  ext x
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨z,hz,he⟩ := A.lift p (specMap x) h
    rw [← spec_recover z] at hz he
    have hx : applyAt A.into (algebraMapOf z) ∈ W := (congrArg (· ∈ W) hz).mpr hp
    exact ⟨algebraMapOf z,hx,spec_inj ((spec_comp _ _).trans he)⟩
  rintro ⟨p,hp,rfl⟩
  refine ⟨applyAt A.into p,hp,?_⟩
  unfold along applyAt
  rw [Category.assoc,A.comm,spec_comp,Category.assoc]
  rfl

theorem along_closed [IsClosedImmersion f.left] : IsClosedMap (along f) := by
  intro W hW
  refine (closed_iff _).mpr (fun R _ _ u => ?_)
  let A := (sectionCut f u).some
  rw [A.image]
  exact quotient_isClosedMap _ _ (hW.preimage (continuous_applyAt _))

theorem closed_embedding [IsClosedImmersion f.left] : IsClosedEmbedding (along f) :=
  .of_continuous_injective_isClosedMap (continuous_along f) (along_inj f) (along_closed f)
end SharpPeriods.Schemes
