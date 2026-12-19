module

public import PeriodAffineSphere.Cover
public import PeriodSchemes.Displayed

@[expose] public section

/-!
# A semialgebraic coordinate embedding for an arbitrary affine scheme pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.AlgSphere

open Set DeRham
open scoped Classical

open Schemes CategoryTheory Boxes Stokes.Description
open scoped AffineRings

namespace Single

variable {R K : Type} [CommRing R] [Algebra ℂ R] [CommRing K] [Algebra ℂ K]
  (E : AffineRings.Affine R) (S : AffineRings.Affine K) (p : K →ₐ[ℂ] R) (I : Ideal R)

def embedded : Triangulating.Frame (Point (affine R)) E.dim where
  map := ⟨fun x => E.store (algebraMapOf x),E.continuous_store.comp (affineHomeo R).symm.continuous⟩
  embedding := (Topology.IsEmbedding.subtypeVal.comp (displayHomeo E).isEmbedding).comp (affineHomeo R).symm.isEmbedding

theorem embedding_apply (f : Character R) : (embedded E).map (specMap f) = E.store f :=
  congrArg E.store (affineEquiv.left_inv f)

theorem base_apply (f : Character R) : Schemes.slot (specMap p) S (specMap f) = S.store (f.comp p) := by
  rw [Schemes.slot,← spec_comp]
  exact congrArg S.store (affineEquiv.left_inv _)

theorem embedded_fiber (t : S.Ambient) :
    (embedded E).map '' (bundle (specMap p) S (cut I)).locus t = S.fiber E p ⊥ t := by
  ext x
  rw [S.fiber_iff]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨f,rfl⟩ := affineEquiv.surjective y
    exact ⟨f,bot_le,(base_apply S p f).symm.trans hy,(embedding_apply E f).symm⟩
  rintro ⟨f,_,hy,rfl⟩
  exact ⟨specMap f,(base_apply S p f).trans hy,embedding_apply E f⟩

theorem embedded_cut : (embedded E).map '' range (along (cut I)) = E.locus I := by
  have he (b : Character (R ⧸ I)) : (embedded E).map (along (cut I) (specMap b)) =
      E.store ((AffineRings.quotientHomeo I) b).val := by
    rw [along,cut,← spec_comp,embedding_apply]
    rfl
  ext x
  rw [E.locus_iff]
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    obtain ⟨f,rfl⟩ := affineEquiv.surjective y
    exact ⟨_,((AffineRings.quotientHomeo I) f).2,(he f).symm⟩
  rintro ⟨f,hf,rfl⟩
  obtain ⟨z,hz⟩ := (AffineRings.quotientHomeo I).surjective ⟨f,hf⟩
  exact ⟨_,mem_range_self _,(he z).trans (congrArg (E.store ∘ Subtype.val) hz)⟩

end Single
end SharpPeriods.AlgSphere
