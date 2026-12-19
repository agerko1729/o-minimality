module

public import PeriodSchemes.Topology

@[expose] public section

/-!
# Open immersions induce open embeddings in the usual complex topology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings
open Topology

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

theorem affine_apply (u : affine R ⟶ affine S) (x : Character R) :
    applyAt u x = specMap (x.comp (algebraMapOf u)) := by rw [spec_comp,spec_recover]; rfl

theorem continuous_spec : Continuous (specMap : Character R → Point (affine R)) := by
  have he : applyAt (𝟙 (affine R)) = specMap := funext (fun x => Category.comp_id (specMap x))
  rw [← he]
  exact continuous_applyAt _

/-- On affine schemes the natural topology is the pointwise
topology on algebra maps to ℂ. -/
def affineHomeo (R : Type) [CommRing R] [Algebra ℂ R] : Character R ≃ₜ Point (affine R) where
  toEquiv := affineEquiv
  continuous_toFun := continuous_spec
  continuous_invFun := by
    refine continuous_def.mpr (fun W hW => (open_iff _).mpr (fun A _ _ u => ?_))
    have he : algebraMapOf ∘ applyAt u = fun x => x.comp (algebraMapOf u) :=
      funext (fun x => spec_inj ((spec_recover _).trans (affine_apply u x)))
    change IsOpen ((algebraMapOf ∘ applyAt u) ⁻¹' W)
    rw [he]
    exact hW.preimage (AffineRings.continuous_pre _)

variable {X Y : Space} (f : X ⟶ Y) [IsOpenImmersion f.left]

theorem along_open : IsOpenMap (along f) := by
  intro W hW
  refine (open_iff _).mpr (fun A _ _ u => ?_)
  let J := {d : A // Inside u f d}
  let read (d : J) := applyAt (restrict u f d.val d.2) ∘ extend d.val
  have he : applyAt u ⁻¹' (along f '' W) = ⋃ d : J, Subtype.val '' ((read d) ⁻¹' W) := by
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨d,hd,hx⟩ := (range_iff u f _).mp ⟨z,h⟩
      have he : read ⟨d,hd⟩ ⟨x,hx⟩ = z := along_inj f ((restrict_at _ _ hd _).trans h.symm)
      exact ⟨⟨d,hd⟩,⟨x,hx⟩,show read ⟨d,hd⟩ ⟨x,hx⟩ ∈ W from he.symm ▸ hz,rfl⟩
    rintro ⟨d,y,hy,rfl⟩
    exact ⟨read d y,hy,restrict_at _ _ _ _⟩
  rw [he]
  exact isOpen_iUnion (fun d => (isOpen_window d.val).isOpenMap_subtype_val _
    (hW.preimage ((continuous_applyAt _).comp (continuous_extend _))))

theorem along_embedding : IsOpenEmbedding (along f) :=
  .of_continuous_injective_isOpenMap (continuous_along f) (along_inj f) (along_open f)

theorem chart_embedding (u : affine R ⟶ X) [IsOpenImmersion u.left] : IsOpenEmbedding (applyAt u) :=
  (along_embedding u).comp (affineHomeo R).isOpenEmbedding

theorem chart_image (u : affine R ⟶ X) [IsOpenImmersion u.left] :
    range (applyAt u) = {x | origin x ∈ range u.left} := by
  change range (along u ∘ (affineHomeo R)) = _
  rw [(affineHomeo R).surjective.range_comp]
  exact Set.ext (origin_mem u)
end SharpPeriods.Schemes
