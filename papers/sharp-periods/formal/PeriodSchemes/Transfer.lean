module

public import PeriodSchemes.Render
public import PeriodCech.Realization

@[expose] public section

/-!
# The intersection diagram acts on the original scheme of complex points
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

namespace Frame

variable {X Y : Space} {m : ℕ} {C : Cover X m} (E : Frame C)
  {K : Type} [CommRing K] [Algebra ℂ K] (p : X ⟶ affine K) (B : AffineRings.Affine K)
  (f : Y ⟶ X) [IsClosedImmersion f.left] (U : Set B.Ambient)

theorem chart_range (i : Fin m) (x : (E.data p B f).Space) :
    x ∈ range ((E.data p B f).point i) ↔ E.homeo p B f x ∈ range (C.chart i).map := by
  rw [← E.image p B f]
  constructor
  · rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩
  rintro ⟨y,hy⟩
  exact ⟨y,(E.homeo p B f).injective hy⟩

theorem locus (s : B.Ambient) (i : Cech.Index m) (x : (E.data p B f).Space) :
    x ∈ ((E.data p B f).family U).locus i s ↔ E.homeo p B f x ∈ (family p B f C U).locus i s := by
  have hv (a : Cech.Vertex m) :
      x ∈ ((E.data p B f).family U).vertex s a ↔ E.homeo p B f x ∈ (family p B f C U).vertex s a := by
    refine Fin.cases ?_ (fun j => ?_) a
    · exact E.boundary p B f _
    exact E.chart_range p B f _ _
  exact and_congr (congrArg (· = s) (E.projection p B f x)).to_iff
    (forall_congr' (fun a => imp_congr_right (fun _ => hv a)))

abbrev diagram := ((E.data p B f).family U).diagram

/-- Transfer from regular chart changes to the original scheme.
The total embeddings also identify transport along arbitrary paths. -/
def placement : (family p B f C U).Placement (E.diagram p B f U) := by
  let e := E.homeo p B f
  let P := ((E.data p B f).family U).placement
  refine { map := fun i => ⟨e ∘ (P.map i),e.continuous.comp (P.map i).continuous⟩
           embedding := fun i => e.isEmbedding.comp (P.embedding i)
           image := ?_
           comm := fun s hs i j a x => congrArg e (P.comm s hs i j a x) }
  intro s hs i
  change (e ∘ (P.map i)) '' _ = _
  rw [image_comp,P.image _ hs]
  ext x
  obtain ⟨z,rfl⟩ := e.surjective x
  rw [e.injective.mem_set_image]
  exact E.locus p B f U _ _ _

end Frame
end SharpPeriods.Schemes
