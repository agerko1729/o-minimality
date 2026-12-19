module

public import PeriodSchemes.Intersection
public import PeriodSchemes.Closed

@[expose] public section

/-!
# Affine charts of the relative subscheme and their lifting property
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open scoped AffineRings
open Topology

variable {X Y : Space} (f : Y ⟶ X)

/-- An affine intersection, either in the total scheme or its
relative closed subscheme. The lifting property distinguishes
containment of schemes from containment of their point sets. -/
structure Region (W : X.left.Opens) (relative : Prop) where
  ring : CommRingCat
  [algebra : Algebra ℂ ring]
  [finiteType : Algebra.FiniteType ℂ ring]
  into : affine ring ⟶ X
  [mono : Mono into.left]
  embedding : IsEmbedding (applyAt into)
  image : range (applyAt into) = {x | origin x ∈ W ∧ (relative → x ∈ range (along f))}
  inside : range into.left ⊆ W
  factors : relative → ∃ v, v ≫ f = into
  universal : ∀ (S : Space) (v : S ⟶ X), range v.left ⊆ W →
    (relative → ∃ g, g ≫ f = v) → ∃ g, g ≫ into = v

attribute [instance] Region.algebra Region.finiteType Region.mono

namespace Region

variable [LocallyOfFiniteType X.hom] {W : X.left.Opens} (hW : IsAffineOpen W) {r : Prop}

def plain (hr : ¬ r) : Region f W r := by
  let C := Chart.fromOpen W hW
  have hc := Chart.support_open_eq W hW
  refine {
    ring := C.ring,into := C.enter,embedding := C.embedding.isEmbedding,
    image := ?_,inside := hc.subset,factors := fun h => (hr h).elim,universal := fun S v hv _ => ?_ }
  · rw [chart_image,show range C.enter.left = W from hc]
    ext x
    simp [hr]
  exact ⟨_,lift_fac C.enter v (hv.trans hc.superset)⟩

variable [IsClosedImmersion f.left]

def marked (hr : r) : Region f W r := by
  have _ : LocallyOfFiniteType Y.hom := f.w ▸ inferInstanceAs (LocallyOfFiniteType (f.left ≫ X.hom))
  let C := Chart.fromOpen (f.left ⁻¹ᵁ W) (hW.preimage f.left)
  have hc : range C.enter.left = f.left ⁻¹' W := Chart.support_open_eq _ _
  have hm : Mono (C.enter ≫ f).left := inferInstanceAs (Mono (C.enter.left ≫ f.left))
  have he : applyAt (C.enter ≫ f) = along f ∘ applyAt C.enter := funext (fun x => (Category.assoc _ _ _).symm)
  refine {
    ring := C.ring,into := C.enter ≫ f,mono := hm,
    embedding := ?_,image := ?_,inside := ?_,factors := fun _ => ⟨C.enter,rfl⟩,universal := ?_ }
  · rw [he]; exact (closed_embedding f).isEmbedding.comp C.embedding.isEmbedding
  · rw [he,range_comp,chart_image,hc]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨hy,fun _ => ⟨y,rfl⟩⟩
    rintro ⟨hx,hf⟩
    obtain ⟨y,rfl⟩ := hf hr
    exact ⟨y,hx,rfl⟩
  · rintro _ ⟨x,rfl⟩
    exact hc.subset (mem_range_self x)
  intro S v hv h
  obtain ⟨g,rfl⟩ := h hr
  have hu : range g.left ⊆ range C.enter.left := by
    rw [hc]
    rintro _ ⟨x,rfl⟩
    exact hv ⟨x,rfl⟩
  exact ⟨lift C.enter g hu,by rw [← Category.assoc,lift_fac]⟩

def create (relative : Prop) : Region f W relative :=
  if h : relative then marked f hW h else plain f hW h

end Region
end SharpPeriods.Schemes
