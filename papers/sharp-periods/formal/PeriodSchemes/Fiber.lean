module

public import PeriodSchemes.Closed

@[expose] public section

/-!
# Complex points of the scheme-theoretic fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open CategoryTheory.Limits

variable {X Y : Space} (p : X ⟶ Y) (s : Point Y)

/-- The scheme-theoretic fiber is the categorical pullback. -/
abbrev fiber : Space := Over.mk (pullback.snd p.left s.left)

def inclusion : fiber p s ⟶ X := Over.homMk (pullback.fst p.left s.left) (by
  change _ ≫ X.hom = pullback.snd p.left s.left
  rw [← p.w,← Category.assoc,pullback.condition,Category.assoc,to_base]
  exact Category.comp_id _)

instance [IsClosedImmersion s.left] : IsClosedImmersion (inclusion p s).left :=
  inferInstanceAs (IsClosedImmersion (pullback.fst p.left s.left))

theorem fiber_range : range (along (inclusion p s)) = {x | along p x = s} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    apply Over.OverMorphism.ext
    change (y.left ≫ pullback.fst p.left s.left) ≫ p.left = s.left
    have he : y.left ≫ pullback.snd p.left s.left = 𝟙 Ground := to_base y
    rw [Category.assoc,pullback.condition,← Category.assoc,he]
    exact Category.id_comp _
  intro hx
  have he : x.left ≫ p.left = 𝟙 Ground ≫ s.left := by
    rw [Category.id_comp]
    exact congrArg (fun q : Point Y => q.left) hx
  let z := pullback.lift x.left (𝟙 Ground) he
  let y : Point (fiber p s) := Over.homMk z
    ((pullback.lift_snd _ _ _).trans (Spec.map_id _).symm)
  exact ⟨y,Over.OverMorphism.ext (pullback.lift_fst _ _ _)⟩

def fiberHomeo [IsClosedImmersion s.left] : Point (fiber p s) ≃ₜ {x : Point X // along p x = s} :=
  (closed_embedding (inclusion p s)).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (fiber_range p s))

instance {K : Type} [CommRing K] [Algebra ℂ K] (s : Point (affine K)) : IsClosedImmersion s.left := by
  rw [← spec_recover s,spec_left]
  exact IsClosedImmersion.spec_of_surjective _ (fun x => ⟨algebraMap ℂ K x,(algebraMapOf s).commutes x⟩)
end SharpPeriods.Schemes
