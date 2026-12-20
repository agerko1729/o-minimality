module

public import PeriodSmoothCover.Theorem
public import PeriodHypercover.Spaces
public import PeriodSchemes.Intersection

@[expose] public section

/-!
# Compact lifting on a target chart
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent

open scoped BigOperators

open Set Filter Topology CategoryTheory AlgebraicGeometry
open scoped AffineRings Schemes
open Schemes Hypercover

theorem homeolifts {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (g : M ≃ₜ N) : Lifts g :=
  Lifts.section_ g.symm g.symm.continuous g.apply_symm_apply

variable {X Y T : Space} (p : X ⟶ Y) (h : Lifts (along p)) (u : T ⟶ Y)

include h in
theorem pullLifts : Lifts (along (pr₂ p u)) := by
  intro x b hx
  obtain ⟨φ,z,a,hφ,hz,ha,he⟩ := h _ _ (((continuous_along u).tendsto b).comp hx)
  let H := pullHomeo p u
  let w (i) : matching p u := ⟨(z i,x (φ i)),he i⟩
  let v : matching p u := ⟨(a,b),ha⟩
  have ht : Tendsto w atTop (𝓝 v) := tendsto_subtype_rng.mpr (hz.prodMk_nhds (hx.comp hφ.tendsto_atTop))
  have hr (t : matching p u) : along (pr₂ p u) (H.symm t) = t.val.2 :=
    congrArg (fun z => z.val.2) (H.apply_symm_apply t)
  exact ⟨φ,H.symm ∘ w,H.symm v,hφ,(H.symm.continuous.tendsto _).comp ht,hr v,fun j => hr _⟩

def whole (X : Space) [IsAffine X.left] : Chart X := Chart.fromOpen ⊤ (isAffineOpen_top X.left)

theorem whole_lifts (X : Space) [IsAffine X.left] : Lifts (along (whole X).enter) := by
  let C := whole X
  have he : C.support = univ := Chart.support_open_eq ⊤ (isAffineOpen_top X.left)
  have h : Function.Surjective C.map := range_eq_univ.mp (by rw [C.image,he,preimage_univ])
  let v := C.embedding.isEmbedding.toHomeomorphOfSurjective h
  exact Lifts.of_comp (f := specMap (R := ℂ) (S := C.ring)) (g := along C.enter)
    (homeolifts v) continuous_spec

variable [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  [LocallyOfFiniteType Y.hom] [CompactSpace Y.left] (C : Chart Y)

include h in
theorem affineLifts : ∃ (U : Space) (_ : LocallyOfFiniteType U.hom) (D : Chart U)
    (g : affine D.ring ⟶ X) (v : affine D.ring ⟶ affine C.ring),
    g ≫ p = v ≫ C.enter ∧ Lifts (along v) := by
  have : LocallyOfFiniteType (affine C.ring).hom := by rw [← C.enter.w]; infer_instance
  let V := FiniteSpace.fiber (X := ⟨X⟩) (Y := ⟨affine C.ring⟩) (Z := ⟨Y⟩) p C.enter
  obtain ⟨W⟩ := SmoothCover.scheme V.obj
  let D := whole W.Y
  let g : affine D.ring ⟶ pull p C.enter := D.enter ≫ W.map
  have hg : Lifts (along g) := by
    change Lifts (along (D.enter ≫ W.map))
    rw [along_comp]
    exact W.lifts.comp (whole_lifts _)
  refine ⟨W.Y,inferInstance,D,g ≫ pr₁ p C.enter,g ≫ pr₂ p C.enter,?_,?_⟩
  · rw [Category.assoc g,Category.assoc g,square]
  rw [along_comp]
  exact (pullLifts p h C.enter).comp hg

end SharpPeriods.Hyperdescent
