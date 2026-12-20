module

public import PeriodGeometricIntegrals.Travel
public import PeriodGeometricIntegrals.Tame
public import PeriodGeometricIntegrals.Presentation

@[expose] public section

/-!
# Mapping tame total cycles into the affine coordinates of the diagram
-/

noncomputable section

open Set Function Filter
open scoped Classical Topology

namespace SharpPeriods.GeometricIntegrals

open AlgebraicBundleDiagram AlgebraicBundleSheet
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape} (B : Rings K G)
variable (S : Emb K) (E : B.Presentation) (k : ℕ)

open Cycles Cycles.Chains
variable {x : Pt K} {D : Rings ℂ G} (g : AlgebraicBundleBase.Morphism x B D)
  (F : D.Presentation) (i : G.Node) (n : ℕ)

abbrev project := (fiber B S E x).comp g.place

theorem project_tame (σ : AlgebraicBundleCompare.simplex (F i) univ n) :
    ((project B S E g).map i).comp σ.val ∈ tame ((layout B S E).coords.place (S.store x) i) n :=
  SmoothDescent.tame_forward (E i) (F i) (g.map i) σ.prop.2

theorem mapped_tame (z : D.space.Total) (h : GeometricEvaluation.Tame D F z) :
    ∀ m j, (project B S E g).lift z m j ∈ supports (tame ((layout B S E).coords.place (S.store x) j) m) := by
  intro m j
  change mapping _ m (z m j) ∈ _
  rw [← sum_atoms (z m j),map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [map_smul,mapping_atom]
  exact Submodule.smul_mem _ _ (supported_atom (project_tame B S E g F j m ⟨σ,h m j hσ⟩))

end SharpPeriods.GeometricIntegrals
