module

public import PeriodGeometricIntegrals.Tame
public import PeriodAlgebraicBundleOrigin.Basic

@[expose] public section

/-!
# Tame representatives of classes in a fiber of the original algebraic diagram
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramStack

open AlgebraicBundleDiagram AlgebraicBundleSheet AlgebraicBundleBase
open Diagram.System Cycles.Chains
open scoped AffineRings
variable {K : Type} [CommRing K] [Algebra ℂ K] {G : Diagram.Shape}
  (S : Rings K G) (E : S.Presentation) (x : Pt K) (k : ℕ)

open AlgebraicBundleTransport

def Tame (z : (S.bundle.fiber x).Total) : Prop :=
  ∀ n i, z n i ∈ supports {σ | ((Inside.fiber S x).map i).comp σ ∈ ((Inside.tame S E {x}).sets i).pick n}

variable {D : Rings ℂ G} (F : D.Presentation) (p : AlgebraicBundleBase.Morphism x S D)

theorem placed (z : D.space.Total) (h : GeometricEvaluation.Tame D F z) :
    Tame S E x (p.place.lift z) := by
  intro n i
  change mapping _ _ (z n i) ∈ _
  rw [← sum_atoms (z n i),map_sum]
  refine Submodule.sum_mem _ fun σ hσ => ?_
  rw [map_smul,mapping_atom]
  apply Submodule.smul_mem
  apply supported_atom
  exact ⟨fun t => (p.place.map i (σ t)).prop, SmoothDescent.tame_forward (E i) (F i) (p.map i) (h n i hσ).2⟩

include F in
theorem ready (hp : p.Cartesian) (b : (S.bundle.fiber x).Betti k) :
    ∃ z : (S.bundle.fiber x).cycles k, (S.bundle.fiber x).classOf k z = b ∧ Tame S E x z.val := by
  obtain ⟨a,rfl⟩ := (hp.place.betti k).2 b
  obtain ⟨t,rfl,ht⟩ := GeometricIntegrals.representative D F k a
  exact ⟨p.place.cycleMap k t,rfl,placed S E x F p t.val ht⟩

end SharpPeriods.DiagramStack
