module

public import PeriodGeometricIntegrals.Atom

@[expose] public section

/-!
# Equality of the two integrals on a tame total chain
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
variable {x : Pt K} {D : Rings ℂ G} (g : AlgebraicBundleBase.Morphism x B D.abs)
  (F : D.Presentation) (i : G.Node) (n : ℕ)

variable (w : B.rel.Z)
abbrev ambient := ((realization B S E).forms (code B w)).ambient

theorem read_chain (z : D.space.Total) (h : GeometricEvaluation.Tame D F z) :
    ((ambient B S E w).cochain (S.store x)).total k ((project B S E g).lift z) =
      (GeometricEvaluation.integrals D F (g.rel.f w.val)).total k z := by
  change ∑ m ∈ Finset.range (k+1), ∑ j, (ambient B S E w).cochain (S.store x) m j
    (mapping ((project B S E g).map j) m (z m j)) =
    ∑ m ∈ Finset.range (k+1), ∑ j, GeometricEvaluation.integrals D F (g.rel.f w.val) m j (z m j)
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← sum_atoms (z m j),map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  let ρ : AlgebraicBundleCompare.simplex (F j) univ m := ⟨σ,h m j hσ⟩
  rw [map_smul,map_smul,map_smul,mapping_atom]
  exact congrArg (_ • ·) ((read_form B S E g F j m w ρ).trans
    (GeometricEvaluation.integrals_atom D F (g.rel.f w.val) m j ρ).symm)

end SharpPeriods.GeometricIntegrals
