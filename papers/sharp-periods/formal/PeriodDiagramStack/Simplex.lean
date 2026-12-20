module

public import PeriodDiagramStack.Absolute

@[expose] public section

/-!
# The integral on a simplex commutes with the augmented algebra maps
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.DiagramStack

open Schemes
open scoped Schemes
variable {G : Diagram.Shape}
open AlgebraicBundleDiagram DiagramCover Hyperdescent Hyperdescent.Stack
variable {K : Type} [CommRing K] [Algebra ℂ K] (S : Rings K G)
  [∀ i, Algebra.FiniteType ℂ (S.R i)]
variable {N : ℕ} (M : Resolution S N)

namespace Layout
variable {S M} (A : Layout S M)

open AlgebraicBundleRelative AlgebraicBundleSheet AlgebraicBundlePeriod
open AlgebraicBundleTruncation.Diagram (reduction node send)
open scoped AffineRings
open Cycles.Chains AlgebraicBundleTransport
variable (E : S.Presentation) (F : A.rings.Presentation) (x : Pt K)
  (j : (shape G N).Node) (n : ℕ) (σ : Simp ((A.rings.bundle.fiber x).X j) n)
  (h : regular A.rings F x (i := j) σ)

theorem on_simplex (v : S.rel.E) :
    integrate A.rings F x (A.lift v) j n ⟨asSimplex A.rings x σ,h⟩ =
      if index j = 0 then integrate S E x v (base j) n
        ⟨asSimplex S x ((A.augment j x).comp σ),A.regular_map E F x j n σ h⟩ else 0 := by
  obtain ⟨u,rfl⟩ := AlgebraicBundleTruncation.Diagram.onto S v
  rw [← A.reduced,agrees,agrees,AlgebraicBundleTruncation.Diagram.entry,AlgebraicBundleTruncation.Diagram.entry,absolute]
  split
  · exact AlgebraicBundleCompare.natural (E (base j)) _ (F j) _ ((A.origin j).restrictScalars ℂ)
      (u (base j) n) ⟨_,A.regular_map E F x j n σ h⟩ ⟨_,h⟩ (fun _ => rfl)
  rw [map_zero]
  rfl

end Layout

end SharpPeriods.DiagramStack
