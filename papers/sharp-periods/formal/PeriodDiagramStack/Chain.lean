module

public import PeriodDiagramStack.Simplex

@[expose] public section

/-!
# The fiber pairing on each summand of the resolved diagram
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
  [Algebra.FiniteType ℂ K] (k : ℕ) (v : S.rel.Z)
  {b : (S.bundle.fiber x).Cochain} {a : (A.rings.bundle.fiber x).Cochain}
  (hb : Extracts S E x k v b) (ha : Extracts A.rings F x k (A.chain.z v) a)

variable (j : (shape G N).Node) (n : ℕ)
include ha hb

theorem atom_value (σ : Simp ((A.rings.bundle.fiber x).X j) n) (h : regular A.rings F x σ) :
    a n j (atom σ) = if index j = 0 then b n (base j) (atom ((A.augment j x).comp σ)) else 0 := by
  refine (ha.2 n j σ h).trans ((A.on_simplex E F x j n σ h v.val).trans ?_)
  rw [hb.2 n _ _ (A.regular_map E F x j n σ h)]

theorem chain_value (z : Chain ((A.rings.bundle.fiber x).X j) n)
    (h : z ∈ supports {σ | regular A.rings F x σ}) :
    a n j z = if index j = 0 then b n (base j) (mapping (A.augment j x) n z) else 0 := by
  rw [← sum_atoms z,map_sum,map_sum,map_sum]
  split <;> rename_i he
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [map_smul,map_smul,map_smul,mapping_atom,A.atom_value E F x k v hb ha j n σ (h hσ),ite_eq_left he]
  refine Finset.sum_eq_zero fun σ hσ => ?_
  rw [map_smul,A.atom_value E F x k v hb ha j n σ (h hσ),ite_eq_right he,smul_zero]

end Layout

end SharpPeriods.DiagramStack
