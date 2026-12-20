module

public import PeriodDiagramStack.Chain
public import PeriodDiagramStack.Fiber
public import PeriodRelativeBettiStack.Classes

@[expose] public section

/-!
# All relative period pairings agree under the augmented equivalence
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

abbrev Computes := Stack.Computes (S.bundle.fiber x) (A.rings.bundle.fiber x) (fun j => A.augment j x) k

include ha hb in
theorem evaluation (z : (A.rings.bundle.fiber x).Total) (h : Tame A.rings F x z) :
    a.total k z = b.total k (Stack.project _ _ (fun j => A.augment j x) z) := by
  let y := Stack.project (S.bundle.fiber x) (A.rings.bundle.fiber x) (fun j => A.augment j x) z
  change ∑ n ∈ Finset.range (k+1), ∑ i, a n i (z n i) = ∑ n ∈ Finset.range (k+1), ∑ i, b n i (y n i)
  apply Finset.sum_congr rfl
  intro n _
  refine Eq.trans ?_ (Stack.project_eval _ _ (fun j => A.augment j x) z n (b n)).symm
  exact Finset.sum_congr rfl fun j _ => A.chain_value E F x k v hb ha j n _ (h n j)

theorem period_eq (p : A.Computes x k) (w : S.H k) (u : Cycle A.rings k x) :
    period A.rings F x k (A.cohomology k w) u = period S E x k w (p.equiv u) := by
  have : ∀i, Algebra.FiniteType ℂ (A.rings.R i) := fun _ => inferInstance
  obtain ⟨z,rfl,hz⟩ := representative A.rings F x k u
  obtain ⟨v,hv⟩ := S.rel.onto w.val
  obtain ⟨b,hb⟩ := extract S E x k v
  obtain ⟨a,ha⟩ := extract A.rings F x k (A.chain.z v)
  rw [Stack.Computes.classOf]
  change AlgebraicBundlePeriod.functional A.rings F x k (A.chain.h w.val) _ =
    AlgebraicBundlePeriod.functional S E x k w.val _
  rw [← hv,A.chain.cls,ha.1,hb.1]
  exact A.evaluation E F x k v hb ha z.val hz

end Layout

end SharpPeriods.DiagramStack
