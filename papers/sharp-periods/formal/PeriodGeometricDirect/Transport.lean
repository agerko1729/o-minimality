module

public import PeriodRelativeBettiTravel.Layout
public import PeriodGeometricDiagram.Change

@[expose] public section

/-!
# One hypercover gives the ordinary transport in every degree up to a prescribed bound
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricDirect

open AlgebraicBundleDiagram AlgebraicBundleSheet GeometricDiagram
open scoped AffineRings Schemes
open Hyperdescent.Pair
attribute [local instance] Hyperdescent.Pair.Layout.baseFinite
variable {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [IsDomain K]
  {X Y : Schemes.Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
  (p : X ⟶ Schemes.affine K) (i : Y ⟶ X) [IsClosedImmersion i.left] (k : ℕ)

abbrev active (a : K) : Set (Pt K) := {u | u a ≠ 0}

theorem transport {N : ℕ} (C : Hypercover.Pair i N N) (D : Layout C p) :
    ∃ a : K, a ≠ 0 ∧ ∀ k (hk : k+2 ≤ N),
      ∃ L : Link D.rings k p i (spec K) (active a), L.homology = D.linear hk := by
  obtain ⟨a,ha,H⟩ := D.generic
  refine ⟨a,ha,fun k hk => ⟨⟨D.linear hk,?_⟩,rfl⟩⟩
  intro x y γ h b c
  obtain ⟨v,rfl⟩ := ((D.rings.bundle.fiber x).identify k).surjective b
  obtain ⟨w,rfl⟩ := ((D.rings.bundle.fiber y).identify k).surjective c
  unfold Travel
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have he := H k hk x y γ h v w
  rw [← D.linear_apply hk x v,← D.linear_apply hk y w] at he
  exact he

end SharpPeriods.GeometricDirect
