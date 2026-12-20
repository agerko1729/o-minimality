module

public import PeriodRelativeBettiAtlas.Characters

@[expose] public section

/-!
# One smooth affine ring diagram for every finite-type closed pair over an affine base
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Hyperdescent.Pair

open scoped BigOperators

open CategoryTheory AlgebraicGeometry Schemes
open scoped Schemes AffineRings

namespace Atlas

def Claims : Prop :=
  ∀ (K : Type) [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K]
    {X Y : Space} [LocallyOfFiniteType X.hom] [CompactSpace X.left]
    (p : X ⟶ affine K) (i : Y ⟶ X) [IsClosedImmersion i.left] (N : ℕ),
    ∃ (C : Hypercover.Pair i N N) (A : Layout C p),
      (∀ j, Algebra.Smooth ℂ (A.rings.R j)) ∧
      ∀ (k : ℕ) (hk : k+2 ≤ N) (x : Character K),
        Resolves (A.rings.bundle.fiber x) (Base.part (i := i) p (specMap x)) (A.frame.targets x) k ∧
        ∀ z, A.linear hk x ((A.rings.bundle.fiber x).identify k z) = A.classes hk x z

theorem verified : Claims := by
  intro K _ _ _ X Y _ _ p i _ N
  let _ := Layout.baseFinite (K := K)
  obtain ⟨C⟩ := Hypercover.closed i N
  let A := standard C p
  exact ⟨C,A,fun j => A.smooth j,fun _ hk x => ⟨A.frame.resolves x hk,A.linear_apply hk x⟩⟩

end Atlas

end SharpPeriods.Hyperdescent.Pair
