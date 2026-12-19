module

public import PeriodSchemePeriods.Period
public import PeriodAlgebraicPairs.GraphBound

@[expose] public section

/-!
# Size of the affine equations and the representative
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport

namespace Regions

variable {X Y : Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X} (A : Regions C f)
  {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
  (p : X ⟶ affine K)
  (E : AffineRings.Layout (A.covering p).cochains) {k : ℕ} (z : A.Cohomology p k)

def restricted := (Embeddings.generators (A.covering p)).π.induced k z

def template := E.presentation (A.covering p).constant (A.covering p).cancel (A.restricted p z)

theorem agrees : A.pairing p E z = (A.atlas p E univ).pairing (A.restricted p z) :=
  (Homotopy.restriction (A.atlas p E univ) z).symm

/-- Only the equations, maps, cocycle and coordinate tests
enter the bound. No transported class or branch relation
occurs in it. -/
def size := ((A.template p E z).bounds (E.semialgebraic (A.covering p).constant)).choose

omit [Algebra.FiniteType ℂ K] in
theorem adequate {N : ℕ} (h : A.size p E z ≤ N) : (A.template p E z).Bounded N :=
  ((A.template p E z).bounds (E.semialgebraic (A.covering p).constant)).choose_spec _ h

end Regions
end SharpPeriods.Schemes
