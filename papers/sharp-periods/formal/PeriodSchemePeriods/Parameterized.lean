module

public import PeriodSchemePeriods.Input

@[expose] public section

/-!
# Parametric intrinsic periods and their sharp estimate
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Schemes

open Set CategoryTheory AlgebraicGeometry
open scoped Classical

open Cycles.Transport SharpLN.LN SharpLN.SmoothSA Boxes

variable {X Y : Space} {m : ℕ} {C : Cover X m} {f : Y ⟶ X}
  {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.FiniteType ℂ K] [Nontrivial K]
  (p : X ⟶ affine K) (A : Regions C f) (E : AffineRings.Layout (A.covering p).cochains)
  {k : ℕ} (z : A.Cohomology p k) (b l r : ℕ)

/-- Parameter-and-slot incidence, allowing quantified real
semialgebraic tests. Every slot used comes from an actual
complex point of the base. -/
structure Parameterized where
  Label : Type
  label : RealSpace (b+E.base.dim) → Label
  domain : Set (RealSpace (b+E.base.dim))
  tests : Finset (Pol (b+E.base.dim+r))
  cuts : CutDomain tests domain label
  used : ∀ y ∈ domain, ∃ s : Point (affine K), atSlot s E.base = suffix y
  output : Fin l → ℂ →L[ℝ] ℝ
  coordinates : l ≤ 2
  scalar : RealSpace (b+E.base.dim) → ℂ
  continued : (A.pairing p E z).Continuation domain label scalar

namespace Parameterized

variable {p A E z b l r} (P : Parameterized p A E z b l r)

def graph := AlgebraicPairs.graph P.domain P.scalar P.output

def budget (_ : Parameterized p A E z b l r) : ℕ := max (b+E.base.dim+2) (A.size p E z)

def branch : Cycles.Branch b E.base.dim l P.budget r where
  dimension := le_max_left _ _
  coordinates := P.coordinates
  Label := P.Label
  label := P.label
  domain := P.domain
  tests := P.tests
  cuts := P.cuts
  slots := ∅
  subdivision := ⟨by simp,by simp⟩
  Space := Point X
  pairing := A.pairing p E z
  out := P.output
  scalar := P.scalar
  continued := P.continued

theorem graph_eq : P.branch.graph = P.graph := rfl

theorem given : AlgebraicPairs.Given P.branch :=
  AlgebraicPairs.Covering.Atlas.given (A.restricted p z) (A.atlas p E univ)
    (A.agrees p E z) (fun _ _ => mem_univ _) (A.adequate p E z (le_max_right _ _))

theorem estimate : P.branch.Price (Counts.upper 582 P.budget) ∧
    ∀ L, Converse.Integrals L → Converse.Def L P.graph :=
  ⟨P.given.price,fun L hL => ((A.bounded p E z).choose_spec b l r P.Label P.domain P.label P.tests P.scalar P.output
    P.coordinates P.cuts (fun _ _ => mem_univ _) P.continued).2 L hL⟩

end Parameterized
end SharpPeriods.Schemes
