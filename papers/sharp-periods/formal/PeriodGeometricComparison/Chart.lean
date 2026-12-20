module

public import PeriodGeometricComparison.Transport
public import PeriodGeometricDirect.Horizontal

@[expose] public section

/-!
# The realization on a chart identifies the original cycle and solution germs
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricComparison

open GeometricPeriods AlgebraicBundle RelativeBetti.Geometric
open scoped Schemes
variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)
  {K : Type} [CommRing K] [Algebra ℂ K] [Algebra.Smooth ℂ K] [Smooth (Schemes.affine K).hom]
  (j : Schemes.affine K ⟶ S) (h : Supports P.p P.i (range j.left))

def pull : Pair (Schemes.affine K) where
  X := Schemes.pull P.p j
  Y := Schemes.pull (P.i ≫ P.p) j
  p := Schemes.pr₂ P.p j
  i := Schemes.pullMap P.p j P.i
  degree := P.degree
  finite := GeometricDirect.finite P.p j
  compact := GeometricDirect.compact P.p j
  stable := (RelativeBetti.Local.invariant _ _ (h.restricted _ _ j Subset.rfl)).stable

def compatible : Compatible P (pull P j h) j where
  toCycle := GeometricStrata.lin P.p P.i P.degree j
  along γ _ _ q := (Schemes.base_travels P.p P.i P.degree j γ _ _).mp q

variable [IsDomain K] (B : GeometricDirect.Basis P.p P.i P.degree j) (g : GeometricDirect.GaussManin)

abbrev chartLink : GeometricDiagram.Link B.ring (pull P j h).degree (pull P j h).p (pull P j h).i
    (GeometricDiagram.spec K) univ := B.betti.change

def image : Image (pull P j h) := (chartLink P j h B).image B.deRham _ (g B.deRham).2

theorem arithmetic : GeometricPeriods.arithmetic (image P j h B g) :=
  (chartLink P j h B).arithmetic _ _ _ (g B.deRham).1

include g h B in
theorem near (D : Image P) [IsOpenImmersion j.left] (x : S.left) (hx : x ∈ range j.left) :
    AffineArithmetic.Near D.F x :=
  ArithmeticPullback.charted j ((compatible P j h).identifies D (image P j h B g)) (arithmetic P j h B g) x hx

end SharpPeriods.GeometricComparison
