module

public import PeriodRelativeBettiLocal
public import PeriodAlgebraicBundleFree

@[expose] public section

/-!
# Smooth realizations of the relative derived image of an algebraic pair
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical Topology AlgebraicGeometry

namespace SharpPeriods.GeometricPeriods

open AlgebraicBundle
open scoped Schemes

/-- A family on a smooth stratum. The total space and the closed
marking need not be smooth or reduced. -/
structure Pair (S : Schemes.Space) [Smooth S.hom] where
  X : Schemes.Space
  Y : Schemes.Space
  [finite : LocallyOfFiniteType X.hom]
  [compact : CompactSpace X.left]
  p : X ⟶ S
  i : Y ⟶ X
  [closed : IsClosedImmersion i.left]
  degree : ℕ
  stable : RelativeBetti.Local.Stable (RelativeBetti.family p i)

attribute [instance] Pair.finite Pair.compact Pair.closed

variable {S : Schemes.Space} [Smooth S.hom] (P : Pair S)

namespace Pair
abbrev space := RelativeBetti.family P.p P.i
abbrev cohom := RelativeBetti.Image.cohomology P.p P.i P.degree
abbrev cycles (x : Schemes.Point S) := Schemes.betti P.p P.i x P.degree
abbrev germs := (P.space.rule P.degree).atPoint
def lattice : Hodge.LatticeSystem P.germs :=
  RelativeBetti.Local.integralSystem P.p P.i P.degree P.stable

/-- Equality in relative homology over the actual pulled-back path. -/
def Travels {x y : Schemes.Point S} (γ : Path x y) (a : P.cycles x) (b : P.cycles y) :=
  Variation.Paths.includeClass P.p P.i P.degree γ 0 γ.source a =
    Variation.Paths.includeClass P.p P.i P.degree γ 1 γ.target b

end Pair

/-- A smooth de Rham realization. The comparison is an isomorphism
in the derived category with the shifted cohomology sheaf of the
relative direct image. Horizontal germs and the fiber pairing are
recovered from it. -/
structure Image where
  M : S.left.Modules
  [free : SheafOfModules.IsLocallyFree M]
  [finite : SheafOfModules.IsFiniteType M]
  F : Connection M
  shift : ℤ
  comparison : AnalyticDR.Realizes F P.cohom shift

attribute [instance] Image.free Image.finite

namespace Image

def coherent {M : S.left.Modules} [SheafOfModules.IsFinitePresentation M]
    (F : Connection M) (d : ℤ)
    (e : letI := AlgebraicBundleFree.coherent F
         letI := AlgebraicBundleFree.finite_type M
         AnalyticDR.Realizes F P.cohom d) : Image P :=
  letI := AlgebraicBundleFree.coherent F
  letI := AlgebraicBundleFree.finite_type M
  ⟨M,F,d,e⟩

variable {P} (D : Image P)

def identify : HodgeComparison.Comparison P.germs D.F :=
  RelativeBetti.Local.fromImage P.p P.i P.degree P.stable D.F D.comparison

def dual (x : Schemes.Point S) : P.cycles x ≃ₗ[ℂ] AlgebraicBundle.Dual D.M x :=
  RelativeBetti.Local.dual P.p P.i P.degree P.stable D.F D.comparison x

def period {U : S.left.Opens} (a : Γ(D.M,U)) (x : Schemes.Point S) (b : P.cycles x) : ℂ :=
  D.identify.sectionClass a x b

theorem eval {U : S.left.Opens} (a : Γ(D.M,U)) (x : Schemes.Point S) (b : P.cycles x) :
    (D.dual x b).eval a = D.period a x b :=
  RelativeBetti.Local.evaluation P.p P.i P.degree P.stable D.F D.comparison a x b

end Image

end SharpPeriods.GeometricPeriods
