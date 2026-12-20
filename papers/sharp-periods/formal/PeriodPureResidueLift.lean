module

public import PeriodPureResidueLift.Puncture

@[expose] public section

/-! # Local algebraic realization of a single residue -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureResidueLift
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PureTangent PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

variable {x:Point X} {a b:Values X} {c r:ℂ}

structure Claims :Prop where
  finite : ∀{R:Type}[CommRing R][Algebra ℂ R][Algebra P R][IsScalarTower ℂ P R]
    {J:Type}[Fintype J](_b:Module.Basis J P R)(a:ℂ),(fiber R a).Finite
  lift : ∀{X:Schemes.Space}[T1Space (Point X)]{R:Type}[CommRing R][Algebra ℂ R]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R⟶X)[IsOpenImmersion u.left]{x:Point X},x∈O u→
    ∀(q:R),get u q x=0→(zeros u q).Finite→ ∃p,Supports A u (log A h u p q) (point x)
  unique : ∀{X:Schemes.Space}(A:Atlas (SpaceOf X))(b:Values X)(x:Point X)(c d:ℂ),
    Has A b x c →Has A b x d →c=d

theorem verified :Claims where
  finite:=@finite
  lift A h u _ _ k q e f:=one_point A h u k q e f
  unique _ _ _ _ _ h p:=h.unique p

end SharpPeriods.PureResidueLift
