module

public import PeriodPurePrincipal.Lift

@[expose] public section

/-! # Principal parts of algebraic differentials on projected curves -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PurePrincipal
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PureResidueLift PureTangent PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar
variable {B:Type}[CommRing B][Algebra ℂ B] {f:R→ₐ[ℂ]B} {g:S→ₐ[ℂ]B}
    (D:PureDuo.Two X f g) {x:Point X}

structure Claims : Prop where
  principal : ∀ {X:Schemes.Space}[T1Space (Point X)]{R S B:Type}[CommRing R][Algebra ℂ R]
    [CommRing S][Algebra ℂ S][CommRing B][Algebra ℂ B] {f:R→ₐ[ℂ]B}{g:S→ₐ[ℂ]B}
    (D:PureDuo.Two X f g)(A:Atlas (SpaceOf X))(h:Algebraic A)(a:R)(b:S), Model D a b→
    ∀x:Point X,∃η,Lifts A h D (point x) η
  difference : ∀ {X:Schemes.Space}[T1Space (Point X)] {R S B:Type}[CommRing R][Algebra ℂ R]
    [CommRing S][Algebra ℂ S][CommRing B][Algebra ℂ B] {f:R→ₐ[ℂ]B}{g:S→ₐ[ℂ]B}
    (D:PureDuo.Two X f g)(A:Atlas (SpaceOf X))(h:Algebraic A)(s:Fraction D.l)(t:Fraction D.r)(η:F B),
    Agrees D s t η →∀x∈O D.o,∀ᶠy in 𝓝 x,y≠x→s.values A h y-t.values A h y=form A h D.o η y

theorem verified :Claims where
  principal _ A h _ _ m x:=principal A h m x
  difference _ A h _ _ _ k _ l:=k.near A h l

end SharpPeriods.PurePrincipal
