module

public import PeriodPureTangent.Restriction

@[expose] public section

/-! # Differentials of algebraic functions on the complex points -/

noncomputable section
open CategoryTheory Function Set Filter AlgebraicGeometry
open scoped Topology Classical
namespace SharpPeriods.PureTangent
open PureCharts (SpaceOf Algebraic)
open PureDisk (Atlas)
open PureLogarithm Schemes
open scoped AffineRings Schemes
variable {X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]

attribute [local instance] AlgebraicBundleRelative.scalar
variable {x:Point X}

structure Claims : Prop where
  regular : ∀{X:Schemes.Space}{R:Type}[CommRing R][Algebra ℂ R](A:Atlas (SpaceOf X))(h:Algebraic A)
    (u:affine R⟶X)[IsOpenImmersion u.left] {x:Point X},x∈O u→ ∀(a:R)(η:F R),
    Regular A x (get u a) ∧ form A h u (d a) x=D A x (get u a) ∧
      form A h u (a • η) x=get u a x*form A h u η x ∧ AnalyticAt ℂ (density A (form A h u η) x) (center A x)
  restriction : ∀{X:Schemes.Space} {R S:Type}[CommRing R][Algebra ℂ R][CommRing S][Algebra ℂ S]
    (A:Atlas (SpaceOf X))(h:Algebraic A)(u:affine R ⟶ X) [IsOpenImmersion u.left]
    (v:affine S⟶X)[IsOpenImmersion v.left](f:R→ₐ[ℂ]S),specMap f ≫ u=v →
    ∀(η:F R)(x:Point X),x∈O v→form A h v (DeRham.pull f 1 η) x=form A h u η x

theorem verified :Claims where
  regular A h u _ _ t a η:=⟨regular A h u t a,evaluationD A h u a t,scalar A h u a η t,analytic A h u η t⟩
  restriction A h u _ v _ f e η _ t:=natural A h u v f e η t

end SharpPeriods.PureTangent
