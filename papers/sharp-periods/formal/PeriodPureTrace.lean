module

public import PeriodPureTrace.Transition

@[expose] public section

/-! # Naturality of the trace formula for differentials of finite free algebras -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureTrace
open Matrix
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar
variable (d:Derivation ℂ R R)

variable {S B:Type} [CommRing S] [CommRing B] [Algebra ℂ S] [Algebra ℂ B] [Algebra S B]
    [IsScalarTower ℂ S B] (c:Module.Basis J S B) (f:R→ₐ[ℂ]S) (t:A→ₐ[ℂ]B)
    (g:Derivation ℂ S S) (v:S) (eq:∀r,g (f r)=v*f (d r))

structure Claims:Prop where
  formula : ∀{R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)
    (d:Derivation ℂ R R) (x y:A),res b d (δ A x) y=(rho b y*deriv d (rho b x)).trace
  natural : ∀{R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)
    (d:Derivation ℂ R R) {S B:Type} [CommRing S] [CommRing B] [Algebra ℂ S] [Algebra ℂ B] [Algebra S B]
    [IsScalarTower ℂ S B] (c:Module.Basis J S B) (f:R→ₐ[ℂ]S) (t:A→ₐ[ℂ]B) (g:Derivation ℂ S S) (v:S),
    (∀r,g (f r)=v*f (d r)) → (∀x:R,t (algebraMap R A x)=algebraMap S B (f x)) →
    IsUnit (transition b c t) → ∀(x:DeRham.Omega ℂ A 1) (y:A),
      forms c g (DeRham.pull t 1 x) (t y)=v*f (forms b d x y)

theorem verified:Claims where
  formula:=@formula
  natural b d _ _ _ _ _ _ _ _ c f t g v eq l u:=natural b d c f t g v eq (transport b c f t l u)

end SharpPeriods.PureTrace
