module

public import PeriodPureFiniteLine.Principal

@[expose] public section

/-! # One-forms and local parameters for smooth curves finite over a line -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureFiniteLine
open PureTrace
open PureCurve (Generator)
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar
variable [IsDomain R] [IsDomain A]

variable (G:Generator ℂ R)

structure Claims:Prop where
  curve : ∀{R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A] [Algebra R A] [IsScalarTower ℂ R A]
    [IsDomain R] [IsDomain A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A) (G:Generator ℂ R)
    [Module.Projective A (Ω A)],
    (∀v:Ω A, ∃a c:A,a≠0 ∧ a • v=c • root (A:=A) G) ∧
    (∀n,1<n → Subsingleton (DeRham.Omega ℂ A n)) ∧ (∀x,G.D x=1 → Injective (res b G.D))
  localParameter : ∀{R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] [IsDomain R] [IsDomain A] [IsNoetherianRing A]
    [Module.Projective A (Ω A)] {J:Type} [Fintype J] (_b:Module.Basis J R A) (_G:Generator ℂ R)
    (x:A→ₐ[ℂ]ℂ), I x≠⊥ → ∃s z:A,x s=1 ∧ z∈I x ∧ z≠0 ∧ ∀y∈I x,z ∣ s*y

theorem verified:Claims where
  curve b G _:=⟨span b G,fun _ h=>higher b G h,injective b G⟩
  localParameter b G x t:=principal b G x t

end SharpPeriods.PureFiniteLine
