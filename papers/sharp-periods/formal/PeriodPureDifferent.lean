module

public import PeriodPureDifferent.Parameter
public import PeriodTransverseSpecialization.Detection

@[expose] public section

/-! # Perfect duality for differentials over a line or punctured line -/

noncomputable section
open Function Set
open scoped Classical
namespace SharpPeriods.PureDifferent
open PureTrace
open PureCurve (Generator)
variable {R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A)

attribute [local instance] action tower scalar


variable (G:Generator ℂ R)
variable (x:A→ₐ[ℂ]ℂ)
open PureFiniteLine (I)

variable [IsDomain R] [IsDomain A] [Algebra.FiniteType ℂ A] [Module.Projective A (Ω A)]
    (Z:∀p:R→ₐ[ℂ] ℂ,Parameter G p)

include Z in
theorem onto : Surjective (res b G.D):=by
  have:=Module.Finite.of_basis b.dualBasis
  have:=Module.Finite.of_restrictScalars_finite R A (D R A)
  have:=Algebra.FiniteType.isNoetherianRing ℂ A
  rw [←LinearMap.range_eq_top]
  by_contra h
  obtain ⟨v,w,k,e,l⟩:=TransverseSpecialization.simple _ h
  let Q:Test b G v:=⟨w,k,e,fun t=>l _ ⟨t,rfl⟩⟩
  exact Q.impossible (Z (base v))

include Z in
theorem bijective (e:∃r,G.D r=1): Bijective (res b G.D):=
  ⟨PureFiniteLine.injective b G e.choose e.choose_spec,onto b G Z⟩

def equivalence (e:∃r,G.D r=1):DeRham.Omega ℂ A 1 ≃ₗ[A] D R A :=
  (PureCurve.differentials ℂ A).trans (LinearEquiv.ofBijective _ (bijective b G Z e))

open PureCurve (P L affine torus)

theorem coordinateP : ∃r,affine.D r=1:=⟨Polynomial.X,PureCurve.dx_X⟩
theorem coordinateL : ∃r,torus.D r=1:=by
  obtain ⟨r,h⟩:=coordinateP
  exact ⟨PureCurve.incl r,by rw [PureMonic.Data.chain,h,map_one,one_mul]⟩

structure Claims:Prop where
  perfect : ∀{R A:Type} [CommRing R] [CommRing A] [Algebra ℂ R] [Algebra ℂ A]
    [Algebra R A] [IsScalarTower ℂ R A] [IsDomain R] [IsDomain A] [Algebra.FiniteType ℂ A]
    [Module.Projective A (Ω A)] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J R A) (G:Generator ℂ R),
    (∀p:R→ₐ[ℂ]ℂ,Nonempty (Parameter G p)) → (∃r,G.D r=1) → Bijective (res b G.D)
  line : ∀{A:Type} [CommRing A] [Algebra ℂ A] [Algebra P A] [IsScalarTower ℂ P A] [IsDomain A]
    [Algebra.Smooth ℂ A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J P A),
    Bijective (forms b affine.D)
  torus : ∀{A:Type} [CommRing A] [Algebra ℂ A] [Algebra L A] [IsScalarTower ℂ L A] [IsDomain A]
    [Algebra.Smooth ℂ A] {J:Type} [Fintype J] [DecidableEq J] (b:Module.Basis J L A),
    Bijective (forms b PureCurve.torus.D)

theorem verified:Claims where
  perfect b G e:=bijective b G (fun p=>(e p).some)
  line b:=(equivalence b affine polynomial coordinateP).bijective
  torus b:=(equivalence b torus laurent coordinateL).bijective

end SharpPeriods.PureDifferent
