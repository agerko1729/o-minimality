module

public import PeriodRelativeBettiExact.Lifting
public import PeriodRelativeBettiExact.Integer

@[expose] public section

/-!
# The singular cohomology sequence on any choice of regular realizations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LongExact

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HodgeComparison HodgeBundles
open scoped Schemes AlgebraicGeometry
attribute [local instance] HasDerivedCategory.standard

variable {S : Schemes.Space} [Smooth S.hom]

namespace Triple

variable (A : Triple S) (h : A.Stable) (d : ℤ)

abbrev object (j : Degree) := (A.position j).pair (h j.tag)
abbrev System := ∀ j, PerversePeriods.Realization (A.object h j) d

def canonical : A.System h d := fun j => PerversePeriods.canonical (A.object h j) d

end Triple

namespace Triple.System

variable {A : Triple S} {h : A.Stable} {d : ℤ} (D : A.System h d) (j : Degree)

def step : PerverseMorphisms.arrow (D j) (D j.next) :=
  (A.operation j).lift (D j) (D j.next)

abbrev map := (D.step j).val

theorem compares : PerverseMorphisms.Compares (D j) (D j.next) (D.step j) (A.operation j).perverse :=
  (A.operation j).compares (D j) (D j.next)

theorem unique (u : PerverseMorphisms.arrow (D j) (D j.next))
    (he : PerverseMorphisms.Compares (D j) (D j.next) u (A.operation j).perverse) :
    u = D.step j := (A.operation j).unique (D j) (D j.next) u he

theorem linear : AlgebraicBundleAction.Linear (D j.next).L (D j).L (D.map j) :=
  (A.operation j).linear (D j) (D j.next)

variable (x : Schemes.Point S)

theorem onBetti : PerverseMorphisms.onBetti (D j) (D j.next) (D.step j) x = (A.fiber x).linear j :=
  (A.operation j).computes (D j) (D j.next) x ((A.fiber x).linear j) ((A.fiber x).comparison rational j)

theorem square (v : (A.fiber x).vector j) :
    Map.fiber (D.map j) x ((D j).image.identify.toDR x v) =
      (D j.next).image.identify.toDR x ((A.fiber x).linear j v) :=
  (A.operation j).square (D j) (D j.next) x ((A.fiber x).linear j) ((A.fiber x).comparison rational j) v

def realization : (A.fiber x).term ℂ j ≃ₗ[ℂ] Fibre (D j).M x :=
  ((A.fiber x).interpret j).trans ((D j).image.identify.toDR x)

theorem complex (z : (A.fiber x).term ℂ j) :
    Map.fiber (D.map j) x (D.realization j x z) = D.realization j.next x ((A.fiber x).arrow ℂ j z) :=
  (D.square j x _).trans (congrArg ((D j.next).image.identify.toDR x) ((A.fiber x).linear_apply j z))

theorem coefficients {K : Type} [CommRing K] (f : Change K) (z : (A.fiber x).term K j) :
    Map.fiber (D.map j) x ((D j).image.identify.toDR x ((A.fiber x).evaluate f j z)) =
      (D j.next).image.identify.toDR x ((A.fiber x).evaluate f j.next ((A.fiber x).arrow K j z)) :=
  (D.square j x _).trans (congrArg ((D j.next).image.identify.toDR x) ((A.fiber x).comparison f j z))

theorem lattice :
    Set.MapsTo (Map.fiber (D.map j) x) (MixedComparison.integral (D j).image x)
      (MixedComparison.integral (D j.next).image x) := by
  intro y hy
  have he := (A.fiber x).lattice j hy
  change ((D j.next).image.identify.toDR x).symm (Map.fiber (D.map j) x y) ∈ (A.object h j.next).lattice.carrier x
  let v := ((D j).image.identify.toDR x).symm y
  erw [← ((D j).image.identify.toDR x).apply_symm_apply y,D.square j x v,LinearEquiv.symm_apply_apply]
  exact he

theorem exact_fiber : Function.Exact (Map.fiber (D.map j) x) (Map.fiber (D.map j.next) x) := by
  intro y
  obtain ⟨z,rfl⟩ := (D.realization j.next x).surjective y
  rw [D.complex,LinearEquiv.map_eq_zero_iff, (A.fiber x).consecutive ℂ j z]
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨D.realization j x u, D.complex j x u⟩
  · rintro ⟨v,hv⟩
    obtain ⟨u,rfl⟩ := (D.realization j x).surjective v
    exact ⟨u,(D.realization j.next x).injective ((D.complex j x u).symm.trans hv)⟩

theorem injective_fiber : Function.Injective (Map.fiber (D.map initial) x) := by
  intro v w he
  obtain ⟨a,rfl⟩ := (D.realization initial x).surjective v
  obtain ⟨b,rfl⟩ := (D.realization initial x).surjective w
  rw [D.complex,D.complex] at he
  exact congrArg (D.realization initial x) ((A.fiber x).injective ℂ ((D.realization initial.next x).injective he))

end Triple.System

end SharpPeriods.RelativeBetti.LongExact
