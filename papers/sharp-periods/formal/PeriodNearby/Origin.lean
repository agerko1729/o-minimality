module

public import PeriodNearby.Valued
public import PeriodNearby.Axis
public import PeriodNearby.Filtration
public import PeriodGeometry.ValuativePeriod

@[expose] public section

/-!
# Generating transverse systems from rationally indexed filtrations
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Nearby

open scoped BigOperators

open SharpPeriods.Lattice AlgebraicChart

variable {n a : ℕ} {A : Affine n a} (D : A.Disc) (i : Fin n) (hi : i.val < D.s)

/-- Differential subquotients and extensions of systems with
rational nearby-cycle filtrations. The starting systems can be
tested over complete ramified traits. -/
inductive Origin : {r : ℕ} → D.Actions r → Prop where
  | interval {r} (Y : D.Actions r) : Interval (D.axisEuler i Y hi) → Origin Y
  | ramified {r s e : ℕ} {S L : Type} [CommRing S] [IsDomain S] [Field L] [Algebra S L]
      [IsFractionRing S L] [IsDiscreteValuationRing S] [Algebra (D.At i) S] [Algebra (D.At i) L]
      [IsScalarTower (D.At i) S L] (Y : D.Actions r) (B : EulerOp S (Row L s))
      (f : Row D.Field r →ₗ[D.At i] Row L s)
      (g : D.Field →ₐ[D.At i] L) (v : Row L s →ₗ[L] Row L r) :
      Ramified (D.axisEuler i Y hi) B f e → (∀ x j, v (f x) j = g (x j)) →
      Irreducible B.t → Interval B → Origin Y
  | sub {r s : ℕ} {X : D.Actions r} {Y : D.Actions s} (u : Row D.Field r →ₗ[D.At i] Row D.Field s) :
      Morphism (D.axisEuler i X hi) (D.axisEuler i Y hi) u → Function.Injective u → Origin Y → Origin X
  | quotient {r s : ℕ} {X : D.Actions r} {Y : D.Actions s} (u : Row D.Field r →ₗ[D.At i] Row D.Field s) :
      Morphism (D.axisEuler i X hi) (D.axisEuler i Y hi) u → Function.Surjective u → Origin X → Origin Y
  | extension {r s t : ℕ} {X : D.Actions r} {Y : D.Actions s} {Z : D.Actions t}
      (u : Row D.Field r →ₗ[D.At i] Row D.Field s) (v : Row D.Field s →ₗ[D.At i] Row D.Field t) :
      Morphism (D.axisEuler i X hi) (D.axisEuler i Y hi) u →
      Morphism (D.axisEuler i Y hi) (D.axisEuler i Z hi) v →
      u.range = v.ker → Function.Surjective v → Origin X → Origin Z → Origin Y

variable {D i hi} {r : ℕ} {Y : D.Actions r}

theorem Origin.tame (h : Origin D i hi Y) : D.Tame i Y hi := by
  induction h with
  | interval Y P => exact (axis_iff D i hi Y).mpr P.regular
  | ramified Y B f g v h hv hw P =>
    exact (axis_iff D i hi Y).mpr (valued_rows h g v hv (D.uniformizer i) hw P.regular)
  | sub u h hu _ ih => exact axis_sub h hu ih
  | quotient u h hu _ ih => exact axis_quotient h hu ih
  | extension u v h h' he hv _ _ ih ih' => exact axis_extension h h' he hv ih ih'

end SharpPeriods.Nearby
