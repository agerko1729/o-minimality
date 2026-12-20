module

public import PeriodMixedFlags.Indexed

@[expose] public section

/-!
# Strict lifting of rational morphisms directly from the Betti filtrations
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedFlags

open AlgebraicBundle GeometricPeriods HodgeBundles MixedComparison PerversePeriods
open HodgeWeights (Flag Realizes)
variable {S : Schemes.Space} [Smooth S.hom] {P Q : Pair S} {l : ℕ} {k : ℕ → ℤ} {d : ℤ}

open RelativeBetti.Coefficients (higher)
open PerverseMorphisms (response Mixed)

variable (T : System P l k) (V : System Q l k) (A : Realization P d) (B : Realization Q d)
  (h : Accepted T A) (e : Accepted V B) (g : higher P ⟶ higher Q)

def Compatible :=
  (∀ x i, MapsTo (response g x) (T.W i x) (V.W i x)) ∧
  (∀ x p, MapsTo (response g x) (T.G p x) (V.G p x))

def StrictLift := ∃! f, Mixed f g (moduleFlags T A h) (moduleFlags V B e) ∧
  MixedStalks.Filtered f (moduleFlags T A h) (moduleFlags V B e)

theorem comparison : StrictLift T V A B h e g ↔ Compatible T V g := by
  rw [StrictLift,MixedStalks.existence]
  let R := flags (moduleFlags T A h).steps
  let J := flags (moduleFlags V B e).steps
  change ((∀ x i,MapsTo (response g x) (R.W x i) (J.W x i)) ∧
    (∀ x p,MapsTo (response g x) (R.G x p) (J.G x p))) ↔ _
  rw [show R = _ from agreement T A h,show J = _ from agreement V B e]
  rfl

end SharpPeriods.MixedFlags
