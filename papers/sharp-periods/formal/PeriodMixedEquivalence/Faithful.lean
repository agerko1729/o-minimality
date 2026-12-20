module

public import PeriodMixedEquivalence.Functors

@[expose] public section

/-!
# Unique algebraic lifts of marked rational maps
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedEquivalence

open GeometricPeriods PerversePeriods PerverseMorphisms
open RelativeBetti.Coefficients (higher)
variable {S : Schemes.Space} [Smooth S.hom] {d : ℤ} {l : ℕ} {k : ℕ → ℤ}
variable {X Y Z : Bundle S d l k} {R T V : Betti S d l k}

theorem unique (g : read X ⟶ read Y) : ∃! f,Mixed f g.val X.F Y.F :=
  (filtered_lift _ _ _).mpr ((allowed X Y _).mp g.property)

def preimage (g : read X ⟶ read Y) : X ⟶ Y :=
  ⟨(unique g).choose,downward (unique g).choose_spec.1⟩

theorem preimage_spec (g : read X ⟶ read Y) : Mixed (preimage g).val g.val X.F Y.F :=
  (unique g).choose_spec.1

theorem descent_preimage (g : read X ⟶ read Y) : descent (preimage g) = g :=
  Subtype.ext ((correspondence _).unique (descent_spec _) (preimage_spec g))

theorem preimage_descent (f : X ⟶ Y) : preimage (descent f) = f :=
  Subtype.ext ((unique _).unique (preimage_spec _) (descent_spec f))

def faithful : (comparison S d l k).FullyFaithful where
  preimage := preimage
  map_preimage := descent_preimage
  preimage_map := preimage_descent

theorem value (g : R ⟶ T) : (descent (lift g)).val = g.val :=
  (correspondence _).unique (descent_spec _) (lift_spec g)

end SharpPeriods.MixedEquivalence
