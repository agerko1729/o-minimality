module

public import PeriodMixedEquivalence.Categories

@[expose] public section

/-!
# The comparison and canonical realization functors
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedEquivalence

open GeometricPeriods PerversePeriods PerverseMorphisms
open RelativeBetti.Coefficients (higher)
variable {S : Schemes.Space} [Smooth S.hom] {d : ℤ} {l : ℕ} {k : ℕ → ℤ}
variable {X Y Z : Bundle S d l k} {R T V : Betti S d l k}

def descent (f : X ⟶ Y) : read X ⟶ read Y :=
  ⟨(correspondence f).choose,(allowed X Y _).mpr (upward (correspondence f).choose_spec.1)⟩

theorem descent_spec (f : X ⟶ Y) : Mixed f.val (descent f).val X.F Y.F :=
  (correspondence f).choose_spec.1

def lift (g : R ⟶ T) : realize R ⟶ realize T :=
  ⟨(connection g).choose,downward (connection g).choose_spec.1⟩

theorem lift_spec (g : R ⟶ T) : Mixed (lift g).val g.val (realize R).F (realize T).F :=
  (connection g).choose_spec.1

variable (S d l k)

def comparison : Bundle S d l k ⥤ Betti S d l k where
  obj := read
  map := descent
  map_id X := Subtype.ext ((correspondence (𝟙 X)).choose_spec.2 _ (identity X.F)).symm
  map_comp f g := Subtype.ext ((correspondence (f ≫ g)).choose_spec.2 _
    (compose (descent_spec f) (descent_spec g))).symm

def realization : Betti S d l k ⥤ Bundle S d l k where
  obj := realize
  map := lift
  map_id R := Subtype.ext ((connection (𝟙 R)).choose_spec.2 _ (identity (realize R).F)).symm
  map_comp f g := Subtype.ext ((connection (f ≫ g)).choose_spec.2 _
    (compose (lift_spec f) (lift_spec g))).symm

end SharpPeriods.MixedEquivalence
