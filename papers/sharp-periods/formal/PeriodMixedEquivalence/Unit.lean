module

public import PeriodMixedEquivalence.Counit

@[expose] public section

/-!
# Canonical comparison as a natural isomorphism of filtered left modules
-/

noncomputable section

open Set Function Filter CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedEquivalence

open GeometricPeriods PerversePeriods PerverseMorphisms
open RelativeBetti.Coefficients (higher)
variable {S : Schemes.Space} [Smooth S.hom] {d : ℤ} {l : ℕ} {k : ℕ → ℤ}
variable {X Y Z : Bundle S d l k} {R T V : Betti S d l k}

local notation "F" => comparison S d l k
local notation "G" => realization S d l k

def compare (X : Bundle S d l k) : X ≅ realize (read X) :=
  faithful.preimageIso (undo (read X)).symm

theorem compare_value (X : Bundle S d l k) : descent (compare X).hom = (undo (read X)).inv :=
  descent_preimage _

theorem compare_natural (f : X ⟶ Y) : f ≫ (compare Y).hom = (compare X).hom ≫ lift (descent f) := by
  apply (faithful (S:=S) (d:=d) (l:=l) (k:=k)).map_injective
  rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
  change descent f ≫ descent (compare Y).hom = descent (compare X).hom ≫ descent (lift (descent f))
  rw [compare_value,compare_value]
  exact (counit.inv.naturality (descent f))

def unit : 𝟭 _ ≅ F ⋙ G := NatIso.ofComponents compare compare_natural

def equivalence : Bundle S d l k ≌ Betti S d l k where
  functor := F
  inverse := G
  unitIso := unit
  counitIso := counit
  functor_unitIso_comp X := by
    change descent (compare X).hom ≫ (undo (read X)).hom = 𝟙 _
    rw [compare_value,Iso.inv_hom_id]

end SharpPeriods.MixedEquivalence
