module

public import PeriodIntrinsicFibers.Product

@[expose] public section

/-!
# Pulling back an algebraic trivialization along any morphism
-/

noncomputable section

namespace SharpPeriods.IntrinsicFibers

open Set Function CategoryTheory AlgebraicGeometry
open GeometricPeriods (Pair)
open Schemes (Space along Point)
open DeligneTerms (Pure)
open DeligneMarked (Mark arrow mixed)
open DeligneStrata (Structure Variation)
open DeligneGeometry (Mixed)
open Cycles.Transport (pair pair_ext ofHomeomorph)
open RelativeBetti (pull lattice)
open scoped Schemes Classical Topology
set_option autoImplicit false
variable {S T X Y Z : Space} {A : Mark X} {B : Mark Y} {k : ℕ}

open ProjectiveMotion (target base ambient total)
open PureAtlas (structureMap)
open Schemes (fiber inclusion fiberLift join)
variable {L : Space} (p : L ⟶ S)
open Schemes (pr₁ pr₂)
theorem condition {L : Space} (p : L ⟶ S) (g : T ⟶ S) : pr₁ p g ≫ p=pr₂ p g ≫ g :=
  Over.OverMorphism.ext Limits.pullback.condition
namespace Product
variable {p} (d : Product p X) (g : T ⟶ S)
def up : Schemes.pull p g ⟶ ambient T X := join _ _ (pr₂ p g) (pr₁ p g ≫ d.coord) (total _ _)
def down : ambient T X ⟶ Schemes.pull p g := join _ _ (d.lift (base T X ≫ g) (target T X)) (base T X) (d.fst _ _)

theorem up_base : d.up g ≫ base T X=pr₂ p g := Schemes.join_fst _ _ _ _ _
theorem up_target : d.up g ≫ target T X=pr₁ p g ≫ d.coord := Schemes.join_snd _ _ _ _ _
theorem down_one : d.down g ≫ pr₁ p g=d.lift (base T X ≫ g) (target T X) := Schemes.join_fst _ _ _ _ _
theorem down_two : d.down g ≫ pr₂ p g=base T X := Schemes.join_snd _ _ _ _ _

def pull : Product (pr₂ p g) X where
  iso := {
    hom := d.up g
    inv := d.down g
    hom_inv_id := by
      apply Schemes.pull_ext
      · rw [Category.assoc,down_one,Category.id_comp]
        apply d.ext
        · rw [Category.assoc,fst,←Category.assoc,up_base,condition]
        · rw [Category.assoc,snd,up_target]
      · rw [Category.assoc,down_two,up_base,Category.id_comp]
    inv_hom_id := by
      apply Schemes.pull_ext
      · change (d.down g ≫ d.up g) ≫ base T X=𝟙 _ ≫ base T X
        rw [Category.assoc,up_base,down_two,Category.id_comp]
      · change (d.down g ≫ d.up g) ≫ target T X=𝟙 _ ≫ target T X
        rw [Category.assoc,up_target,←Category.assoc,down_one,snd,Category.id_comp] }
  first := d.up_base g
end Product


end SharpPeriods.IntrinsicFibers
