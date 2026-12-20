module

public import PeriodIntrinsicFibers.Change
public import PeriodProjectiveMotion

@[expose] public section

/-!
# Identifying each scheme fiber of a trivialized family with the ambient variety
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
structure Product (X : Space) where
  iso : L ≅ ambient S X
  first : iso.hom ≫ base S X=p

namespace Product
variable {p} (d : Product p X)
abbrev coord := d.iso.hom ≫ target S X

theorem ext {a b : Y ⟶ L} (s : a ≫ p=b ≫ p) (t : a ≫ d.coord=b ≫ d.coord) : a=b := by
  apply (cancel_mono d.iso.hom).mp
  apply Schemes.pull_ext
  · change (a ≫ d.iso.hom) ≫ base S X=(b ≫ d.iso.hom) ≫ base S X
    simpa only [Category.assoc,d.first] using s
  · exact (Category.assoc _ _ _).trans (t.trans (Category.assoc _ _ _).symm)

def lift (a : Y ⟶ S) (b : Y ⟶ X) : Y ⟶ L := join _ _ a b (total a b) ≫ d.iso.inv

theorem fst (a : Y ⟶ S) (b : Y ⟶ X) : d.lift a b ≫ p=a := by
  rw [show d.lift a b ≫ p=d.lift a b ≫ d.iso.hom ≫ base S X from congrArg _ d.first.symm]
  rw [lift,Category.assoc,d.iso.inv_hom_id_assoc]
  exact Schemes.join_fst _ _ _ _ _

theorem snd (a : Y ⟶ S) (b : Y ⟶ X) : d.lift a b ≫ d.coord=b := by
  rw [lift,coord,Category.assoc,d.iso.inv_hom_id_assoc]
  exact Schemes.join_snd _ _ _ _ _

variable (x : Point S)
abbrev place := d.lift (structureMap X ≫ x) (𝟙 X)
def inFiber : X ⟶ fiber p x := fiberLift p x (d.place x) (congrArg Over.Hom.left (d.fst _ _))
theorem lands : d.inFiber x ≫ inclusion p x=d.place x := Schemes.fiberLift_fac _ _ _ _

def fiberIso : fiber p x ≅ X where
  hom := inclusion p x ≫ d.coord
  inv := d.inFiber x
  hom_inv_id := by
    apply Schemes.fiber_ext p x
    rw [Category.assoc,lands,Category.id_comp]
    apply d.ext
    · rw [Category.assoc,place,fst,←Category.assoc]
      apply Over.OverMorphism.ext
      exact (congrArg (· ≫ x.left) (inclusion p x ≫ d.coord).w).trans Limits.pullback.condition.symm
    · rw [Category.assoc,place,snd,Category.comp_id]
  inv_hom_id := by rw [←Category.assoc,lands,place,snd]

end Product


end SharpPeriods.IntrinsicFibers
