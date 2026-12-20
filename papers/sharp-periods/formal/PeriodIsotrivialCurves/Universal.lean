module

public import PeriodIntrinsicFibers
public import PeriodOrderedMarks

@[expose] public section

/-!
# A product structure by its lifting property on schemes
-/

noncomputable section

namespace SharpPeriods.IsotrivialCurves

open Set Function CategoryTheory AlgebraicGeometry
open Schemes (Space Point along origin pull pr₁ pr₂ pullMap join fiber)
open IntrinsicFibers (Product condition Good start length System)
open GeometricPeriods (Pair)
open OrderedMarks (Splitting)
open scoped Classical Schemes Topology
set_option autoImplicit false
variable {X L S T Z : Space} {n : ℕ}

open ProjectiveMotion (ambient base target total)
variable {p : L ⟶ S} {Y U : Space}
structure Description (p : L ⟶ S) (X : Space) where
  c : L ⟶ X
  lift : ∀ {Y : Space},(Y ⟶ S) → (Y ⟶ X) → (Y ⟶ L)
  fst : ∀ {Y} (a : Y ⟶ S) (b : Y ⟶ X),lift a b ≫ p=a
  snd : ∀ {Y} (a : Y ⟶ S) (b : Y ⟶ X),lift a b ≫ c=b
  ext : ∀ {Y} {a b : Y ⟶ L},a ≫ p=b ≫ p → a ≫ c=b ≫ c → a=b

namespace Description
variable (d : Description p X)
abbrev map := join _ _ p d.c (total _ _)
abbrev inv := d.lift (base S X) (target S X)
theorem one : d.map ≫ base S X=p := Schemes.join_fst _ _ _ _ _
theorem two : d.map ≫ target S X=d.c := Schemes.join_snd _ _ _ _ _
def build : Product p X where
  iso := {
    hom := d.map
    inv := d.inv
    hom_inv_id := by
      apply d.ext
      · rw [Category.assoc,inv,d.fst,one,Category.id_comp]
      · rw [Category.assoc,inv,d.snd,two,Category.id_comp]
    inv_hom_id := by
      apply Schemes.pull_ext
      · change (d.inv ≫ d.map) ≫ base S X=𝟙 _ ≫ base S X
        rw [Category.assoc,one,inv,d.fst,Category.id_comp]
      · change (d.inv ≫ d.map) ≫ target S X=𝟙 _ ≫ target S X
        rw [Category.assoc,two,inv,d.snd,Category.id_comp] }
  first := d.one
end Description


end SharpPeriods.IsotrivialCurves
