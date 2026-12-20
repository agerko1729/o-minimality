module

public import PeriodRelativeBetti.Complex
public import PeriodCycles.Classes
public import Mathlib.Topology.Sheaves.Flasque

@[expose] public section

/-!
# The relative singular cochain sheaves of a closed pair
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Image

open scoped BigOperators

open Set CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Cycles.Transport
open scoped Topology

abbrev Mod := ModuleCat.{0} ℂ
abbrev sh := ComplexShape.up ℕ
abbrev Psh (X : TopCat.{0}) := TopCat.Presheaf Mod X
abbrev Sh (X : TopCat.{0}) := TopCat.Sheaf Mod X
abbrev J (X : TopCat.{0}) := Opens.grothendieckTopology X
abbrev sheafify (X : TopCat.{0}) := presheafToSheaf (J X) Mod
instance (X : TopCat.{0}) : (sheafify X).Additive := (sheafify X).additive_of_preserves_binary_products

variable {X : TopCat.{0}} (Z : Set X)

abbrev sub (U : Opens X) := (Subtype.val : ↥U → X) ⁻¹' Z
abbrev atOpen (U : Opens X) := Cycles.Transport.pair (sub Z U)

def inclusion {U W : Opens X} (h : U ≤ W) : atOpen Z U ⟶ atOpen Z W :=
  ofMap ⟨fun x => ⟨x.val,h x.property⟩,continuous_subtype_val.subtype_mk _⟩ (fun _ hx => hx)

/-- The pair on an open uses the induced topology on the
intersection with the given subset. -/
def pairs : Opens X ⥤ TopPair.{0} where
  obj U := atOpen Z U
  map f := inclusion Z (leOfHom f)
  map_id _ := by apply pair_ext; ext; rfl
  map_comp _ _ := by apply pair_ext; ext; rfl

def localComplex := (pairs Z).op ⋙ cochainFunctor ℂ

abbrev pre : CochainComplex (Psh X) ℕ := Families.transpose (localComplex Z)

def resolved : CochainComplex (Sh X) ℕ := ((sheafify X).mapHomologicalComplex sh).obj (pre Z)

def classes (k : ℕ) : Psh X := localComplex Z ⋙ HomologicalComplex.homologyFunctor Mod sh k

def computes (k : ℕ) : (resolved Z).homology k ≅ (sheafify X).obj (classes Z k) :=
  ((Families.transpose (localComplex Z)).sc k).mapHomologyIso (sheafify X) ≪≫
    (sheafify X).mapIso (Families.pointwise (localComplex Z) k).symm

/-- Relative cochains are unrestricted functions on simplices
outside the subspace, viewed as zero on the other simplices. -/
abbrev co (U : Opens X) (n : ℕ) := ModuleCat.of ℂ (Module.Dual ℂ ((Cycles.Chains.relative (sub Z U)).X n))

abbrev d {U : Opens X} (n p : ℕ) : co Z U n ⟶ co Z U p := ((pre Z).d n p).app (op U)

abbrev res {U W : Opens X} (h : U ≤ W) (n : ℕ) : co Z W n ⟶ co Z U n :=
  ((pre Z).X n).map (homOfLE h).op

abbrev unit (n : ℕ) : (pre Z).X n ⟶ ((resolved Z).X n).presheaf :=
  toSheafify (J X) ((pre Z).X n)

end SharpPeriods.RelativeBetti.Image
