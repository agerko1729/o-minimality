module

public import PeriodRelativeBetti.Families
public import PeriodRelativeBetti.Sheaf
public import Mathlib.Topology.Sheaves.Abelian

@[expose] public section

/-!
# The cohomology sheaf of the relative singular cochain complex
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Topology

namespace Family

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X)

abbrev cochainPresheaves : CochainComplex (TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of S)) ℕ :=
  Families.transpose F.cochainFamily

local instance : (Sheafify S).Additive := (Sheafify S).additive_of_preserves_binary_products

/-- Sheafify in each degree. Before sheafification the value on
an open is the complex of relative singular cochains over that open. -/
def cochainSheaves : CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℂ) (TopCat.of S)) ℕ :=
  ((Sheafify S).mapHomologicalComplex (.up ℕ)).obj F.cochainPresheaves

def neighborhood (k : ℕ) : F.cochainSheaves.homology k ≅ F.neighborhoodSheaf k :=
  ((Families.transpose F.cochainFamily).sc k).mapHomologyIso (Sheafify S) ≪≫
    (Sheafify S).mapIso (Families.pointwise F.cochainFamily k).symm

/-- On the basis of contractible product neighborhoods this is
restriction to each fiber. -/
def cohomologySheaf (k : ℕ) (hB : F.Trivializes) (hS : Contracts S) :
    F.cochainSheaves.homology k ≅ (F.rule k).sheaf :=
  F.neighborhood k ≪≫ F.neighborhoodIso k hB hS

end Family

end SharpPeriods.RelativeBetti
