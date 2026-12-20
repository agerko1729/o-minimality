module

public import PeriodRelativeBetti.Stalk
public import PeriodHodgeSheaf.Gluing
public import Mathlib.Topology.Sheaves.Sheafify

@[expose] public section

/-!
# The sheaf of neighborhood cohomology is the Betti local system
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopCat.Presheaf TopologicalSpace Opposite
open scoped Topology

namespace Family

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)

abbrev J (S : Type) [TopologicalSpace S] := Opens.grothendieckTopology S
abbrev Sheafify (S : Type) [TopologicalSpace S] := presheafToSheaf (J S) (ModuleCat.{0} ℂ)

abbrev neighborhoodSheaf := (Sheafify S).obj (F.localCohomology k)

def restrictSheaf : F.neighborhoodSheaf k ⟶ (F.rule k).sheaf :=
  ⟨sheafifyLift (J S) (F.onOpens k) (F.rule k).isSheaf⟩

theorem unit : toSheafify (J S) (F.localCohomology k) ≫ (F.restrictSheaf k).hom = F.onOpens k :=
  toSheafify_sheafifyLift _ _ _

variable (hB : F.Trivializes) (hS : Contracts S)

include hB hS in
theorem restrict_iso : IsIso (F.restrictSheaf k) := by
  apply (isIso_iff_stalkFunctor_map_iso (X := TopCat.of S) _).mpr
  intro x
  let A := stalkFunctor (X := TopCat.of S) (ModuleCat ℂ) x
  let _ : IsIso (A.map (toSheafify (J S) (F.localCohomology k))) :=
    stalkFunctor_map_unit_toSheafify_isIso x _ _
  have he : A.map (toSheafify (J S) (F.localCohomology k)) ≫ A.map (F.restrictSheaf k).hom =
      A.map (F.onOpens k) := (A.map_comp _ _).symm.trans (A.congr_map (F.unit k))
  exact IsIso.of_isIso_fac_left (hh := F.stalk_iso k hB hS x) he

/-- This identification is induced by restriction of classes to
the fibers. It is independent of the choice of local products. -/
def neighborhoodIso : F.neighborhoodSheaf k ≅ (F.rule k).sheaf :=
  let _ := F.restrict_iso k hB hS
  asIso (F.restrictSheaf k)

theorem representative (U : Opens S) (x : S) (hx : x ∈ U) (v : cohom ℂ (F.tube U) k) :
    (((F.neighborhoodIso k hB hS).hom.hom.app (op U))
      ((toSheafify (J S) (F.localCohomology k)).app (op U) v) : (F.rule k).sections U).val x =
      identify _ _ (HomologicalComplex.homologyMap ((cochainFunctor ℂ).map (F.insert hx).op) k v) := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (F.unit k) (op U)) v
  exact (congrArg (fun a : (F.rule k).sections U => a.val x) he).trans
    ((F.onOpen_eq k U hx v).trans (identify_natural _ k _ v).symm)

end Family

end SharpPeriods.RelativeBetti
