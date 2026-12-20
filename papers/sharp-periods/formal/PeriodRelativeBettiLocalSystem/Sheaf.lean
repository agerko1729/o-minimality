module

public import PeriodRelativeBettiLocalSystem.Stalk

@[expose] public section

/-!
# The rational local system is the sheaf of neighborhood cohomology
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LocalSystem

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopCat.Presheaf TopologicalSpace Opposite
open scoped Topology
open Rational (ModQ)

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)

abbrev neighborhoodSheaf := (Rational.sheaf (TopCat.of S)).obj (localCohomology k F)

def restrictSheaf : neighborhoodSheaf F k ⟶ localSystem F k :=
  ⟨sheafifyLift (Family.J S) (onOpens k F) (isSheaf F k)⟩

theorem unit : toSheafify (Family.J S) (localCohomology k F) ≫ (restrictSheaf F k).hom = onOpens k F :=
  toSheafify_sheafifyLift _ _ _

variable (hB : Local.Stable F) (hS : Contracts S)

include hB hS in
theorem restrict_iso : IsIso (restrictSheaf F k) := by
  apply (isIso_iff_stalkFunctor_map_iso (X := TopCat.of S) _).mpr
  intro x
  let A := stalkFunctor (X := TopCat.of S) ModQ x
  let _ : IsIso (A.map (toSheafify (Family.J S) (localCohomology k F))) :=
    stalkFunctor_map_unit_toSheafify_isIso x _ _
  have he : A.map (toSheafify (Family.J S) (localCohomology k F)) ≫ A.map (restrictSheaf F k).hom =
      A.map (onOpens k F) := (A.map_comp _ _).symm.trans (A.congr_map (unit F k))
  exact IsIso.of_isIso_fac_left (hh := stalk_iso F k hB hS x) he

def neighborhoodIso : neighborhoodSheaf F k ≅ localSystem F k :=
  let _ := restrict_iso F k hB hS
  asIso (restrictSheaf F k)

theorem representative (U : Opens S) (x : S) (hx : x ∈ U) (v : cohom ℚ (F.tube U) k) :
    (value F k hx (((neighborhoodIso F k hB hS).hom.hom.app (op U))
      ((toSheafify (Family.J S) (localCohomology k F)).app (op U) v))).val =
      Scalar.includeQ (F.pair x) k (HomologicalComplex.homologyMap ((cochainFunctor ℚ).map (F.insert hx).op) k v) := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (unit F k) (op U)) v
  exact (congrArg (fun a : sections F k U => (value F k hx a).val) he).trans (onOpen_value k F U hx v)

abbrev presheaves := Rational.transpose (F.tubes.op ⋙ cochainFunctor ℚ)
abbrev sheaves := (Rational.sheafN (TopCat.of S)).obj (presheaves F)

def neighborhood : (sheaves F).homology k ≅ neighborhoodSheaf F k :=
  ((presheaves F).sc k).mapHomologyIso (Rational.sheaf (TopCat.of S)) ≪≫
    (Rational.sheaf (TopCat.of S)).mapIso (Rational.pointwise (F.tubes.op ⋙ cochainFunctor ℚ) k).symm

def cohomologySheaf : (sheaves F).homology k ≅ localSystem F k :=
  neighborhood F k ≪≫ neighborhoodIso F k hB hS

end SharpPeriods.RelativeBetti.LocalSystem
