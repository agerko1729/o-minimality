module

public import PeriodRelativeBettiLocal.System
public import PeriodRelativeBetti.Complex

@[expose] public section

/-!
# Restriction identifies the stalks of neighborhood cohomology with the true fibers
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.Local

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits TopCat.Presheaf TopologicalSpace Opposite Set Filter
open scoped Topology
open Family (J)

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)
  (hB : Stable F) (hS : Contracts S)

include hB hS

theorem stalk_bijective (x : S) : Function.Bijective (F.toFiber k x) := by
  let P := F.localCohomology k
  constructor
  · refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun z hz => ?_)
    obtain ⟨W,hw,s,rfl⟩ := P.exists_germ_eq z
    obtain ⟨U,hu,h,he⟩ := basis F hB hS x W (W.2.mem_nhds hw)
    let t : cohom ℂ (F.tube U) k := P.map (homOfLE (show U ≤ W from h)).op s
    have ht : P.germ U x hu t = P.germ W x hw s := P.germ_res_apply (homOfLE (show U ≤ W from h)) _ _ _
    have e : pull k (F.insert hu) (identify _ k t) = 0 :=
      (F.onOpen_eq k U hu t).symm.trans ((F.germ_eval k U hu t).symm.trans ((congrArg (F.toFiber k x) ht).trans hz))
    have h₀ : t = 0 := (identify _ k).map_eq_zero_iff.mp ((he k).1 (e.trans (map_zero _).symm))
    exact ht.symm.trans ((congrArg (P.germ U x hu) h₀).trans (map_zero _))
  · intro v
    obtain ⟨U,hu,_,he⟩ := basis F hB hS x univ univ_mem
    obtain ⟨a,ha⟩ := (he k).2 v
    obtain ⟨t,rfl⟩ := (identify _ k).surjective a
    exact ⟨P.germ U x hu t,(F.germ_eval k U hu t).trans ((F.onOpen_eq k U hu t).trans ha)⟩

def fiberIso (x : S) : (F.localCohomology k).stalk x ≃ₗ[ℂ] F.V k x :=
  LinearEquiv.ofBijective _ (stalk_bijective F k hB hS x)

theorem stalk_iso (x : S) :
    IsIso ((stalkFunctor (X := TopCat.of S) (ModuleCat ℂ) x).map (F.onOpens k)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have he := (system F k hB hS.joins).bijective x
  have ha := stalk_bijective F k hB hS x
  constructor
  · intro a b h
    exact ha.1 (congrArg ((F.rule k).evaluate x) h)
  · intro y
    obtain ⟨z,hz⟩ := ha.2 ((F.rule k).evaluate x y)
    exact ⟨z,he.1 hz⟩

theorem restrict_iso : IsIso (F.restrictSheaf k) := by
  apply (isIso_iff_stalkFunctor_map_iso (X := TopCat.of S) _).mpr
  intro x
  let A := stalkFunctor (X := TopCat.of S) (ModuleCat ℂ) x
  let _ : IsIso (A.map (toSheafify (J S) (F.localCohomology k))) :=
    stalkFunctor_map_unit_toSheafify_isIso x _ _
  have he : A.map (toSheafify (J S) (F.localCohomology k)) ≫ A.map (F.restrictSheaf k).hom =
      A.map (F.onOpens k) := (A.map_comp _ _).symm.trans (A.congr_map (F.unit k))
  exact IsIso.of_isIso_fac_left (hh := stalk_iso F k hB hS x) he

/-- This identification is induced by restriction of classes to
the fibers. It is independent of the choice of local products. -/
def neighborhoodIso : F.neighborhoodSheaf k ≅ (F.rule k).sheaf :=
  let _ := restrict_iso F k hB hS
  asIso (F.restrictSheaf k)

theorem representative (U : Opens S) (x : S) (hx : x ∈ U) (v : cohom ℂ (F.tube U) k) :
    (((neighborhoodIso F k hB hS).hom.hom.app (op U))
      ((toSheafify (J S) (F.localCohomology k)).app (op U) v) : (F.rule k).sections U).val x =
      identify _ _ (HomologicalComplex.homologyMap ((cochainFunctor ℂ).map (F.insert hx).op) k v) := by
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app (F.unit k) (op U)) v
  exact (congrArg (fun a : (F.rule k).sections U => a.val x) he).trans
    ((F.onOpen_eq k U hx v).trans (identify_natural _ k _ v).symm)

end SharpPeriods.RelativeBetti.Local
