module

public import PeriodRelativeBetti.Restriction
public import PeriodRelativeBetti.Universal
public import PeriodRelativeBetti.System

@[expose] public section

/-!
# Germs of actual relative singular cohomology on neighborhoods
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti

open scoped BigOperators

open scoped Topology Classical
open CategoryTheory Set Filter Cycles.Transport TopologicalSpace TopCat.Presheaf Opposite

namespace Family

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)

def cochainFamily := F.tubes.op ⋙ cochainFunctor ℂ

/-- Cohomology of the actual relative singular cochains on the
total pair above each analytic open. -/
def localCohomology : TopCat.Presheaf (ModuleCat.{0} ℂ) (TopCat.of S) :=
  F.cochainFamily ⋙ HomologicalComplex.homologyFunctor _ _ k

variable (U : Opens S) {x : S} (hx : x ∈ U)

def onOpen : (F.localCohomology k).obj (op U) →ₗ[ℂ] (F.rule k).sections U :=
  (F.restrictTo k U).comp (identify (F.tube U) k).toLinearMap

theorem onOpen_eq (a : cohom ℂ (F.tube U) k) :
    (F.onOpen k U a).val x = pull k (F.insert hx) (identify _ _ a) :=
  F.restrict_value k U hx _

def onOpens : F.localCohomology k ⟶ (F.rule k).presheaf where
  app O := ModuleCat.ofHom (F.onOpen k O.unop)
  naturality L M f := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun (a : cohom ℂ (F.tube L.unop) k) => ?_
    let h := leOfHom f.unop
    change F.restrictTo k M.unop (identify _ k (HomologicalComplex.homologyMap
      ((cochainFunctor ℂ).map (F.enlarge h).op) k a)) =
      (F.rule k).res h (F.restrictTo k L.unop (identify _ k a))
    rw [identify_natural,F.restrict_natural]

def toFiber (x : S) : (F.localCohomology k).stalk x →ₗ[ℂ] F.V k x :=
  ((F.rule k).evaluate x).comp (((stalkFunctor (X := TopCat.of S) (ModuleCat ℂ) x).map (F.onOpens k)).hom)

theorem germ_eval (a : (F.localCohomology k).obj (op U)) :
    F.toFiber k x ((F.localCohomology k).germ U x hx a) = (F.onOpen k U a).val x := by
  have he := stalkFunctor_map_germ_apply (X := TopCat.of S) U x hx (F.onOpens k) a
  exact (congrArg ((F.rule k).evaluate x) he).trans ((F.rule k).value_germ hx (F.onOpen k U a))

variable (hB : F.Trivializes) (hS : Contracts S)

include hB hS

theorem stalk_bijective (x : S) : Function.Bijective (F.toFiber k x) := by
  let P := F.localCohomology k
  constructor
  · refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun z hz => ?_)
    obtain ⟨W,hw,s,rfl⟩ := P.exists_germ_eq z
    obtain ⟨U,hu,h,he⟩ := F.basis hB hS x W (W.2.mem_nhds hw)
    let t : cohom ℂ (F.tube U) k := P.map (homOfLE (show U ≤ W from h)).op s
    have ht : P.germ U x hu t = P.germ W x hw s := P.germ_res_apply (homOfLE (show U ≤ W from h)) _ _ _
    have e : pull k (F.insert hu) (identify _ k t) = 0 :=
      (F.onOpen_eq k U hu t).symm.trans ((F.germ_eval k U hu t).symm.trans ((congrArg (F.toFiber k x) ht).trans hz))
    have h₀ : t = 0 := (identify _ k).map_eq_zero_iff.mp ((he k).1 (e.trans (map_zero _).symm))
    exact ht.symm.trans ((congrArg (P.germ U x hu) h₀).trans (map_zero _))
  · intro v
    obtain ⟨U,hu,_,he⟩ := F.basis hB hS x univ univ_mem
    obtain ⟨a,ha⟩ := (he k).2 v
    obtain ⟨t,rfl⟩ := (identify _ k).surjective a
    exact ⟨P.germ U x hu t,(F.germ_eval k U hu t).trans ((F.onOpen_eq k U hu t).trans ha)⟩

def fiberIso (x : S) : (F.localCohomology k).stalk x ≃ₗ[ℂ] F.V k x :=
  LinearEquiv.ofBijective _ (F.stalk_bijective k hB hS x)

theorem stalk_iso (x : S) :
    IsIso ((stalkFunctor (X := TopCat.of S) (ModuleCat ℂ) x).map (F.onOpens k)) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have he := (F.system k hB hS.joins).bijective x
  have ha := F.stalk_bijective k hB hS x
  constructor
  · intro a b h
    exact ha.1 (congrArg ((F.rule k).evaluate x) h)
  · intro y
    obtain ⟨z,hz⟩ := ha.2 ((F.rule k).evaluate x y)
    exact ⟨z,he.1 hz⟩

end Family

end SharpPeriods.RelativeBetti
