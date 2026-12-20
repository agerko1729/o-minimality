module

public import PeriodRelativeBettiLocalSystem.Trace
public import PeriodRelativeBettiLocalSystem.Germs
public import PeriodRelativeBettiRational.Opens

@[expose] public section

/-!
# Stalks of the rational cohomology presheaf compute the fiber
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.RelativeBetti.LocalSystem

open scoped BigOperators

open Set Filter CategoryTheory CategoryTheory.Limits TopCat.Presheaf Opposite TopologicalSpace
open scoped Classical Topology
open Rational (ModQ)

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X] (F : Family S X) (k : ℕ)

abbrev stalkMap (x : S) := (stalkFunctor (X := TopCat.of S) ModQ x).map (onOpens k F)

def toFiber (x : S) : (localCohomology k F).stalk x →ₗ[ℚ] values F k x :=
  (evaluate F k x).comp (stalkMap F k x).hom

theorem germ_eval {x : S} (U : Opens S) (hx : x ∈ U) (a : cohom ℚ (F.tube U) k) :
    toFiber F k x ((localCohomology k F).germ U x hx a) = value F k hx (onOpen k F U a) := by
  have he := stalkFunctor_map_germ_apply (X := TopCat.of S) U x hx (onOpens k F) a
  exact (congrArg (evaluate F k x) he).trans (read_germ F k hx _)

variable (hB : Local.Stable F) (hS : Contracts S)

include hB hS

theorem stalk_bijective (x : S) : Function.Bijective (toFiber F k x) := by
  let P := localCohomology k F
  constructor
  · refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun z hz => ?_)
    obtain ⟨W,hw,s,rfl⟩ := P.exists_germ_eq z
    obtain ⟨U,hu,h,he⟩ := Local.basis F hB hS x W (W.2.mem_nhds hw)
    let t : cohom ℚ (F.tube U) k := P.map (homOfLE (show U ≤ W from h)).op s
    have ht : P.germ U x hu t = P.germ W x hw s := P.germ_res_apply (homOfLE (show U ≤ W from h)) _ _ _
    have e : ((value F k hu).comp (onOpen k F U)) t = 0 :=
      (germ_eval F k U hu t).symm.trans ((congrArg (toFiber F k x) ht).trans hz)
    have h₀ : t = 0 := (value_bijective k F U hu (he k)).1 (e.trans (map_zero _).symm)
    exact ht.symm.trans ((congrArg (P.germ U x hu) h₀).trans (map_zero _))
  · intro v
    obtain ⟨U,hu,_,he⟩ := Local.basis F hB hS x univ univ_mem
    obtain ⟨a,ha⟩ := (value_bijective k F U hu (he k)).2 v
    exact ⟨P.germ U x hu a,(germ_eval F k U hu a).trans ha⟩

theorem stalk_iso (x : S) : IsIso (stalkMap F k x) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have he := injective F k x (Local.system F k hB hS.joins)
  have ha := stalk_bijective F k hB hS x
  constructor
  · intro a b h
    exact ha.1 (congrArg (evaluate F k x) h)
  · intro y
    obtain ⟨z,hz⟩ := ha.2 (evaluate F k x y)
    exact ⟨z,he hz⟩

def fiberIso (x : S) : stalk F k x ≃ₗ[ℚ] values F k x :=
  LinearEquiv.ofBijective (evaluate F k x) ⟨injective F k x (Local.system F k hB hS.joins),fun v => by
    obtain ⟨a,ha⟩ := (stalk_bijective F k hB hS x).2 v
    exact ⟨stalkMap F k x a,ha⟩⟩

end SharpPeriods.RelativeBetti.LocalSystem
