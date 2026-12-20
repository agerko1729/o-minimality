module

public import PeriodMixedStalks.Reduction

@[expose] public section

/-!
# Algebraic stalks reduce onto the full complex fibers
-/

noncomputable section

open Set Function AlgebraicGeometry CategoryTheory
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.MixedStalks

open AlgebraicBundle HodgeComparison HodgeBundles

variable {S : Schemes.Space} (M N : S.left.Modules) (x : Schemes.Point S)

abbrev ring := Stalk.ring (Schemes.origin x)
abbrev germs := Stalk.space M (Schemes.origin x)

def value : germs M x →ₛₗ[Stalk.char x] Fibre M x where
  toFun s := {toFun := fun b => b s, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  map_add' _ _ := LinearMap.ext fun b => map_add b _ _
  map_smul' _ _ := LinearMap.ext fun b => map_smulₛₗ b _ _

theorem germ {U : S.left.Opens} (hx : Schemes.origin x ∈ U) (s : Γ(M,U)) :
    value M x (Stalk.germ M _ hx s) = sectionValue s x :=
  LinearMap.ext fun b => (b.eq_germ s hx).symm

theorem natural (f : M ⟶ N) (s : germs M x) :
    value N x (Map.stalk f _ s) = Map.fiber f x (value M x s) := rfl

variable [SheafOfModules.IsLocallyFree M] [SheafOfModules.IsFiniteType M]

theorem zero (s : germs M x) : value M x s = 0 ↔ s ∈ radical (ring x) (germs M x) :=
  ⟨fun h => detects _ (kernel x) s fun b => LinearMap.congr_fun h b,
    fun h => LinearMap.ext fun b => kills _ (kernel x) b h⟩

theorem onto : Surjective (value M x) := by
  obtain ⟨O,hO,⟨B⟩⟩ := Frame.local_basis M (Schemes.origin x)
  obtain ⟨U,h,hU⟩ := Op.neighborhood O (Schemes.origin x) hO
  let C := B.restrict hU
  let e := Map.Frame.basis x C h
  let a (c : ℂ) := Stalk.scalar _ h (algebraMap ℂ (Op.ring U) c)
  have ha (c) : Stalk.char x (a c) = c := by
    dsimp only [a]
    rw [Stalk.char_germ x U h,Op.value_eq U _ h,AlgHom.commutes,Algebra.algebraMap_self_apply]
  intro v
  refine ⟨∑ i,a (e.repr v i) • Stalk.germ M _ h (C.frame le_rfl i),?_⟩
  simp only [map_sum,map_smulₛₗ,ha,germ,← Map.Frame.basis_eq x C h]
  exact e.sum_repr v

end SharpPeriods.MixedStalks
