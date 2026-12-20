module

public import PeriodHodgeSheaf.Gluing
public import PeriodHodgeSheaf.System

@[expose] public section

/-!
# An isomorphism of sheaves preserves flat germs in both directions
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

namespace Rule.System

variable {X : TopCat.{0}} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
variable {A : Rule V} {B : Rule W} (a : A.System) (b : B.System)
variable (e : A.sheaf ≅ B.sheaf)

def onStalk (x : X) : A.stalk x ≅ B.stalk x :=
  (TopCat.Presheaf.stalkFunctor _ x).mapIso ((TopCat.Sheaf.forget _ X).mapIso e)

/-- The isomorphism on fibers is forced by evaluation of stalks. -/
def onFiber (x : X) : V x ≃ₗ[ℂ] W x :=
  (a.fiber x).symm.trans ((onStalk e x).toLinearEquiv.trans (b.fiber x))

theorem image {U : Opens X} (u : A.sections U) {x} (hx : x ∈ U) :
    onFiber a b e x (u.val x) = ((e.hom.hom.app (op U)).hom u : B.sections U).val x := by
  have k : (onStalk e x).toLinearEquiv (A.germ hx u) =
      B.germ hx ((e.hom.hom.app (op U)).hom u) :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ U x hx e.hom.hom) u
  change b.fiber x ((onStalk e x).toLinearEquiv ((a.fiber x).symm (u.val x))) = _
  rw [← a.at_germ hx u, LinearEquiv.symm_apply_apply, k]
  exact b.at_germ hx _

theorem sends {x s} (h : s ∈ A.atPoint x) :
    (fun y => onFiber a b e y (s y)) ∈ B.atPoint x := by
  obtain ⟨U, hx, u, hu⟩ := a.extend h
  let v : B.sections U := (e.hom.hom.app (op U)).hom u
  apply B.congr (v.property.1 x hx)
  filter_upwards [U.2.mem_nhds hx, hu] with y hy ey
  rw [← ey, image a b e u hy]

theorem flat (x : X) (s : ∀ y, V y) :
    s ∈ A.atPoint x ↔ (fun y => onFiber a b e y (s y)) ∈ B.atPoint x := by
  refine ⟨sends a b e, fun h => A.congr (sends b a e.symm h) ?_⟩
  exact .of_forall (fun y => (onFiber a b e y).symm_apply_apply (s y))

end Rule.System

end SharpPeriods.HodgeSheaf
