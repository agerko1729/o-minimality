module

public import PeriodRelativeBettiRealization

@[expose] public section

/-!
# Recovering the map on fibers from a morphism of solution sheaves
-/

noncomputable section

open Set Filter Function CategoryTheory AlgebraicGeometry
open scoped Classical SharpPeriods.Schemes AlgebraicGeometry Topology

namespace SharpPeriods.PerverseMorphisms

open Opposite TopologicalSpace HodgeSheaf
variable {X : TopCat.{0}} {V W : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
  {A : Rule V} {B : Rule W} (a : A.System) (b : B.System) (e : A.sheaf ⟶ B.sheaf)

def stalk (x : X) : A.stalk x ⟶ B.stalk x :=
  (TopCat.Presheaf.stalkFunctor _ x).map e.hom

def fiber (x : X) : V x →ₗ[ℂ] W x :=
  (b.fiber x).toLinearMap.comp ((stalk e x).hom.comp (a.fiber x).symm.toLinearMap)

theorem image {U : Opens X} (u : A.sections U) {x} (hx : x ∈ U) :
    fiber a b e x (u.val x) = ((e.hom.app (op U)).hom u : B.sections U).val x := by
  have h : (stalk e x).hom (A.germ hx u) = B.germ hx ((e.hom.app (op U)).hom u) :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.stalkFunctor_map_germ U x hx e.hom) u
  change b.fiber x ((stalk e x).hom ((a.fiber x).symm (u.val x))) = _
  rw [← a.at_germ hx u,LinearEquiv.symm_apply_apply,h]
  exact b.at_germ hx _

theorem sends {x s} (h : s ∈ A.atPoint x) : (fun y => fiber a b e y (s y)) ∈ B.atPoint x := by
  obtain ⟨U,hx,u,hu⟩ := a.extend h
  let v : B.sections U := (e.hom.app (op U)).hom u
  apply B.congr (v.property.1 x hx)
  filter_upwards [U.2.mem_nhds hx,hu] with y hy he
  exact (image a b e u hy).symm.trans (congrArg (fiber a b e y) he)

theorem detected {f : A.sheaf ⟶ B.sheaf} (h : fiber a b e = fiber a b f) : e = f := by
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun U => ?_))
  refine ModuleCat.hom_ext (LinearMap.ext fun s => Rule.ext B fun x hx => ?_)
  exact (image a b e s hx).symm.trans (by rw [h,image a b f s hx])

end SharpPeriods.PerverseMorphisms
