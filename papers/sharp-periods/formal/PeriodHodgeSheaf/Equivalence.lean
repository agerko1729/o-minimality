module

public import PeriodHodgeSheaf.Isomorphism

@[expose] public section

/-!
# Sheaf isomorphisms from flat fiber isomorphisms
-/

noncomputable section

open Set Filter CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Classical Topology

namespace SharpPeriods.HodgeSheaf

namespace Rule

variable {X : TopCat.{0}} {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
variable {A : Rule V} {B : Rule W}
variable (f : ∀ x, V x ≃ₗ[ℂ] W x)
  (h : ∀ x s, s ∈ A.atPoint x ↔ (fun y => f y (s y)) ∈ B.atPoint x)
  (U : Opens X)

def equivOn : A.sections U ≃ₗ[ℂ] B.sections U where
  toFun s := ⟨fun x => f x (s.val x), fun x hx => (h x _).1 (s.property.1 x hx),
    fun x hx => (congrArg (f x) (s.property.2 x hx)).trans (map_zero _)⟩
  invFun u := ⟨fun x => (f x).symm (u.val x), fun x hx => (h x _).2 (by
    simpa only [LinearEquiv.apply_symm_apply] using u.property.1 x hx),
    fun x hx => (congrArg (f x).symm (u.property.2 x hx)).trans (map_zero _)⟩
  left_inv _ := A.ext fun x _ => (f x).symm_apply_apply _
  right_inv _ := B.ext fun x _ => (f x).apply_symm_apply _
  map_add' _ _ := B.ext fun x _ => map_add (f x) _ _
  map_smul' _ _ := B.ext fun x _ => map_smul (f x) _ _

def equivComponent : A.presheaf.obj (op U) ≅ B.presheaf.obj (op U) :=
  (equivOn f h U).toModuleIso

def ofFiber : A.sheaf ≅ B.sheaf :=
  ObjectProperty.isoMk _ (NatIso.ofComponents (fun U => equivComponent f h U.unop) (by
    intro P Q i
    refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    change equivOn f h Q.unop (A.res (leOfHom i.unop) a) =
      B.res (leOfHom i.unop) (equivOn f h P.unop a)
    apply Rule.ext
    intro x hx
    rw [B.res_eq _ _ hx]
    exact congrArg (f x) (A.res_eq (leOfHom i.unop) a hx)))

theorem onFiber_ofFiber (a : A.System) (b : B.System) (x : X) :
    a.onFiber b (ofFiber f h) x = f x := by
  apply LinearEquiv.ext
  intro v
  obtain ⟨s, hs, e⟩ := a.onto x v
  obtain ⟨P, hx, u, eu⟩ := a.extend hs
  rw [← e, ← eu.self_of_nhds]
  exact a.image b (ofFiber f h) u hx

end Rule

end SharpPeriods.HodgeSheaf
