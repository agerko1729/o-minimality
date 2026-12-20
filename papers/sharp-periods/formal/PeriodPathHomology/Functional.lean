module

public import PeriodPathHomology.Cycle

@[expose] public section

/-!
# Integration of a closed relative path cocycle on singular homology
-/

noncomputable section

namespace SharpPeriods.PathHomology

open Set Function CategoryTheory Opposite Convexity unitInterval
open Cycles.Transport (singularPair singularPairs)
open Cycles.Chains (Delta Simp)
open PathCocycles (Arc side param time)
open RelativeBetti
open scoped Simplicial
set_option autoImplicit false

variable (T : TopPair.{0}) (R : Type) [CommRing R]


variable {M : Type} [AddCommGroup M] [Module R M]

structure Cocycle (u : Arc T.right → M) : Prop where
  closed : PathCocycles.Closed u
  relative : Vanishes T u

variable {u : Arc T.right → M} (h : Cocycle T u)

theorem annihilates (h : Cocycle T u) : (D T R 1).range ≤ (integrate T R u).ker := by
  apply (closed_iff _ _ _).mp
  have eq : (fun p => integrate T R u (arc T R p)) = u := funext (arc_eq T R u h.relative)
  rw [eq]
  exact h.closed

theorem vanish (h : Cocycle T u) (x : (Short T R).X₁) :
    integrate T R u ((Short T R).f x)=0 :=
  annihilates T R h ((boundaries T R) ▸ (show (Short T R).f x∈(Short T R).f.hom.range from ⟨x,rfl⟩))

def period : H T R →ₗ[R] M :=
  Kronecker.factor (Short T R) ((integrate T R u).comp (Cycles T R).subtype) (vanish T R h)

theorem evaluate (x : Cycles T R) : period T R h (cls T R x)=integrate T R u x.val :=
  Kronecker.factor_cls (Short T R) _ _ _

theorem value (p : Arc T.right) (g : Returns T p) : period T R h (path T R p g)=u p :=
  (evaluate T R h _).trans (arc_eq T R _ h.relative p)

theorem onto : Surjective (cls T R) := Kronecker.onto (Short T R)

theorem exact_zero (v : T.right → M) (t : PathCocycles.Primitive u v)
    (m : ∀ x∈marked T,v x=0) : period T R h=0 := by
  have k : integrate T R u=(primitive T R v).comp (D T R 0) := by
    refine ext _ _ fun p => ?_
    rw [arc_eq T R u h.relative,LinearMap.comp_apply,border,map_sub,point_eq T R _ m,point_eq T R _ m]
    exact t p
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := onto T R z
  have hx : D T R 0 x.val=0 := show x.val∈(D T R 0).ker from (closed T R).le x.2
  change period T R h (cls T R x)=0
  rw [evaluate,k,LinearMap.comp_apply,hx,map_zero]


end SharpPeriods.PathHomology
