module

public import PeriodPathHomology.Boundary

@[expose] public section

/-!
# Extending periods and primitives to free relative chains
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


abbrev marked := range (fun x : T.left => T.hom x)
theorem vertex_zero {x : T.right} (h : x∈marked T) : vertex T R x=0 := by
  obtain ⟨z,rfl⟩ := h
  have a : (vertices T).symm (T.hom z)∈Zero.marked (singularPair T) :=
    ⟨TopCat.toSSetObj₀Equiv.symm z,rfl⟩
  rw [vertex,Zero.spot,Relative.killed _ _ _ a]
  rfl

variable {M : Type} [AddCommGroup M] [Module R M]

def extend (j : ℕ) (u : Relative.points (singularPair T) j → M) : Chain T R j →ₗ[R] M :=
  (Finsupp.linearCombination R (fun i : Relative.outside (singularPair T) j => u i.val)).comp
    (Relative.retract (singularPair T) R j).hom

theorem extend_eq (j : ℕ) (u : Relative.points (singularPair T) j → M)
    (h : ∀ a,u ((singularPair T).hom.app (op ⦋j⦌) a)=0) (x : Relative.points (singularPair T) j) :
    extend T R j u (Zero.spot (singularPair T) R j x)=u x := by
  classical
  by_cases p : x∈range ((singularPair T).hom.app (op ⦋j⦌))
  · rw [Zero.spot,Relative.killed _ _ _ p]
    obtain ⟨z,rfl⟩ := p
    exact (map_zero _).trans (h z).symm
  let y : Relative.outside (singularPair T) j := ⟨x,p⟩
  have t : Zero.spot (singularPair T) R j x=Relative.encode (singularPair T) R j (Finsupp.single y 1) :=
    (Relative.encoded _ _ _ y 1).symm
  rw [t,extend,LinearMap.comp_apply,Relative.left,Finsupp.linearCombination_single,one_smul]

def primitive (v : T.right → M) := extend T R 0 (v ∘ vertices T)

theorem point_eq (v : T.right → M) (h : ∀ x∈marked T,v x=0) (x : T.right) :
    primitive T R v (vertex T R x)=v x := by
  have e (a : (singularPair T).left.obj (op ⦋0⦌)) :=
    h _ (mem_range_self (f:=fun z : T.left => T.hom z) (TopCat.toSSetObj₀Equiv a))
  exact (extend_eq T R 0 (v ∘ vertices T) e _).trans (congrArg v ((vertices T).apply_symm_apply x))

def integrate (u : Arc T.right → M) := extend T R 1 (u ∘ edges T)

def Vanishes (u : Arc T.right → M) := ∀ p : Arc T.left,u (T.hom.hom.comp p)=0

theorem arc_eq (u : Arc T.right → M) (h : Vanishes T u) (p : Arc T.right) :
    integrate T R u (arc T R p)=u p := by
  have e (a : (singularPair T).left.obj (op ⦋1⦌)) :=
    h ((TopCat.toSSetObjEquiv _ _ a).comp param)
  exact (extend_eq T R 1 (u ∘ edges T) e _).trans (congrArg u ((edges T).apply_symm_apply p))


end SharpPeriods.PathHomology
