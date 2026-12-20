module

public import PeriodRelativeBettiZero.Topology
public import PeriodPathCocycles.Edge

@[expose] public section

/-!
# A continuous path as a relative singular simplex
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


abbrev K := Relative.complex (singularPair T) R
abbrev Chain (j : ℕ) := (K T R).X j
abbrev D (j : ℕ) := ((K T R).d (j+1) j).hom
abbrev Short := (K T R).sc 1
abbrev H := (K T R).homology 1

abbrev simplices (j : ℕ) : Relative.points (singularPair T) j ≃ Simp T.right j :=
  TopCat.toSSetObjEquiv _ _

def edges : Zero.edge (singularPair T) ≃ Arc T.right :=
  (simplices T 1).trans
    { toFun := fun p => p.comp param
      invFun := fun a => a.comp time
      left_inv := fun p => ContinuousMap.ext fun t => congrArg p (PathCocycles.param_time t)
      right_inv := fun a => ContinuousMap.ext fun t => congrArg a (PathCocycles.time_param t) }

abbrev vertices : Zero.vertex (singularPair T) ≃ T.right := TopCat.toSSetObj₀Equiv
abbrev vertex (x : T.right) := Zero.spot (singularPair T) R 0 ((vertices T).symm x)
abbrev arc (p : Arc T.right) := Zero.spot (singularPair T) R 1 ((edges T).symm p)
abbrev tri (p : Simp T.right 2) := Zero.spot (singularPair T) R 2 ((simplices T 2).symm p)

theorem ends (a : Zero.edge (singularPair T)) :
    (vertices T) (Zero.endAt _ 0 a)=edges T a 1 ∧ (vertices T) (Zero.endAt _ 1 a)=edges T a 0 :=
  ⟨(TopCat.toSSetObj₁Equiv_apply_one a).symm,(TopCat.toSSetObj₁Equiv_apply_zero a).symm⟩

theorem sides (p : Simp T.right 2) (j : Fin 3) :
    (singularPair T).right.δ j ((simplices T 2).symm p) = (edges T).symm (side p j) := by
  apply (edges T).injective
  rw [Equiv.apply_symm_apply]
  rfl

theorem border (a : Arc T.right) : D T R 0 (arc T R a)=vertex T R (a 1)-vertex T R (a 0) := by
  obtain ⟨h,g⟩ := ends T ((edges T).symm a)
  rw [Equiv.apply_symm_apply] at h g
  refine (Zero.border _ _ _).trans ?_
  rw [← h,← g,vertex,vertex,Equiv.symm_apply_apply,Equiv.symm_apply_apply]


end SharpPeriods.PathHomology
