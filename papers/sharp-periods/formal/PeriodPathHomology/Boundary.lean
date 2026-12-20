module

public import PeriodPathHomology.Simplices

@[expose] public section

/-!
# Vanishing on oriented singular triangle boundaries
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


open Relative (generator complex points)

theorem border_triangle (p : Simp T.right 2) :
    D T R 1 (tri T R p)=arc T R (side p 0)-arc T R (side p 1)+arc T R (side p 2) := by
  let P := singularPair T
  have h (x : points P 2) : generator P R 2 x ≫ (complex P R).d 2 1 =
      generator P R 1 (P.right.δ 0 x)-generator P R 1 (P.right.δ 1 x)+generator P R 1 (P.right.δ 2 x) := by
    unfold generator Relative.project
    rw [Category.assoc,(P.chainComplexπ _).comm,← Category.assoc,SSet.ιChainComplex_d,Fin.sum_univ_three]
    simp [sub_eq_add_neg]
  have k := h ((simplices T 2).symm p)
  simp only [P,sides] at k
  exact ConcreteCategory.congr_hom k (1:R)

variable {M : Type} [AddCommGroup M] [Module R M]

theorem ext {u v : Chain T R 1 →ₗ[R] M} (h : ∀ p,u (arc T R p)=v (arc T R p)) : u=v := by
  refine Zero.ext _ _ 1 fun x => ?_
  obtain ⟨a,rfl⟩ := (edges T).symm.surjective x
  exact h a

theorem closed_iff (u : Chain T R 1 →ₗ[R] M) :
    PathCocycles.Closed (fun p => u (arc T R p)) ↔ (D T R 1).range ≤ u.ker := by
  have q (p : Simp T.right 2) : u (D T R 1 (tri T R p)) =
      u (arc T R (side p 2))+u (arc T R (side p 0))-u (arc T R (side p 1)) := by
    rw [border_triangle,map_add,map_sub]
    abel
  constructor
  · intro h
    have a : u.comp (D T R 1) = 0 := by
      refine Zero.ext _ _ 2 fun x => ?_
      obtain ⟨p,rfl⟩ := (simplices T 2).symm.surjective x
      exact (q p).trans (sub_eq_zero.mpr (h p))
    rintro _ ⟨x,rfl⟩
    exact LinearMap.congr_fun a x
  intro h p
  exact sub_eq_zero.mp ((q p).symm.trans (h ⟨_,rfl⟩))


end SharpPeriods.PathHomology
