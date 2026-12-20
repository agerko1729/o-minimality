module

public import PeriodPathHomology.Extend

@[expose] public section

/-!
# Homology classes of loops and paths joining marked points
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


abbrev Cycles : Submodule R (Chain T R 1) := Kronecker.Closed (Short T R)
abbrev cls : Cycles T R →ₗ[R] H T R := Kronecker.cls (Short T R)

theorem closed : Cycles T R = (D T R 0).ker := by
  change ((K T R).d 1 ((ComplexShape.down ℕ).next 1)).hom.ker=_
  rw [show (ComplexShape.down ℕ).next 1=0 from ComplexShape.next_eq' _ (by simp)]

theorem boundaries : (Short T R).f.hom.range = (D T R 1).range := by
  change ((K T R).d ((ComplexShape.down ℕ).prev 1) 1).hom.range=_
  rw [show (ComplexShape.down ℕ).prev 1=2 from ComplexShape.prev_eq' _ (by simp)]

theorem zero (v : Cycles T R) : cls T R v=0 ↔ v.val∈(D T R 1).range :=
  (Kronecker.cls_zero _ _).trans (by rw [boundaries];rfl)

def Returns (p : Arc T.right) := p 1=p 0 ∨ p 0∈marked T ∧ p 1∈marked T

theorem Returns.mem {p : Arc T.right} (h : Returns T p) : arc T R p∈Cycles T R := by
  rw [closed]
  change D T R 0 (arc T R p)=0
  rw [border]
  rcases h with e | ⟨u,v⟩
  · rw [e,sub_self]
  rw [vertex_zero T R v,vertex_zero T R u,sub_self]

def cycle (p : Arc T.right) (h : Returns T p) : Cycles T R := ⟨arc T R p,h.mem T R⟩
def path (p : Arc T.right) (h : Returns T p) : H T R := cls T R (cycle T R p h)

theorem integer (p : Arc T.right) (h : Returns T p) :
    inc T 1 (path T ℤ p h)=path T ℂ p h := by
  have e : Scalar.liftCycle ℂ T 1 (cycle T ℤ p h)=cycle T ℂ p h :=
    Subtype.ext (Scalar.singular_generator ℂ 1 T _)
  exact (Scalar.inc_cls ℂ T 1 _).trans (congrArg (cls T ℂ) e)


end SharpPeriods.PathHomology
