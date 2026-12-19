module

public import PeriodProj.Rings

@[expose] public section

/-!
# Clearing denominators in a finitely generated algebra
-/

set_option autoImplicit false

noncomputable section

namespace SharpPeriods.Proj

open scoped BigOperators

open Finset Koszul Coherent Sheaves MvPolynomial

variable {A R B : Type*} [CommRing A] [CommRing R] [CommRing B] [Algebra A R] [Algebra A B]
  (f : R →ₐ[A] B) (d : R)

def Cleared (x : B) := ∃ k : ℕ, ∃ y : R, f y = f d ^ k * x

theorem cleared (y : R) : Cleared f d (f y) := ⟨0,y,by simp⟩

theorem cleared_add {x y : B} (hx : Cleared f d x) (hy : Cleared f d y) : Cleared f d (x+y) := by
  obtain ⟨i,u,hu⟩ := hx
  obtain ⟨j,v,hv⟩ := hy
  refine ⟨i+j,d^j*u + d^i*v,?_⟩
  rw [map_add,map_mul,map_mul,map_pow,map_pow,hu,hv,pow_add]
  ring

theorem cleared_mul {x y : B} (hx : Cleared f d x) (hy : Cleared f d y) : Cleared f d (x*y) := by
  obtain ⟨i,u,hu⟩ := hx
  obtain ⟨j,v,hv⟩ := hy
  refine ⟨i+j,u*v,?_⟩
  rw [map_mul,hu,hv,pow_add]
  ring

variable {ι L : Type*} [CommRing L] [Algebra A L] {p : ι → L} {S : Face ι}

theorem clear_ring (g : R →ₐ[A] chart A p S)
    (h : ∀ i j hj, Cleared g d (frac A p S i j hj)) (x : chart A p S) : Cleared g d x := by
  refine induction A p S h (fun a => ?_) (fun _ _ => cleared_add _ _) (fun _ _ => cleared_mul _ _) x
  rw [← g.commutes a]
  exact cleared _ _ _

end SharpPeriods.Proj
